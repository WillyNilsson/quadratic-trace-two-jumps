import Extensions.Rows

/-! Uniform bounds for the integer-polynomial operators in the three
nonautomatic tests. Coefficients and degrees determine one constant,
independent of the three variable exponents. -/
namespace Extensions.Growth
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Amplify
open Extensions.Separation Extensions.Orbit FixedQuery.TraceFive Polynomial
noncomputable section

theorem beta3 : 3 ≤ beta := by linarith [split,minor.low]
theorem beta1 : 1 < beta := by linarith [beta3]
theorem beta0 : 0 < beta := by linarith [beta3]

def Control (P : ℤ[X]) (k : ℕ) := ∀ x : Plane, ‖aeval A P x‖ ≤ beta^k*‖x‖

variable {P Q : ℤ[X]} {i j : ℕ}

theorem Control.mono (h : Control P i) (le : i ≤ j) : Control P j :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ beta1.le le) (norm_nonneg _))

theorem Control.mul (a : Control P i) (b : Control Q j) : Control (P*Q) (i+j) := by
  intro x
  rw [map_mul,Module.End.mul_apply,pow_add,mul_assoc]
  exact (a _).trans (mul_le_mul_of_nonneg_left (b _) (pow_nonneg beta0.le _))

theorem Control.add (a : Control P i) (b : Control Q j) : Control (P+Q) (i+j+1) := by
  intro x
  rw [map_add,LinearMap.add_apply,pow_succ]
  refine (norm_add_le _ _).trans ((add_le_add
    (a.mono (show i ≤ i+j by omega) x) (b.mono (show j ≤ i+j by omega) x)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right
    (by nlinarith [beta3,pow_nonneg beta0.le (i+j)]) (norm_nonneg _)

theorem Control.sub (a : Control P i) (b : Control Q j) : Control (P-Q) (i+j+1) := by
  rw [sub_eq_add_neg]
  apply a.add
  intro x
  rw [map_neg,LinearMap.neg_apply,norm_neg]
  exact b x

theorem Control.pow (a : Control P i) (n : ℕ) : Control (P^n) (i*n) := by
  induction n with
  | zero =>
    intro x
    simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact ih.mul a

theorem delta (q : ℕ) : Control (gap q) (3*q) := by
  intro x
  have he : aeval A (gap q) = D q := by rw [gap,map_sub,map_pow,aeval_X,map_one,D]
  rw [he]
  by_cases h : q=0
  · subst q; simp [D]
  refine (norm_D _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have g : (1:ℝ) ≤ 10^q := one_le_pow₀ (by norm_num)
  calc
    factor q ≤ 2*10^q := by unfold factor;linarith
    _ ≤ 2^q*10^q := by
      exact mul_le_mul_of_nonneg_right
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ q by omega)) (by positivity)
    _ ≤ beta^(3*q) := by
      rw [← mul_pow,pow_mul beta 3]
      exact pow_le_pow_left₀ (by norm_num)
        (le_trans (by norm_num : (2:ℝ)*10 ≤ 3^3) (pow_le_pow_left₀ (by norm_num) beta3 3)) q

private theorem fixed (z : ℤ) : ∃ k, Control (C z) k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt ‖z‖ beta1
  refine ⟨k,fun x => ?_⟩
  rw [aeval_C]
  have h : (z : Module.End ℝ Plane) x = z • x := by simp
  change ‖(z : Module.End ℝ Plane) x‖ ≤ _
  rw [h,norm_smul]
  exact mul_le_mul_of_nonneg_right hk.le (norm_nonneg _)

theorem compose_bound (L : ℤ[X]) :
    ∃ B : ℕ, ∀ n S : ℕ, 1 ≤ S → n ≤ S → Control (Period.value L (gap n)) (B*S) := by
  induction L using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨i,hi⟩ := hp
    obtain ⟨j,hj⟩ := hq
    refine ⟨i+j+1,fun n S hs hn => ?_⟩
    unfold Period.value
    rw [eval₂_add]
    exact ((hi n S hs hn).add (hj n S hs hn)).mono (by nlinarith)
  | monomial m a =>
    obtain ⟨k,hk⟩ := fixed a
    refine ⟨k+3*m,fun n S hs hn => ?_⟩
    rw [← C_mul_X_pow_eq_monomial]
    unfold Period.value
    rw [eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    have cc : Int.castRingHom ℤ[X] a = (C a : ℤ[X]) := by simp
    rw [cc]
    exact (hk.mul ((delta n).pow m)).mono (by nlinarith)

def OneOf (p q t : ℕ) (P : ℤ[X]) :=
  P=gap p ^ 24 ∨ P=gap t ^ 24 ∨ P=defect coeff 22 p q t

def Budget (B : ℕ) := ∀ p q t : ℕ, 0 < q → ∀ P, OneOf p q t P →
  Control P (B*(p+q+t))

theorem budget : ∃ B, Budget B := by
  obtain ⟨k,h⟩ := compose_bound (Log.series coeff (22+1))
  refine ⟨4*k+73,?_⟩
  intro p q t hq P hp
  let S := p+q+t
  have hs : 1 ≤ S := by unfold S; omega
  rcases hp with rfl|rfl|rfl
  · exact ((delta p).pow 24).mono (by nlinarith)
  · exact ((delta t).pow 24).mono (by nlinarith)
  · have a := (h p S hs (by unfold S;omega)).pow 2
    have b := (h q S hs (by unfold S;omega)).mul (h t S hs (by unfold S;omega))
    exact (a.sub b).mono (by unfold S;nlinarith)

theorem apply_line (P : ℤ[X]) (r : ℝ) :
    aeval A P (r • v) = (ev beta P * r) • v := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change (a : Module.End ℝ Plane) (r • v) = _
    have cast (z : ℤ) (x : Plane) : (z : Module.End ℝ Plane) x = z • x := by simp
    rw [cast,← Int.cast_smul_eq_zsmul ℝ,smul_smul]
    simp [ev]
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,hp,hq,map_add,add_mul,add_smul]
  | monomial n a ih =>
    rw [pow_succ' X, ← mul_assoc, mul_comm (C a) X, mul_assoc,
        map_mul,aeval_X,Module.End.mul_apply,ih,map_smul,eigen,smul_smul,
        map_mul (ev beta) X,evX]
    congr 1
    ring

theorem expands {q : ℕ} (hq : 48 ≤ q) (x : Plane) : ‖x‖ ≤ ‖D q x‖ := by
  by_contra! h
  have pos := lt_of_le_of_lt (norm_nonneg _) h
  have aux (b : ℝ) (hb : Root b) : |coord b x| < ‖x‖/5 := by
    have h1 := coord_bound hb (D q x)
    have h2 : aeval A (gap q) = D q := by rw [gap,map_sub,map_pow,aeval_X,map_one,D]
    have hbig := Root_power hb (t:=1) le_rfl (by omega : 48*1 ≤ q)
    rw [← h2,act hb,evGap,abs_mul,abs_of_pos (by linarith : 0 < b^q-1)] at h1
    rw [h2] at h1
    nlinarith [abs_nonneg (coord b x)]
  linarith [coord_inverse x (‖x‖/5) (aux _ major) (aux _ minor)]

theorem expands_pow {q : ℕ} (hq : 48 ≤ q) (n : ℕ) (x : Plane) :
    ‖x‖ ≤ ‖(D q ^ n) x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',Module.End.mul_apply]
    exact ih.trans (expands hq _)

end
end Extensions.Growth
