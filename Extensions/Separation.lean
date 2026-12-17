import Extensions.Common

/-! Spectral estimates for the simultaneous lattice relation. -/
namespace Extensions.Separation
open Extensions.Common Extensions.Quadratic Extensions.Lattice FixedQuery.TraceFive
open Finset Polynomial
noncomputable section

def coord (b : ℝ) (x : Plane) := x.2 + (b-5)*x.1

theorem coord_sub (b : ℝ) (x y : Plane) :
    coord b (x-y) = coord b x - coord b y := by
  simp [coord]; ring

theorem coord_add (b : ℝ) (x y : Plane) :
    coord b (x+y) = coord b x + coord b y := by
  simp [coord]; ring

structure Root (b : ℝ) : Prop where
  low : 4/3 ≤ b
  high : b ≤ 4
  eq : b^2 + 5 = 5*b

theorem major : Root beta := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold beta
  constructor <;> nlinarith

theorem minor : Root gamma := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold gamma
  constructor <;> nlinarith

theorem split : 2 < beta-gamma := by
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  unfold beta gamma
  nlinarith

theorem coord_inverse (x : Plane) (r : ℝ)
    (h : |coord beta x| < r) (g : |coord gamma x| < r) :
    ‖x‖ < 5*r := by
  have diff : coord beta x - coord gamma x = (beta-gamma)*x.1 := by unfold coord;ring
  have a : |x.1| < r := by
    have H := abs_sub (coord beta x) (coord gamma x)
    rw [diff,abs_mul,abs_of_pos (show 0<beta-gamma by linarith [split])] at H
    nlinarith [split,abs_nonneg x.1]
  have b : |x.2| < 5*r := by
    have H := abs_sub (coord beta x) ((beta-5)*x.1)
    rw [show coord beta x - (beta-5)*x.1=x.2 by unfold coord;ring,abs_mul,
      abs_of_neg (show beta-5<0 by linarith [major.high])] at H
    nlinarith [major.low,abs_nonneg x.1]
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,max_lt_iff]
  exact ⟨by linarith [abs_nonneg x.1],b⟩

theorem coord_bound {b : ℝ} (hb : Root b) (x : Plane) : |coord b x| ≤ 5*‖x‖ := by
  have h := abs_add_le x.2 ((b-5)*x.1)
  have a := norm_fst_le x
  have c := norm_snd_le x
  rw [Real.norm_eq_abs] at a c
  rw [abs_mul, abs_of_neg (show b-5<0 by linarith [hb.high])] at h
  unfold coord
  nlinarith [hb.low,abs_nonneg x.1]

def ev (b : ℝ) := eval₂RingHom (Int.castRingHom ℝ) b

theorem evX (b : ℝ) : ev b X=b := by simp [ev]
theorem evGap (b : ℝ) (q : ℕ) : ev b (gap q)=b^q-1 := by
  simp only [gap,map_sub,map_pow,evX,map_one]

theorem act {b : ℝ} (hb : Root b) (P : ℤ[X]) (v : Plane) :
    coord b (aeval A P v) = ev b P * coord b v := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change coord b ((a : Module.End ℝ Plane) v) = _
    have cast (z : ℤ) : (z : Module.End ℝ Plane) v = z • v := by simp
    rw [cast]
    have e : ev b (C a) = (a:ℝ) := by simp [ev]
    rw [e]
    simp [coord];ring
  | add p q hp hq =>
    rw [map_add,LinearMap.add_apply,coord_add,hp,hq,map_add,add_mul]
  | monomial n a ih =>
    have step (x : Plane) : coord b (A x) = b*coord b x := by
      change -5*x.1 + 5*x.2 + (b-5)*x.2 = b*(x.2+(b-5)*x.1)
      linear_combination -x.1 * hb.eq
    rw [pow_succ' X, ← mul_assoc, mul_comm (C a) X, mul_assoc,
        map_mul,aeval_X,Module.End.mul_apply,step,ih,map_mul (ev b) X,evX,mul_assoc]

theorem pos_run {b : ℝ} (hb : 1 < b) (a n : ℕ) : 0 < ev b (run a n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [snoc,map_mul,evGap]
    exact mul_pos (sub_pos.mpr (one_lt_pow₀ hb (by omega))) ih

theorem run_ratio {b : ℝ} (hb : 1 < b) (a n : ℕ) :
    b^(a*n)*ev b (run 0 n) ≤ ev b (run a n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [snoc, snoc a n, map_mul, map_mul (ev b) (gap (a+(n+1))), evGap,evGap,
        zero_add,Nat.mul_succ,pow_add b (a*n),pow_add b a]
    have z := pos_run hb 0 n
    have h : b^a*(b^(n+1)-1) ≤ b^a*b^(n+1)-1 := by
      linarith [show 1 ≤ b^a from one_le_pow₀ hb.le]
    rw [mul_comm (b^(a*n)) (b^a), mul_mul_mul_comm (b^a)]
    exact mul_le_mul h ih (mul_nonneg (pow_nonneg (by linarith : 0 ≤ b) _) z.le)
      (by rw [← pow_add]; exact sub_nonneg.mpr (one_le_pow₀ hb.le))

theorem run_bound {b : ℝ} (hb : 1 < b) (n : ℕ) :
    ev b (run 0 n) ≤ b^(n*(n+1)/2) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [snoc,zero_add,map_mul,evGap]
    have h : (n+1)*(n+1+1)/2 = (n+1) + n*(n+1)/2 := by
      rw [show (n+1)*(n+1+1) = n*(n+1)+2*(n+1) by ring]
      omega
    rw [h,pow_add b (n+1)]
    exact mul_le_mul (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)) ih (pos_run hb 0 n).le
      (pow_nonneg (by linarith : 0 ≤ b) _)

def Missing (K : ℕ) (S : Finset ℕ) :=
  (∀ q ∈ S, K < q ∧ q ≤ 2*K) ∧ 100*S.card < 2*K

theorem omitted {b : ℝ} (hb : 1 < b) (K : ℕ) (S : Finset ℕ)
    (h : Missing K S) :
    0 < ev b (∏ q ∈ S, gap q) ∧ ev b (∏ q ∈ S, gap q) ≤ b^(2*K*S.card) := by
  rw [map_prod]
  simp only [evGap]
  constructor
  · exact prod_pos fun q hq => sub_pos.mpr (one_lt_pow₀ hb (by have := h.1 q hq; omega))
  · rw [pow_mul, ← prod_const]
    apply prod_le_prod
    · exact fun q _ => sub_nonneg.mpr (one_le_pow₀ hb.le)
    · intro q hq
      exact (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans
        (pow_le_pow_right₀ hb.le (h.1 q hq).2)


/-- The extra prefix factor avoids division, even at length zero. -/
def Rel (K : ℕ) (S : Finset ℕ) (x : Plane) :=
  x ∈ grid ∧ run 0 K * mask K S ∈ ker x (run K K)

theorem to_rel (K : ℕ) (S : Finset ℕ) (x : Plane) (hx : x ∈ grid)
    (bad : ∀ q, K < q → q ≤ 2*K → q ∉ S → ¬Amplify.distinct q x) :
    Rel K S x := by
  refine ⟨hx,?_⟩
  cases K with
  | zero =>
    simp only [run]
    let P := (1:ℤ[X]) * mask 0 S
    exact ⟨aeval A P x,stable A grid integral _ x hx,by simp [P]⟩
  | succ n =>
    have h := combine x (mask (n+1) S) (n+1) n
      (fun q lo hi => failed x hx _ q S (by omega) (bad q lo (by omega)))
    rw [snoc 0 n, mul_assoc]
    exact (ker x _).mul_mem_left _ h

variable {K : ℕ} {S : Finset ℕ} {x y : Plane}

theorem Rel.sub (a : Rel K S x) (b : Rel K S y) : Rel K S (x-y) := by
  obtain ⟨u,hu,he⟩ := a.2
  obtain ⟨v,hv,hf⟩ := b.2
  exact ⟨grid.sub_mem a.1 b.1,u-v,grid.sub_mem hu hv,by rw [map_sub,map_sub,he,hf]⟩

theorem Rel.act (a : Rel K S x) (P : ℤ[X]) : Rel K S (aeval A P x) := by
  obtain ⟨u,hu,he⟩ := a.2
  refine ⟨stable A grid integral _ _ a.1, aeval A P u, stable A grid integral _ _ hu,?_⟩
  rw [← Module.End.mul_apply, ← map_mul, mul_comm _ P, map_mul, Module.End.mul_apply,
    he, ← Module.End.mul_apply, ← map_mul, mul_comm P, map_mul, Module.End.mul_apply]

theorem Rel.pow (a : Rel K S x) (n : ℕ) : Rel K S ((A^n) x) := by
  simpa only [map_pow,aeval_X] using a.act (X^n)

/-- If fewer than one percent of 2K moduli are missing, the exponent
surplus after two prefix products is at least K²/3 for K ≥ 10. -/
private theorem surplus (hk : 10 ≤ K) (h : Missing K S) (t : ℕ) (ht : 3*t ≤ K*K) :
    K*(K+1)/2 + 2*K*S.card + t ≤ K*K := by
  have b := h.2
  have c := Nat.mul_le_mul_left K (le_of_lt b)
  have d := Nat.mul_le_mul_left K hk
  nlinarith [Nat.div_mul_le_self (K*(K+1)) 2]

theorem separator (hk : 10 ≤ K) (h : Missing K S) (rel : Rel K S x)
    (t : ℕ) (ht : 3*t ≤ K*K)
    (bound : ∀ b : ℝ, Root b → |coord b x| * 5 < b^t) :
    x=0 := by
  obtain ⟨z,hz,he⟩ := rel.2
  have proj (b : ℝ) (hb : Root b) :
      ev b (run 0 K) * (ev b (run 0 K) * ev b (∏ j ∈ S, gap j)) * coord b x =
        ev b (run K K) * coord b z := by
    have q := congrArg (coord b) he
    rw [act hb,act hb,mask,map_mul,map_mul] at q
    exact q
  have pos (b : ℝ) (hb : Root b) : 1 < b := by linarith [hb.low]
  have estimate (b : ℝ) (hb : Root b) : |coord b z| < 1/5 := by
    have h1 := pos b hb
    have h0 := pos_run h1 0 K
    have h2 := pos_run h1 K K
    obtain ⟨hm,hmm⟩ := omitted h1 K S h
    have hp := congrArg (fun r : ℝ => |r|) (proj b hb)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos h0, abs_of_pos hm,
      abs_mul,abs_of_pos h2] at hp
    apply lt_of_mul_lt_mul_left _ h2.le
    rw [← hp]
    have h3 := mul_le_mul (run_bound h1 K) hmm hm.le
      (pow_nonneg (show 0 ≤ b by linarith) _)
    have h4 := mul_lt_mul_of_pos_left (bound b hb) (mul_pos h0 hm)
    have h5 := mul_le_mul_of_nonneg_right h3 (pow_nonneg (show 0 ≤ b by linarith) t)
    rw [← pow_add, ← pow_add] at h5
    have h6 := h5.trans (pow_le_pow_right₀ h1.le (surplus hk h t ht))
    have h7 := mul_lt_mul_of_pos_right (h4.trans_le h6) h0
    nlinarith only [h7,run_ratio h1 K K]
  have zz := discrete z hz (by
    have hu := coord_inverse z (1/5) (estimate _ major) (estimate _ minor)
    linarith)
  have zero (b : ℝ) (hb : Root b) : coord b x = 0 := by
    have h1 := pos b hb
    have p := proj b hb
    rw [zz, show coord b 0 = 0 by simp [coord],mul_zero] at p
    have a := pos_run h1 0 K
    have b' := (omitted h1 K S h).1
    exact (mul_eq_zero.mp p).resolve_left (mul_pos a (mul_pos a b')).ne'
  apply discrete _ rel.1
  have hu := coord_inverse x (1/5) (by rw [zero _ major]; norm_num)
    (by rw [zero _ minor]; norm_num)
  linarith

end
end Extensions.Separation
