import Extensions.Measure

/-! The two-sided annulus test on the real reading used for D^(-22).
It uses the same integer vector for both inequalities. -/
namespace Extensions.Annulus
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Amplify
open Extensions.Separation Extensions.Orbit Extensions.Growth Extensions.Measure
open FixedQuery.TraceFive Polynomial
noncomputable section

def Band (q l : ℕ) := (q:ℝ) ≤ beta^l ∧ beta^l ≤ 4*q

theorem band (q : ℕ) (hq : 1 ≤ q) : ∃ l, Band q l := by
  obtain ⟨_,h⟩ := pow_unbounded_of_one_lt (q:ℝ) beta1
  have hex : ∃ n : ℕ, (q:ℝ) ≤ beta^n := ⟨_,h.le⟩
  let l := Nat.find hex
  refine ⟨l,Nat.find_spec hex,?_⟩
  have hp : (1:ℝ) ≤ q := by exact_mod_cast hq
  by_cases hl : l=0
  · rw [hl,pow_zero]; linarith
  have hb : beta^(l-1) < q := lt_of_not_ge
    (Nat.find_min hex (show l-1<l by omega))
  calc
    _ = beta^(l-1)*beta := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ l)]
    _ ≤ (q:ℝ)*4 := mul_le_mul hb.le major.high beta0.le (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

def ringTest (q l : ℕ) (H : ℝ) :=
  ∃ w ∈ grid, 3 * eps q < ‖read q 22 H 1 - w - correction q 22‖ ∧
    ‖read q 22 H 1 - w - correction q 22‖ * (beta^l)^8 < 1

variable {q l : ℕ} {M z : Plane} {H : ℝ}

theorem narrow (hq : 1000 ≤ q) (hb : Band q l) :
    4 * eps q * (beta^l)^8 < 1 := by
  have h1 : (4:ℝ) ≤ beta^2 :=
    le_trans (by norm_num : (4:ℝ) ≤ 3^2) (pow_le_pow_left₀ (by norm_num) beta3 2)
  have h2 : beta^l ≤ beta^(80*q/8) := by
    refine hb.2.trans ((mul_le_mul h1 (linear q) (Nat.cast_nonneg _) (pow_pos beta0 _).le).trans ?_)
    rw [← pow_add]
    exact pow_le_pow_right₀ beta1.le (by omega)
  have hh := pow_le_pow_left₀ (pow_pos beta0 l).le h2 8
  rw [← pow_mul beta (80*q/8),show 80*q/8*8=80*q by omega] at hh
  have hu := mul_le_mul_of_nonneg_right hh (ep q).le
  nlinarith only [hu,room (show 1 ≤ q by omega),
    mul_pos (pow_pos beta0 (80*q)) (ep q)]

theorem transfer (hq : 1000 ≤ q) (tiny : ‖H • v - M‖ < eps q)
    (w : Plane) (he : (D q ^ 22) (z+w) = M) :
    |‖read q 22 H 1 - w - correction q 22‖ - ‖z‖| < 2*eps q := by
  have h : ‖read q 22 H 1 - (z+w)‖ < eps q := by
    have hu := expands_pow (show 48 ≤ q by omega) 22 (read q 22 H 1 - (z+w))
    rw [clear_sub (show 1 ≤ q by omega),map_one,Module.End.one_apply, he] at hu
    exact hu.trans_lt tiny
  have ho := correction_bound (show 1 ≤ q by omega) (show 22 ≤ 24 by decide)
  apply lt_of_le_of_lt (abs_norm_sub_norm_le _ _)
  rw [show read q 22 H 1 - w - correction q 22 - z =
        read q 22 H 1 - (z+w) - correction q 22 by abel]
  exact (norm_sub_le _ _).trans_lt (by linarith)

theorem sound (hq : 1000 ≤ q) (hb : Band q l) (tiny : ‖H • v - M‖ < eps q)
    (ok : ringTest q l H) : ∃ z, Lift q M z := by
  obtain ⟨w,hw,hl,hu⟩ := ok
  have sur : Function.Surjective ⇑(D q ^ 22) := by
    apply LinearMap.surjective_of_injective
    rw [show ⇑(D q ^ 22) = (⇑(D q))^[22] from funext (Module.End.pow_apply _ _)]
    exact (D_inj q (by omega)).iterate 22
  obtain ⟨y,hy⟩ := sur M
  let z := y-w
  have he : (D q ^ 22) (z+w) = M := by rw [show z+w=y by unfold z;abel];exact hy
  have ht := abs_lt.mp (transfer hq tiny w he)
  have nz : z ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at ht
    linarith [ep q]
  refine ⟨z,nz,?_,w,hw,by rwa [D_eval]⟩
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg q) hb.1 8)
    (norm_nonneg z)
  have he' := mul_lt_mul_of_pos_right ht.1 (pow_pos (pow_pos beta0 l) 8)
  nlinarith only [hh,hu,he',narrow hq hb]

theorem complete (hq : 1000 ≤ q) (hb : Band q l)
    (tiny : ‖H • v - M‖ < eps q) (hm : M ∈ grid)
    (hz : Lift q M z) (short : ‖z‖ * (q:ℝ)^11 < 2) :
    ringTest q l H := by
  obtain ⟨nz,_,w,hw,he⟩ := hz
  rw [D_eval] at he
  have ht := abs_lt.mp (transfer hq tiny w he)
  refine ⟨w,hw,?_,?_⟩
  · have far : 10*eps q ≤ ‖z‖ := by
      by_contra! h
      have hh := gap_limit (show 1 ≤ q by omega) (show 22 ≤ 24 by decide) h
      have grd : (D q ^ 22) z ∈ grid := by
        have eq : (D q ^ 22) z = M - (D q ^ 22) w := by
          exact eq_sub_of_add_eq (by rw [← map_add];exact he)
        rw [eq]
        exact grid.sub_mem hm (D_stable_pow _ _ _ hw)
      have hd := discrete _ grd (by linarith)
      have hm' := expands_pow (show 48 ≤ q by omega) 22 z
      rw [hd,norm_zero] at hm'
      exact nz (norm_le_zero_iff.mp hm')
    linarith [ep q]
  · have hq' : (1000:ℝ) ≤ q := by exact_mod_cast hq
    have hpa : 4*‖z‖ * (beta^l)^8 ≤ 4*‖z‖ * (4*q:ℝ)^8 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_pos beta0 _).le hb.2 8) (by positivity)
    have h₁ : 2*‖z‖ * (beta^l)^8 < 1 := by
      rw [mul_pow] at hpa
      have c : (4:ℝ)*4^8 < (q:ℝ)^3 :=
        lt_of_lt_of_le (by norm_num : (4:ℝ)*4^8 < 1000^3)
          (pow_le_pow_left₀ (by norm_num) hq' 3)
      have a := mul_le_mul_of_nonneg_right c.le
        (mul_nonneg (norm_nonneg z) (pow_nonneg (Nat.cast_nonneg q) 8))
      nlinarith only [hpa,a,short]
    have he' := mul_lt_mul_of_pos_right ht.2 (pow_pos (pow_pos beta0 l) 8)
    nlinarith only [h₁,he',narrow hq hb]

end
end Extensions.Annulus
