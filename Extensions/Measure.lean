import Extensions.Growth

/-! Quantitative estimates for distance tests using the two coordinates
of a real multiple of (1,β). The correction is the fractional part of
the logarithmic derivative of the flattened denominator, modulo integers. -/
namespace Extensions.Measure
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Amplify
open Extensions.Separation Extensions.Orbit Extensions.Growth FixedQuery.TraceFive Polynomial
noncomputable section

def eps (q : ℕ) : ℝ := 1 / beta^(100*q)
def offset (q n : ℕ) : ℝ := (n : ℝ)*(160*q) / (beta^(160*q)-1)
def correction (q n : ℕ) : Plane := (offset q n, offset q n)
def read (q n : ℕ) (H : ℝ) (P : ℤ[X]) : Plane :=
  ((ev beta P * H) / (beta^q-1)^n) • v
def Tiny (B p q t : ℕ) (H : ℝ) (M : Plane) :=
  ‖H • v - M‖ * beta^(B*(p+q+t)) < eps q

theorem ep (q : ℕ) : 0 < eps q := one_div_pos.mpr (pow_pos beta0 _)

theorem linear (n : ℕ) : (n : ℝ) ≤ beta^n := by
  have he : n ≤ 2^n := Nat.lt_two_pow_self.le
  exact le_trans (by exact_mod_cast he : (n:ℝ) ≤ 2^n)
    (pow_le_pow_left₀ (by norm_num) (by linarith [beta3]) n)

theorem room {q : ℕ} (hq : 1 ≤ q) :
    10000 * beta^(80*q) * eps q < 1 := by
  unfold eps
  rw [← div_eq_mul_one_div, div_lt_iff₀ (pow_pos beta0 _),one_mul]
  have h : 10000 < beta^10 := by
    exact lt_of_lt_of_le (by norm_num : (10000:ℝ)<3^10)
      (pow_le_pow_left₀ (by norm_num) beta3 10)
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right h (pow_pos beta0 _))
  rw [← pow_add]
  exact pow_le_pow_right₀ beta1.le (by omega)

theorem correction_bound {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 24) :
    ‖correction q n‖ < eps q := by
  have hq' := one_lt_pow₀ beta1 (by omega : 160*q ≠ 0)
  have ho : 0 ≤ offset q n := div_nonneg (by positivity) (by linarith)
  rw [correction,Prod.norm_def,Real.norm_eq_abs,
    max_self,abs_of_nonneg ho,offset,eps, div_lt_div_iff₀ (by linarith) (pow_pos beta0 _)]
  have he : (n : ℝ) ≤ 24 := by exact_mod_cast hn
  have ha : 4000 ≤ beta^10 :=
    le_trans (by norm_num : (4000:ℝ) ≤ 3^10) (pow_le_pow_left₀ (by norm_num) beta3 _)
  have hi : 4000 * (q:ℝ) * beta^(100*q) ≤ beta^(160*q) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul ha (linear q) (Nat.cast_nonneg _) (pow_pos beta0 _).le) (pow_pos beta0 _).le)
    rw [← pow_add,← pow_add]
    exact pow_le_pow_right₀ beta1.le (by omega)
  have hh : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hj : (1:ℝ) ≤ beta^(100*q) := one_le_pow₀ beta1.le
  have h1 := mul_le_mul_of_nonneg_right he
    (mul_nonneg (Nat.cast_nonneg (α:=ℝ) q) (pow_pos beta0 (100*q)).le)
  nlinarith only [hi,h1,one_le_mul_of_one_le_of_one_le hh hj]

theorem clear {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (H : ℝ) (P : ℤ[X]) :
    (D q ^ n) (read q n H P) = aeval A P (H • v) := by
  rw [← D_eval,read,apply_line,apply_line,map_pow,evGap]
  rw [mul_div_cancel₀ _ (pow_ne_zero n (sub_ne_zero.mpr
      (one_lt_pow₀ beta1 (by omega : q ≠ 0)).ne'))]

theorem gap_limit {q n : ℕ} (hq : 1 ≤ q) (hn : n ≤ 24)
    {x : Plane} (small : ‖x‖ < 10 * eps q) : ‖(D q ^ n) x‖ < 1/2 := by
  have h := ((delta q).pow n).mono (show 3*q*n ≤ 80*q by nlinarith)
  rw [← D_eval]
  apply lt_of_le_of_lt (h x)
  have he := mul_lt_mul_of_pos_left small (pow_pos beta0 (80*q))
  nlinarith only [he,room hq,mul_pos (pow_pos beta0 (80*q)) (ep q)]

theorem eps_lt {q : ℕ} (hq : 1 ≤ q) : eps q < 1/2 := by
  nlinarith [room hq,ep q,show 1 ≤ beta^(80*q) from one_le_pow₀ beta1.le]

theorem perturb {B p q t : ℕ} {H : ℝ} {M : Plane} {P : ℤ[X]}
    (tiny : Tiny B p q t H M) (ctrl : Control P (B*(p+q+t))) :
    ‖aeval A P (H • v) - aeval A P M‖ < eps q := by
  rw [← map_sub]
  exact lt_of_le_of_lt (ctrl _) (by rw [mul_comm];exact tiny)

theorem clear_sub {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (H : ℝ) (P : ℤ[X]) (w : Plane) :
    (D q ^ n) (read q n H P - w) = aeval A P (H • v) - (D q ^ n) w := by
  rw [map_sub,clear hq]

def ZeroTest (q : ℕ) (H : ℝ) (P : ℤ[X]) : Prop :=
  ∃ w ∈ grid, ‖read q 24 H P - w - correction q 24‖ < 3*eps q

theorem zero_iff {q : ℕ} (hq : 48 ≤ q) (H : ℝ) (P : ℤ[X]) (M : Plane)
    (hm : M ∈ grid) (near : ‖aeval A P (H • v) - aeval A P M‖ < eps q) :
    ZeroTest q H P ↔ congruent A grid M (gap q ^ 24) P := by
  have hp : 1 ≤ q := by omega
  have off := correction_bound hp (show 24 ≤ 24 by decide)
  have he := ep q
  constructor
  · rintro ⟨w,hw,h⟩
    have hu : ‖read q 24 H P - w‖ < 10 * eps q := by
      have hh := norm_add_le (read q 24 H P-w-correction q 24) (correction q 24)
      rw [sub_add_cancel] at hh
      linarith
    have hf := gap_limit hp (show 24 ≤ 24 by decide) hu
    rw [clear_sub hp] at hf
    refine ⟨w,hw,?_⟩
    rw [D_eval]
    apply sub_eq_zero.mp
    apply discrete _ (grid.sub_mem (stable A grid integral _ _ hm) (D_stable_pow _ _ _ hw))
    have hh := norm_sub_le (aeval A P (H • v) - (D q ^ 24) w)
      (aeval A P (H • v) - aeval A P M)
    rw [sub_sub_sub_cancel_left] at hh
    linarith [eps_lt hp]
  · rintro ⟨w,hw,h⟩
    refine ⟨w,hw,?_⟩
    rw [D_eval] at h
    have h1 := expands_pow hq 24 (read q 24 H P-w)
    rw [clear_sub hp,← h] at h1
    exact lt_of_le_of_lt (norm_sub_le _ _) (by linarith)

end
end Extensions.Measure
