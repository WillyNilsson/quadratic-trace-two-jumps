import Extensions.Cap

/-! A constant-depth forward difference removes the denominator from a
scalar test. The exponents in each terminal weighted power are linear
in the two signed inputs, and the number of terms is fixed for n=22,24. -/
namespace Extensions.Flatten
open Extensions.Growth Extensions.Measure FixedQuery.TraceFive Finset
noncomputable section

def diff (a : ℕ) : ℕ → ℤ → ℝ
  | 0, w => (w : ℝ) * beta^w
  | n+1, w => diff a n (w+a) - diff a n w

def geom (b : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => b^i + geom b i

theorem telescope (b : ℝ) (i : ℕ) : geom b i * (b-1) = b^i - 1 := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom,add_mul,ih,pow_succ]
    ring

private theorem next (a b w n : ℝ) (h : b ≠ 1) :
    b * (w+a+n*a+n*a/(b-1)) - (w+n*a+n*a/(b-1)) =
      (b-1) * (w+(n+1)*a+(n+1)*a/(b-1)) := by
  have hn := sub_ne_zero.mpr h
  field_simp
  ring

theorem difference (q n : ℕ) (hq : 1 ≤ q) (w : ℤ) :
    diff (160*q) n w =
    beta^w * (beta^(160*q)-1)^n * ((w:ℝ) + n*(160*q) + offset q n) := by
  induction n generalizing w with
  | zero => simp [diff,offset,mul_comm]
  | succ n ih =>
    rw [diff,ih,ih,zpow_add₀ beta0.ne',zpow_natCast]
    unfold offset
    push_cast
    have e := next (160*q) (beta^(160*q)) w n
      (one_lt_pow₀ beta1 (by omega : 160*q ≠ 0)).ne'
    rw [pow_succ (beta^(160*q)-1)]
    linear_combination beta^w * (beta^(160*q)-1)^n * e

def index (i : ℤ) (q n : ℕ) := i - (n : ℤ)*(160*q)

theorem weight (i : ℤ) (q n : ℕ) (hq : 1 ≤ q) :
    diff (160*q) n (index i q n) =
    beta^(index i q n) * (beta^(160*q)-1)^n * ((i:ℝ) + offset q n) := by
  rw [difference q n hq]
  have e : (index i q n : ℝ) + n*(160*q) = i := by
    unfold index
    push_cast
    ring
  rw [e]

def scaleBy (w : ℤ) (q n : ℕ) := beta^w * (beta^(160*q)-1)^n

/-- Only powers and one finite difference of weighted powers appear here.
For a scalar numerator Y the uncorrected denominator is (β^q−1)^n. -/
def residual (Y : ℝ) (w : ℤ) (q n : ℕ) :=
  beta^w * (Y*(geom (beta^q) 160)^n) - diff (160*q) n w

theorem multiplier_pos (w : ℤ) (q n : ℕ) (hq : 1 ≤ q) : 0 < scaleBy w q n :=
  mul_pos (zpow_pos beta0 _) (pow_pos (sub_pos.mpr
    (one_lt_pow₀ beta1 (by omega : 160*q ≠ 0))) _)

theorem adjusted (Y : ℝ) (i : ℤ) (q n : ℕ) (hq : 1 ≤ q) :
    residual Y (index i q n) q n =
      scaleBy (index i q n) q n * (Y/(beta^q-1)^n - (i:ℝ) - offset q n) := by
  have he : beta^(160*q)-1 = geom (beta^q) 160 * (beta^q-1) := by
    rw [telescope,Nat.mul_comm 160 q,pow_mul]
  have hp := pow_ne_zero n (sub_ne_zero.mpr (one_lt_pow₀ beta1 (by omega : q ≠ 0)).ne')
  rw [residual,weight _ _ _ hq,scaleBy,he,mul_pow]
  field_simp
  ring

theorem compare (Y r : ℝ) (i : ℤ) (q n : ℕ) (hq : 1 ≤ q) :
    |Y/(beta^q-1)^n - (i:ℝ) - offset q n| < r ↔
    |residual Y (index i q n) q n| < scaleBy (index i q n) q n * r := by
  have hp := multiplier_pos (index i q n) q n hq
  rw [adjusted _ _ _ _ hq,abs_mul,abs_of_pos hp,mul_lt_mul_iff_right₀ hp]

theorem compare_lower (Y r : ℝ) (i : ℤ) (q n : ℕ) (hq : 1 ≤ q) :
    r < |Y/(beta^q-1)^n - (i:ℝ) - offset q n| ↔
    scaleBy (index i q n) q n * r < |residual Y (index i q n) q n| := by
  have hp := multiplier_pos (index i q n) q n hq
  rw [adjusted _ _ _ _ hq,abs_mul,abs_of_pos hp,mul_lt_mul_iff_right₀ hp]

end
end Extensions.Flatten
