import Extensions.Separation

/-! Working directly on the expanding line. At resolution t, taking a label
amounts to rounding each fractional coordinate down on a 2^t grid. -/
namespace Extensions.Orbit
open Extensions.Separation Extensions.Quadratic Extensions.Shadow FixedQuery.TraceFive
open Finset Polynomial
noncomputable section

def point (i : ℕ) := beta^i • v
def m (i : ℕ) : Plane := ((⌊(point i).1⌋ : ℝ), (⌊(point i).2⌋ : ℝ))
def frac (i : ℕ) := point i - m i

theorem integral_m (i : ℕ) : m i ∈ grid := ⟨_,_,rfl⟩

theorem shift (i h : ℕ) : point (i+h) = (A^h) (point i) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ' A,Module.End.mul_apply, ← ih]
    unfold point
    rw [map_smul,eigen,smul_smul,Nat.add_succ,pow_succ]

theorem projected {b : ℝ} (hb : Root b) (i h : ℕ) :
    coord b (point (i+h)) = b^h * coord b (point i) := by
  have he := act hb (X^h) (point i)
  simpa only [map_pow, aeval_X,evX, ← shift] using he

theorem bounds (i : ℕ) :
    0 ≤ (frac i).1 ∧ (frac i).1 < 1 ∧ 0 ≤ (frac i).2 ∧ (frac i).2 < 1 :=
  ⟨Int.fract_nonneg _,Int.fract_lt_one _,Int.fract_nonneg _,Int.fract_lt_one _⟩

theorem frac_norm (i : ℕ) : ‖frac i‖ < 1 := by
  obtain ⟨a,b,c,d⟩ := bounds i
  rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg a,abs_of_nonneg c]
  exact max_lt b d

theorem frac_bound {b : ℝ} (hb : Root b) (i : ℕ) :
    |coord b (point i) - coord b (m i)| ≤ 5 := by
  rw [← coord_sub]
  exact (coord_bound hb _).trans (by have := frac_norm i; unfold frac at this; linarith)

theorem Root_power {b : ℝ} (hb : Root b) {t h : ℕ} (ht : 1 ≤ t) (hh : 48*t ≤ h) :
    1000 * (2:ℝ)^t < b^h := by
  have hl : 1 ≤ b := by linarith [hb.low]
  have h4 : 2 ≤ b^4 := by
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4/3) hb.low 4
    norm_num at hu
    linarith
  calc
    _ < 2^10 * (2:ℝ)^t := by gcongr; norm_num
    _ = (2:ℝ)^(10+t) := (pow_add _ _ _).symm
    _ ≤ (2:ℝ)^(12*t) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ (b^4)^(12*t) := by gcongr
    _ = b^(4*(12*t)) := (pow_mul _ _ _).symm
    _ ≤ b^h := pow_le_pow_right₀ hl (by omega)

abbrev Label (t : ℕ) := Fin (2^t) × Fin (2^t)
abbrev Shade := Fin 2 × Fin 2

def label (t i : ℕ) : Label t :=
  (Amplify.bin _ (by positivity) (point i).1,
   Amplify.bin _ (by positivity) (point i).2)

def shade (t i : ℕ) : Shade :=
  (⟨(label t i).1.val % 2,by omega⟩,⟨(label t i).2.val % 2,by omega⟩)

private theorem bin_close {t : ℕ} {a b : ℝ}
    (eq : Amplify.bin (2^t) (by positivity) a = Amplify.bin (2^t) (by positivity) b) :
    |Int.fract a - Int.fract b| * 2^t < 1 := by
  have he := congrArg Fin.val eq
  simp only [Amplify.bin,Nat.cast_pow,Nat.cast_ofNat] at he
  have ha := Nat.floor_le (mul_nonneg (Int.fract_nonneg a)
    (show (0:ℝ) ≤ 2^t by positivity))
  have hb := Nat.floor_le (mul_nonneg (Int.fract_nonneg b)
    (show (0:ℝ) ≤ 2^t by positivity))
  have ua := Nat.lt_floor_add_one (Int.fract a * 2^t)
  have ub := Nat.lt_floor_add_one (Int.fract b * 2^t)
  rw [he] at ha ua
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^t by positivity), ← abs_mul,abs_lt,sub_mul]
  constructor <;> linarith

theorem close {t i j : ℕ} (he : label t i = label t j) :
    ‖frac i-frac j‖ * (2:ℝ)^t < 1 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_mul_of_nonneg _ _ (by positivity),max_lt_iff]
  exact ⟨bin_close (t:=t) (a:=(point i).1) (b:=(point j).1) (congrArg Prod.fst he),
    bin_close (t:=t) (a:=(point i).2) (b:=(point j).2) (congrArg Prod.snd he)⟩

private theorem eq_bin {t : ℕ} {a b : ℝ}
    (hn : |Int.fract a - Int.fract b| * (2:ℝ)^t < 1)
    (he : (Amplify.bin (2^t) (by positivity) a).val%2 =
      (Amplify.bin (2^t) (by positivity) b).val%2) :
    Amplify.bin (2^t) (by positivity) a = Amplify.bin (2^t) (by positivity) b := by
  apply Fin.ext
  simp only [Amplify.bin,Nat.cast_pow,Nat.cast_ofNat] at he ⊢
  have hh (x : ℝ) : 0 ≤ Int.fract x * 2^t :=
    mul_nonneg (Int.fract_nonneg x) (by positivity)
  have ha := Nat.floor_le (hh a)
  have hb := Nat.floor_le (hh b)
  have ua := Nat.lt_floor_add_one (Int.fract a * 2^t)
  have ub := Nat.lt_floor_add_one (Int.fract b * 2^t)
  rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^t by positivity), ← abs_mul,abs_lt,sub_mul] at hn
  have h₁ : (⌊Int.fract a * 2^t⌋₊ : ℝ) < ⌊Int.fract b * 2^t⌋₊ + 2 := by linarith
  have h₂ : (⌊Int.fract b * 2^t⌋₊ : ℝ) < ⌊Int.fract a * 2^t⌋₊ + 2 := by linarith
  norm_cast at h₁ h₂
  push_cast at h₁ h₂
  omega

theorem eq_label {t i j : ℕ} (hs : shade t i = shade t j)
    (hn : ‖frac i-frac j‖ * (2:ℝ)^t < 1) : label t i=label t j := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,
    max_mul_of_nonneg _ _ (by positivity),max_lt_iff] at hn
  exact Prod.ext
    (eq_bin (t:=t) (a:=(point i).1) (b:=(point j).1) hn.1 (congrArg (fun s : Shade => s.1.val) hs))
    (eq_bin (t:=t) (a:=(point i).2) (b:=(point j).2) hn.2 (congrArg (fun s : Shade => s.2.val) hs))

end
end Extensions.Orbit
