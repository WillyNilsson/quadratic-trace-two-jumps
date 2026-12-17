import Extensions.Conjugates
import Extensions.Addresses

namespace Extensions.Signals
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates

variable {n : ℕ} {a M R : ℕ} {k : Col n → ℕ} {w : ℤ}

def coeff (b : Bool) (w : ℤ) := if b then w else 1
def read (b : Bool) (k : Col n → ℕ) (s : ℕ) : ℝ :=
  if b then rem (layout n) s k else tr s

theorem at_row (h : Sharp (layout n) a k R) (lo : -(R:ℤ) ≤ w) (hi : w ≤ R) :
    Guard (layout n) a k (rowAt a w) ∧ ((rowAt a w:ℕ):ℤ) = a+w ∧
    4*(2*R)+64 ≤ rowAt a w := by
  obtain ⟨le,ha⟩ := limits h
  unfold rowAt Guard
  omega

theorem local_error (b : Bool) (h : Sharp (layout n) a k R)
    (lo : -(R:ℤ) ≤ w) (hi : w ≤ R) :
    |read b k (rowAt a w)/beta^(rowAt a w)-(coeff b w:ℝ)| * beta^(2*R) ≤ 4 := by
  obtain ⟨hg,eq,hn⟩ := at_row h lo hi
  let s := rowAt a w
  cases b with
  | false =>
    have pa := pow_pos beta0 s
    have e : read false k s /beta^s-(coeff false w:ℝ) = ratio s := by
      simp only [read,coeff,Bool.false_eq_true,if_false,trace_formula,Int.cast_one,ratio]
      rw [add_div,div_self pa.ne'];ring
    change |read false k s /beta^s-(coeff false w:ℝ)| * _ ≤ _
    rw [e,abs_of_pos (pos s)]
    have h₁ := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 10000*((s:ℝ)+1) by
      linarith [Nat.cast_nonneg (α:=ℝ) s]) (pos s).le
    have h₂ := mul_le_mul_of_nonneg_right h₁ (pow_pos beta0 (2*R)).le
    linarith [show 10000*((s:ℝ)+1)*ratio s*beta^(2*R)<1 from speed hn]
  | true =>
    have e : (s:ℝ) = a+(w:ℝ) := by exact_mod_cast eq
    let m := mass (layout n) beta k
    let f := rem (layout n) s k/beta^s
    have h₁ : |f-((s:ℝ)-m)| * beta^(2*R) < 1 := error (translate h hg) hn
    have h₂ : |(a:ℝ)-m| * beta^(2*R)<3 := precision h
    change |f-(w:ℝ)| * _ ≤ _
    rw [show f-(w:ℝ)=f-((s:ℝ)-m)+((a:ℝ)-m) by rw [e];ring]
    apply (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos beta0 _).le).trans
    rw [add_mul];linarith

theorem calibrated (b : Bool) (h : Sharp (layout n) a k R)
    (low : 1 ≤ M) (le : M ≤ R) (lo : -(M:ℤ) ≤ w) (hi : w ≤ M) :
    Good a R M 2 ((coeff b w:ℝ)*beta^w) (read b k (rowAt a w)) := by
  let d := ((M:ℤ)+w).toNat
  have hd : d ≤ 2*M := by unfold d;omega
  have hl : -(R:ℤ) ≤ w := by omega
  have hu : w ≤ R := by omega
  constructor
  · rw [mul_left_comm,move M w lo]
    refine ⟨_,(powers d).scale (coeff b w),?_⟩
    rw [abs_mul,abs_of_pos (pow_pos gamma0 d)]
    have hc : |(coeff b w:ℝ)| ≤ beta^M := by
      apply le_trans _ (Measure.linear M)
      have hh : |coeff b w| ≤ (M:ℤ) := by rw [abs_le];unfold coeff;split <;> omega
      exact_mod_cast hh
    have hg : gamma^d ≤ beta^(2*M) := (pow_le_pow_left₀ gamma0.le
      (show gamma ≤ beta by linarith [Separation.split]) d).trans (pow_le_pow_right₀ beta1.le hd)
    apply (mul_le_mul hc hg (pow_pos gamma0 _).le (pow_pos beta0 _).le).trans
    rw [← pow_add];exact pow_le_pow_right₀ beta1.le (by omega)
  · let s := rowAt a w
    have hw : beta^a * beta^w = beta^s :=
      move _ w (by have := limits h;omega)
    have pw := zpow_pos beta0 w
    have pw' : beta^w ≤ beta^M := by
      rw [← zpow_natCast]
      exact zpow_le_zpow_right₀ beta1.le hi
    have he : read b k s/beta^a-(coeff b w:ℝ)*beta^w =
        (read b k s /beta^s-(coeff b w:ℝ))*beta^w := by
      rw [sub_mul,← hw]
      field_simp [beta0.ne',pw.ne']
    rw [he,abs_mul,abs_of_pos pw,mul_right_comm]
    apply (mul_le_mul (local_error b h hl hu) pw' pw.le (by norm_num)).trans
    have hb : (4:ℝ) ≤ beta^2 := by nlinarith [beta3]
    apply (mul_le_mul_of_nonneg_right hb (pow_pos beta0 M).le).trans
    rw [← pow_add];exact pow_le_pow_right₀ beta1.le (by omega)

end
end Extensions.Signals
