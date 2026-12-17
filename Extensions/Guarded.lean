import Extensions.Tables
namespace Extensions.Guarded
open FixedQuery.TraceFive Extensions.Growth Extensions.Markers Extensions.Tables
open Finset
noncomputable section

variable {J : Type} [Fintype J] {D : Layout J} {a s R : ℕ} {k l : J → ℕ}

theorem margin (h : Coarse D a k) : 100*(k D.first+1) ≤ a := by
  have b := huge h.2.2.1
  have hh : (100:ℝ)*(k D.first+1) ≤ a := by linarith [(size h).1 D.first]
  exact_mod_cast hh

theorem error (h : Coarse D a k) {n : ℕ} (hn : 4*n+64 ≤ a) :
    |rem D a k / beta^a - ((a:ℝ)-mass D beta k)| * beta^n < 1 := by
  rw [formula,add_sub_cancel_left,abs_mul,abs_of_pos (pos _)]
  have he := abs_sub (a:ℝ) (mass D gamma k)
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) a)] at he
  have hv : |(a:ℝ)-mass D gamma k| ≤ 10000*((a:ℝ)+1) := by
    linarith [(size h).2.1]
  rw [mul_comm (ratio a)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hv (pos _).le) (pow_pos beta0 _).le) (speed hn)

theorem close (h : Coarse D a k) :
    10*|(a:ℝ)-mass D beta k| ≤ beta^(k D.first) := by
  have he := error (n:=0) h h.2.1
  rw [pow_zero,mul_one] at he
  have ha := abs_sub (rem D a k / beta^a) (rem D a k / beta^a - ((a:ℝ)-mass D beta k))
  rw [sub_sub_cancel] at ha
  have hm : 32*|rem D a k / beta^a| < 2*beta^(k D.first) := by
    rw [abs_div,abs_of_pos (pow_pos beta0 _), ← mul_div_assoc]
    exact (div_lt_div_of_pos_right h.2.2.2 (pow_pos beta0 _)).trans_le
      (trace_bound _ _).2
  linarith [huge h.2.2.1,Nat.cast_nonneg (α:=ℝ) (k D.first)]

/-- No proximity or translate assumption other than the two visible guard
comparisons. The candidate row's own first marker provides the backward guard. -/
theorem unique (base : Coarse D a k) (other : Coarse D s l)
    (hu : s ≤ a+k D.first) (hd : a ≤ s+l D.first) : k=l := by
  by_contra hn
  let M := max (k D.first) (l D.first)
  have hk : k D.first ≤ M := le_max_left _ _
  have hl : l D.first ≤ M := le_max_right _ _
  have hp := separation base.1 other.1 hn
  have h₁ := (close base).trans (pow_le_pow_right₀ beta1.le hk)
  have h₂ := (close other).trans (pow_le_pow_right₀ beta1.le hl)
  have e := huge (show 64 ≤ M from base.2.2.1.trans hk)
  have up : (s:ℝ) ≤ a+M := by exact_mod_cast (show s ≤ a+M by omega)
  have dn : (a:ℝ) ≤ s+M := by exact_mod_cast (show a ≤ s+M by omega)
  have ha := le_abs_self ((a:ℝ)-mass D beta k)
  have hb := neg_le_abs ((a:ℝ)-mass D beta k)
  have hc := le_abs_self ((s:ℝ)-mass D beta l)
  have hd' := neg_le_abs ((s:ℝ)-mass D beta l)
  change beta^M ≤ _ at hp
  rcases le_total (mass D beta k) (mass D beta l) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hp; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hp; linarith

def Sharp (D : Layout J) (a : ℕ) (k : J → ℕ) (R : ℕ) :=
  Coarse D a k ∧ 64 ≤ R ∧ 10*R ≤ k D.first ∧ |rem D a k| < tr (a-2*R)

theorem trace_back (a n : ℕ) (le : n ≤ a) :
    1 ≤ (tr (a-n):ℝ)/beta^a * beta^n ∧ (tr (a-n):ℝ)/beta^a * beta^n ≤ 2 := by
  have h : beta^a = beta^(a-n)*beta^n := by rw [← pow_add,Nat.sub_add_cancel le]
  rw [h, div_mul_eq_div_div,div_mul_cancel₀ _ (pow_pos beta0 _).ne']
  simpa only [Nat.add_zero,pow_zero,mul_one] using trace_bound (a-n) 0

theorem precision (h : Sharp D a k R) :
    |(a:ℝ)-mass D beta k| * beta^(2*R) < 3 := by
  have g := margin h.1
  have le := h.2.2.1
  have he := error h.1 (n:=2*R) (by omega)
  have ha := abs_sub (rem D a k / beta^a) (rem D a k / beta^a - ((a:ℝ)-mass D beta k))
  rw [sub_sub_cancel] at ha
  have hu := mul_le_mul_of_nonneg_right ha (pow_pos beta0 (2*R)).le
  have hh := mul_lt_mul_of_pos_right (div_lt_div_of_pos_right h.2.2.2
    (pow_pos beta0 a)) (pow_pos beta0 (2*R))
  rw [← abs_of_pos (pow_pos beta0 a),← abs_div] at hh
  rw [abs_of_pos (pow_pos beta0 a)] at hh
  linarith [(trace_back a (2*R) (by omega)).2]

theorem eta (h : Sharp D a k R) : |(a:ℝ)-mass D beta k| < 1 := by
  have h1 := h.2.1
  have hu := pow_le_pow_right₀ beta1.le (show 1 ≤ 2*R by omega)
  rw [pow_one] at hu
  nlinarith [precision h,beta3,abs_nonneg ((a:ℝ)-mass D beta k)]

theorem coarse_of (so : Sorted D k) (hs : 64 ≤ s) (hk : 64 ≤ k D.first)
    (a : |(s:ℝ)-mass D beta k| ≤ k D.first + 1)
    (g : |mass D gamma k| ≤ 8*s) : Coarse D s k := by
  refine ⟨so,hs,hk,?_⟩
  have ht := tiny hs
  have he := abs_sub (s:ℝ) (mass D gamma k)
  rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s)] at he
  have hu : |ratio s * ((s:ℝ)-mass D gamma k)| < 1 := by
    rw [abs_mul,abs_of_pos (pos _)]
    nlinarith [pos s]
  apply (div_lt_div_iff_of_pos_right (pow_pos beta0 s)).mp
  apply lt_of_lt_of_le _ (trace_bound _ _).1
  rw [mul_div_assoc,← abs_of_pos (pow_pos beta0 s),← abs_div,formula]
  linarith [abs_add_le ((s:ℝ)-mass D beta k) (ratio s * ((s:ℝ)-mass D gamma k)),
    huge hk,Nat.cast_nonneg (α:=ℝ) (k D.first)]

theorem translate (h : Sharp D a k R) (hs : Guard D a k s) : Coarse D s k := by
  obtain ⟨up,dn⟩ := hs
  have ma := margin h.1
  have hk := h.1.2.2.1
  have u : (s:ℝ) ≤ a+k D.first := by exact_mod_cast up
  have d : (a:ℝ) ≤ s+k D.first := by exact_mod_cast dn
  apply coarse_of h.1.1 (by omega) hk
  · have hh := eta h
    rw [abs_lt] at hh
    rw [abs_le]
    constructor <;> linarith
  · have lt : a ≤ 2*s := by omega
    linarith [(size h.1).2.1,show (a:ℝ) ≤ 2*s by exact_mod_cast lt]

end
end Extensions.Guarded
