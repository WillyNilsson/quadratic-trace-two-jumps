import Extensions.Markers

/-! The integer trace test for a table and its uniqueness under guarded
translations. All constants are fixed. -/
namespace Extensions.Tables
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Markers Finset
noncomputable section

def ratio (s : ℕ) := gamma^s / beta^s
theorem gamma1 : 1 < gamma := by linarith [minor.low]
theorem gamma0 : 0 < gamma := by linarith [minor.low]
theorem bal : gamma*2 ≤ beta := by linarith [split,major.high]
theorem pos (s : ℕ) : 0 < ratio s :=
  div_pos (pow_pos gamma0 s) (pow_pos beta0 s)
theorem small (s : ℕ) : ratio s ≤ 1 :=
  (div_le_one (pow_pos beta0 s)).mpr
    (pow_le_pow_left₀ gamma0.le (by linarith [split]) s)

private theorem fast {s : ℕ} (h : 64 ≤ s) :
    10000*((s:ℝ)+1) < 2^(s/2) := by
  have aux (k : ℕ) (hk : 32 ≤ k) : 10000*((2:ℝ)*k+2) < 2^k := by
    induction k,hk using Nat.le_induction with
    | base => norm_num
    | succ k _ ih =>
      rw [pow_succ]
      push_cast
      linarith
  have h₁ : s+1 ≤ 2*(s/2)+2 := by omega
  have h₂ : (s:ℝ)+1 ≤ 2*↑(s/2)+2 := by exact_mod_cast h₁
  linarith [aux (s/2) (by omega)]

theorem speed {s n : ℕ} (h : 4*n+64 ≤ s) :
    10000*((s:ℝ)+1) * ratio s * beta^n < 1 := by
  have hp := pow_le_pow_left₀ (mul_nonneg gamma0.le (by norm_num)) bal s
  rw [mul_pow] at hp
  have hb : ratio s * 2^s ≤ 1 := by
    unfold ratio
    rw [div_mul_eq_mul_div,div_le_one (pow_pos beta0 _)]
    exact hp
  have hn : beta^n ≤ (2:ℝ)^(2*n) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ beta0.le (by norm_num;exact major.high) n
  calc
    _ = (10000*((s:ℝ)+1)*beta^n)*ratio s := by ring
    _ < (2^(s/2)*2^(2*n))*ratio s := mul_lt_mul_of_pos_right
      (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (fast (by omega : 64 ≤ s)) hn
        (by positivity) (by positivity)) (pos s)
    _ ≤ 2^s * ratio s := by
      rw [← pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (pos s).le
    _ ≤ 1 := by rwa [mul_comm]

theorem tiny {s : ℕ} (h : 64 ≤ s) : 10000*((s:ℝ)+1) * ratio s < 1 := by
  simpa using speed (n:=0) (s:=s) h

theorem huge {s : ℕ} (h : 64 ≤ s) : 10000*((s:ℝ)+1) < beta^s :=
  (fast h).trans_le ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (show s/2 ≤ s by omega)).trans (pow_le_pow_left₀ (by norm_num) (by linarith [beta3]) _))

variable {J : Type} [Fintype J] (D : Layout J)
def readings (s : ℕ) (y : J → ℕ) : ℝ :=
  (term s:ℝ) - ∑ i, (D.sign i:ℝ)*tr (y i)
def rem (s : ℕ) (k : J → ℕ) : ℝ := readings D s (fun i => s+k i)
def Coarse (s : ℕ) (k : J → ℕ) :=
  Sorted D k ∧ 64 ≤ s ∧ 64 ≤ k D.first ∧
    32*|rem D s k| < tr (s+k D.first)
def Guard (a : ℕ) (k : J → ℕ) (s : ℕ) := s ≤ a+k D.first ∧ a ≤ s+k D.first

theorem formula (s : ℕ) (k : J → ℕ) :
    rem D s k / beta^s = ((s:ℝ)-mass D beta k) +
      ratio s * ((s:ℝ)-mass D gamma k) := by
  rw [rem,readings,term,Nat.cast_mul,trace_formula,ratio,mass,mass]
  simp only [trace_formula,pow_add,mul_add,sum_add_distrib]
  have rewriteSum (b : ℝ) :
      ∑ i, (D.sign i:ℝ) * (b^s * b^(k i)) = b^s * ∑ i, (D.sign i:ℝ)*b^(k i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [rewriteSum,rewriteSum]
  have h := beta0
  field_simp
  ring

theorem trace_bound (s n : ℕ) :
    beta^n ≤ (tr (s+n):ℝ)/beta^s ∧ (tr (s+n):ℝ)/beta^s ≤ 2*beta^n := by
  rw [trace_formula, le_div_iff₀ (pow_pos beta0 _),div_le_iff₀ (pow_pos beta0 _)]
  have g : gamma^(s+n) ≤ beta^(s+n) :=
    pow_le_pow_left₀ gamma0.le (by linarith [split]) _
  rw [pow_add beta] at g ⊢
  constructor <;> linarith [pow_pos gamma0 (s+n)]

variable {D} {a s : ℕ} {k l : J → ℕ}

theorem size (h : Coarse D s k) :
    (∀ i, beta^(k i) ≤ 2*s) ∧ |mass D gamma k| ≤ 4*s ∧
    (s:ℝ) ≤ 4 * beta^(Finset.univ.sup k) := by
  obtain ⟨so,hs,_,hc⟩ := h
  obtain ⟨i,hi,hu,h₁,h₂,h₃⟩ := sizes so
  have hk : beta^(k D.first) ≤ beta^i := pow_le_pow_right₀ beta1.le hi
  have hm : 32*|rem D s k / beta^s| < 2*beta^i := by
    rw [abs_div,abs_of_pos (pow_pos beta0 s), ← mul_div_assoc]
    exact (div_lt_div_of_pos_right hc (pow_pos beta0 _)).trans_le
      ((trace_bound s _).2.trans (by linarith))
  rw [formula] at hm
  have e := tiny hs
  have ep := pos s
  have he : |ratio s * ((s:ℝ)-mass D gamma k)| ≤ s/100 + beta^i/100 := by
    rw [abs_mul,abs_of_pos ep]
    have h₄ := mul_le_mul_of_nonneg_left (abs_sub (s:ℝ) (mass D gamma k)) ep.le
    rw [abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) s)] at h₄
    have hr : ratio s ≤ 1/10000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h₃ ep.le,pow_pos beta0 i]
  rw [abs_le] at he
  have hn : |(s:ℝ)-mass D beta k + ratio s*(s-mass D gamma k)| < 2*beta^i/32 := by linarith
  rw [abs_lt] at hn
  have b : beta^i ≤ 2*s := by
    rcases le_total 0 (mass D beta k) with hh|hh
    · rw [abs_of_nonneg hh] at h₁;linarith
    · rw [abs_of_nonpos hh] at h₁;linarith
  refine ⟨fun j => (pow_le_pow_right₀ beta1.le (hu j)).trans b,by linarith,?_⟩
  have up : 90*beta^i ≤ 110*beta^(univ.sup k) := by
    obtain ⟨j,hj,hmax⟩ := exists_max_image univ D.rank ⟨D.first,mem_univ _⟩
    have ht := mass_ends so j (fun w => hmax w (mem_univ _)) beta0.le le_rfl
    have hmax' : beta^(k j) ≤ beta^(univ.sup k) :=
      pow_le_pow_right₀ beta1.le (le_sup (mem_univ j))
    have hg := abs_sub (mass D beta k - (D.sign j:ℝ)*beta^(k j)) (-((D.sign j:ℝ)*beta^(k j)))
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul,D.unit,one_mul,
      abs_of_pos (pow_pos beta0 _)] at hg
    linarith
  linarith [le_abs_self (mass D beta k)]

end
end Extensions.Tables
