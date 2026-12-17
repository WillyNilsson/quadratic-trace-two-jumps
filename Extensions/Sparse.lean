import Extensions.Guard
import Mathlib.Data.Int.ModEq

/-! Recovering actual index colours from the values of the sparse
one-angle example. The coefficient c may be any integer. -/
namespace Extensions.Sparse

def tr : ℕ → ℤ
  | 0 => 2
  | 1 => 6
  | n+2 => 6*tr (n+1) - 25*tr n

def term (c : ℤ) (n : ℕ) := (c-2*n)*5^n + (n : ℤ)*tr n

theorem trace_complex (n : ℕ) :
    (tr n : ℂ) = (3+4*Complex.I)^n + (3-4*Complex.I)^n := by
  have roots (z : ℂ) (e : z^2+25=6*z) (k : ℕ) :
      z^(k+2)=6*z^(k+1)-25*z^k := by
    rw [pow_add,pow_succ]
    linear_combination z^k * e
  have hp : (3+4*Complex.I)^2+25=6*(3+4*Complex.I) := by
    linear_combination 16 * Complex.I_sq
  have hm : (3-4*Complex.I)^2+25=6*(3-4*Complex.I) := by
    linear_combination 16 * Complex.I_sq
  induction n using Nat.twoStepInduction with
  | zero => norm_num [tr]
  | one => norm_num [tr]
  | more n h0 h1 =>
    rw [tr]
    push_cast
    rw [h1,h0,roots _ hp,roots _ hm]
    ring

private theorem residue (n : ℕ) (hn : 1 ≤ n) : tr n ≡ 1 [ZMOD 5] := by
  induction n using Nat.twoStepInduction with
  | zero => omega
  | one => decide
  | more n _ ih =>
    rw [tr]
    have h := (ih (by omega)).mul_left 6
    have hz : (25 : ℤ)*tr n ≡ 0 [ZMOD 5] := by
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (by decide) _)
    exact (h.sub hz).trans (by decide)

private def diff (k n : ℕ) := tr (n+5^k) - tr n

private theorem rec_diff (k n : ℕ) :
    diff k (n+2) = 6*diff k (n+1) - 25*diff k n := by
  unfold diff
  rw [show n+2+5^k = n+5^k+2 by omega, show n+1+5^k=n+5^k+1 by omega,
      tr, tr]
  ring

/-- A block of 5^k steps gains one extra power of 5 after a short transient. -/
theorem period (k n : ℕ) (hn : k+1 ≤ n) :
    (5 : ℤ)^(k+1) ∣ tr (n+5^k) - tr n := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, zero_add, pow_one]
    exact Int.modEq_iff_dvd.mp ((residue n hn).trans (residue (n+1) (by omega)).symm)
  | succ k ih =>
    let m := (5 : ℤ)^(k+1)
    have step (i : ℕ) (hi : k+2 ≤ i) :
        diff k (i+1) ≡ diff k i [ZMOD m*5] := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
      have h₀ : m ∣ diff k j := ih j (by omega)
      have h₁ : m ∣ diff k (j+1) := ih _ (by omega)
      obtain ⟨a,ha⟩ := h₀
      obtain ⟨b,hb⟩ := h₁
      rw [Int.modEq_iff_dvd, rec_diff, ha, hb]
      exact ⟨5*a-b,by ring⟩
    have shift (i : ℕ) : diff k (n+i) ≡ diff k n [ZMOD m*5] := by
      induction i with
      | zero => exact Int.ModEq.refl _
      | succ i ih => exact (step (n+i) (by omega)).trans ih
    have zero : 5 * diff k n ≡ 0 [ZMOD m*5] := by
      obtain ⟨a,ha⟩ := ih n (by omega)
      exact Int.modEq_zero_iff_dvd.mpr ⟨a,by unfold diff m; rw [ha]; ring⟩
    have telescope : ∀ i : ℕ, tr (n+i*5^k) - tr n ≡
        (i : ℤ)*diff k n [ZMOD m*5] := by
      intro i
      induction i with
      | zero => simp
      | succ i hi =>
        rw [Nat.succ_mul, ← Nat.add_assoc, Int.natCast_succ, add_mul, one_mul]
        have he := hi.add (shift (i*5^k))
        unfold diff at he ⊢
        convert he using 1
        abel
    rw [pow_succ (5:ℤ),pow_succ' (5:ℕ)]
    exact Int.modEq_zero_iff_dvd.mp ((telescope 5).trans zero)

private theorem eq_tr (k n m : ℕ) (hn : k+1 ≤ n) (hm : k+1 ≤ m)
    (h : n ≡ m [MOD 5^k]) : tr n ≡ tr m [ZMOD 5^(k+1)] := by
  have up (x y : ℕ) (hx : k+1 ≤ x) (le : x ≤ y) (eq : x ≡ y [MOD 5^k]) :
      tr x ≡ tr y [ZMOD 5^(k+1)] := by
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' le).mp eq
    rw [show y = x + 5^k*j by omega]
    clear hj le eq
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact ih.trans (Int.modEq_iff_dvd.mpr (period _ _ (by omega)))
  rcases le_total n m with le|le
  · exact up n m hn le h
  · exact (up m n hm le h.symm).symm

/-- On each level the observable map is the identity on the next digit,
up to translation determined by the lower digits. -/
theorem next_digit (c : ℤ) (k n m : ℕ) (hn : k+1 ≤ n) (hm : k+1 ≤ m)
    (h : n ≡ m [MOD 5^k]) :
    term c n - term c m ≡ (n : ℤ) - m [ZMOD 5^(k+1)] := by
  have base (i : ℕ) (hi : k+1 ≤ i) :
      term c i ≡ (i : ℤ)*tr i [ZMOD 5^(k+1)] := by
    unfold term
    rw [Int.modEq_iff_dvd]
    rw [show (i:ℤ)*tr i - ((c-2*i)*5^i+i*tr i) = -(c-2*i)*5^i by ring]
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ hi) _
  have hn' : (n : ℤ) ≡ m [ZMOD 5^k] := by
    simpa only [Int.natCast_pow,show ((5 : ℕ) : ℤ)=5 by rfl] using Int.natCast_modEq_iff.mpr h
  apply ((base n hn).sub ((base m hm).trans ((eq_tr k n m hn hm h).symm.mul_left (m:ℤ)))).trans
  rw [← sub_mul, Int.modEq_iff_dvd]
  rw [show (n:ℤ)-m - ((n:ℤ)-m)*tr n = ((m:ℤ)-n)*(tr n-1) by ring, pow_succ]
  exact mul_dvd_mul (Int.modEq_iff_dvd.mp hn')
    (Int.modEq_iff_dvd.mp (residue n (by omega)).symm)

theorem index_iff (c : ℤ) (k n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) :
    term c n ≡ term c m [ZMOD 5^k] ↔ n ≡ m [MOD 5^k] := by
  induction k with
  | zero => simp [Int.ModEq, Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have step (h : n ≡ m [MOD 5^k]) :
        term c n ≡ term c m [ZMOD 5^(k+1)] ↔ n ≡ m [MOD 5^(k+1)] := by
      have hh := next_digit c k n m hn hm h
      rw [← Int.natCast_modEq_iff,Int.natCast_pow,show ((5 : ℕ) : ℤ)=5 by rfl]
      rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd]
      have h' := hh.neg.dvd_iff
      simpa only [neg_sub] using h'
    constructor
    · intro he
      have h := (ih (by omega) (by omega)).mp
        (Int.ModEq.of_dvd (pow_dvd_pow 5 (Nat.le_succ k)) he)
      exact (step h).mp he
    · intro he
      exact (step (Nat.ModEq.of_dvd (pow_dvd_pow 5 (Nat.le_succ k)) he)).mpr he

/-- A single additive congruence with an explicit constant tests a
prescribed time residue on the entire tail, also after clipping. -/
theorem time_colour (c : ℤ) (k n r : ℕ) (hn : k ≤ n) :
    term c n ≡ term c (k*5^k+r) [ZMOD 5^k] ↔ n ≡ r [MOD 5^k] := by
  have hr : k ≤ k*5^k+r := by
    have hu : 1 ≤ 5^k := Nat.one_le_pow _ _ (by decide)
    exact le_trans (Nat.le_mul_of_pos_right _ hu) (by omega)
  rw [index_iff c k n _ hn hr]
  simp [Nat.ModEq,Nat.add_mod]

end Extensions.Sparse
