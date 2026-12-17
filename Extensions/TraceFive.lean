import Extensions.Separated

/-!
The sequence n * Tr(beta^n) as a positive integral two-coordinate recurrence.
The predicate uses the original FixedQuery.Eliminate.Query syntax.
-/
namespace FixedQuery.TraceFive
open Eliminate

def step (p : ℕ × ℕ) : ℕ × ℕ :=
  (2*p.1 + p.2, p.1 + 3*p.2)

def state : ℕ → ℕ × ℕ
  | 0 => (2,1)
  | n+1 => step (state n)

def tr (n : ℕ) : ℕ := (state n).1

def term (n : ℕ) : ℕ := n * tr n

theorem trace_initial : tr 0 = 2 ∧ tr 1 = 5 := by decide

theorem trace_rec (n : ℕ) : tr (n+2) + 5 * tr n = 5 * tr (n+1) := by
  simp only [tr,state,step]
  omega

theorem state_comp : Primrec state := by
  open Primrec in
    have h : Primrec₂ (fun (_ : ℕ) (p : ℕ × (ℕ × ℕ)) => step p.2) := by
      exact (nat_add.comp (nat_mul.comp (const 2) (fst.comp (snd.comp snd))) (snd.comp (snd.comp snd))).pair
        (nat_add.comp (fst.comp (snd.comp snd)) (nat_mul.comp (const 3) (snd.comp (snd.comp snd))))
    refine (((const ((2,1) : ℕ × ℕ)).nat_rec h).comp Primrec.id Primrec.id).of_eq ?_
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state]
      exact congrArg step ih

theorem term_comp : Computable term :=
  (Primrec.nat_mul.comp Primrec.id (Primrec.fst.comp state_comp)).to_comp

theorem state_bound (n : ℕ) :
    (state n).1 ≤ 2 * 4^n ∧ (state n).2 ≤ 2 * 4^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [state, pow_succ]
    unfold step
    omega

theorem state_div (t n : ℕ) (hn : 2*t ≤ n) :
    5^t ∣ (state n).1 ∧ 5^t ∣ (state n).2 := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
    obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := ih k (by omega)
    simp only [state,step,ha,hb,pow_succ]
    constructor
    · exact ⟨a+b,by ring⟩
    · exact ⟨a+2*b,by ring⟩

def sequence : GapData where
  f := term
  comp := term_comp
  start H := Table.width (8*H) 1 + 2

theorem allowance {i H : ℕ} (hh : 1 ≤ H) (hi : sequence.start H ≤ i) :
    2^i + H * (2^(i+1) * (2 * 4^(2^(i+1)))) < 5^(2^(i+1)) := by
  change Table.width (8*H) 1 + 2 ≤ i at hi
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1, by omega⟩
  let m := 2^j
  have hm : Table.width (8*H) 1 ≤ m := (show Table.width (8*H) 1 ≤ j by omega).trans
    (Nat.lt_two_pow_self.le)
  have hc : 8*H*(1+m) < 2^m := by
    suffices ∀ u, Table.width (8*H) 1 ≤ u → 8*H*(1+u) < 2^u from this m hm
    intro u hu
    induction u, hu using Nat.le_induction with
    | base => simpa only [one_mul] using Table.width_bound (8*H) 1
    | succ u _ ih =>
      rw [pow_succ, ← Nat.add_assoc, Nat.mul_add (8*H) (1+u), Nat.mul_one]
      have h := Nat.le_mul_of_pos_right (8*H) (by omega : 0 < 1+u)
      omega
  have he : 2^(j+1+1) = 4*m := by unfold m; ring
  have hc' : 2^(j+1) ≤ 4^(4*m) := by
    refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) (Nat.pow_le_pow_left (by decide : 2 ≤ 4) _)
    have : j < m := Nat.lt_two_pow_self
    omega
  rw [he]
  calc
    _ ≤ 4^(4*m) + H * (4*m * (2 * 4^(4*m))) := Nat.add_le_add_right hc' _
    _ = (1 + 8*H*m) * 4^(4*m) := by ring
    _ < 2^m * 4^(4*m) := Nat.mul_lt_mul_of_pos_right (by
      rw [Nat.mul_add, Nat.mul_one] at hc
      omega) (by exact Nat.pow_pos (by decide))
    _ = (2 * 4^4)^m := by rw [mul_pow, pow_mul]
    _ ≤ (5^4)^m := Nat.pow_le_pow_left (by decide) _
    _ = _ := by rw [pow_mul]

theorem cut : sequence.Cut := by
  intro ι H i hH hi L G a x ha _haG hl hg hne
  let t := 2^(i+1)
  have low : (∑ j ∈ L, (a j * sequence.term (x j)).natAbs) ≤ H * (t * (2 * 4^t)) := by
    apply le_trans _ (Nat.mul_le_mul_right _ ha)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [Int.natAbs_mul]
    change _ * (↑(term (x j)) : ℤ).natAbs ≤ _
    rw [Int.natAbs_natCast]
    have hn : x j ≤ t := (hl j hj).le
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hn
      ((state_bound (x j)).1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hn))))
  have high : (↑(5^t : ℕ) : ℤ) ∣ ∑ j ∈ G, a j * sequence.term (x j) := by
    apply Finset.dvd_sum
    intro j hj
    have hn : 2*t ≤ x j := by
      dsimp [t]
      rw [Nat.mul_comm,← pow_succ]
      exact hg j hj
    apply dvd_mul_of_dvd_right
    change (↑(5^t : ℕ) : ℤ) ∣ ↑(x j * tr (x j))
    exact_mod_cast (dvd_mul_of_dvd_right (state_div t (x j) hn).1 (x j))
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr high)
  rw [Int.natAbs_natCast] at h
  exact lt_of_le_of_lt (Nat.add_le_add_left low _) ((allowance hH hi).trans_le h)

theorem every_fixed_trace_query {n : ℕ} (p : Query Unit Empty (Fin n) Empty) :
    ComputablePred (fun x : Fin n → ℕ =>
      p.sat (fun _ i => (↑(i * tr i) : ℤ)) Empty.elim (fun a => (x a : ℤ)) Empty.elim) :=
  GapFront.every_fixed_query sequence cut p

end FixedQuery.TraceFive
