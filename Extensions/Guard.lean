import Extensions.Period

/-! Neutral.md, the internal negated test. This is a semantic lemma.
The separate arithmetic argument must give totality, bounded decoding
and exact comparisons for all representative rows. -/
namespace Extensions.Guard

/-- The semantics of the forbidden test is preserved even if some offsets
have several encodings. Negative tests need *both* directions. -/
theorem forbidden {Row : Type} (h W T : ℕ) (val : Row → ℕ)
    (allowed : Row → Row → Prop) (bad : Row → Row → Prop)
    (test : ℕ → ℕ → Prop)
    (total : ∀ w u, h ≤ w → w ≤ W → w ≤ u → u ≤ w+T →
      ∃ r s, allowed r s ∧ val r = w ∧ val s = u)
    (bounds : ∀ r s, allowed r s →
      h ≤ val r ∧ val r ≤ W ∧ val r ≤ val s ∧ val s ≤ val r+T)
    (exactTest : ∀ r s, allowed r s → (bad r s ↔ test (val r) (val s))) :
    (¬ ∃ r s, allowed r s ∧ bad r s) ↔
      ∀ w u, h ≤ w → w ≤ W → w ≤ u → u ≤ w+T → ¬ test w u := by
  constructor
  · intro hn w u hw hW hu hT hb
    obtain ⟨r,s,ha,hr,hs⟩ := total w u hw hW hu hT
    exact hn ⟨r,s,ha,(exactTest r s ha).mpr (by rw [hr,hs]; exact hb)⟩
  · rintro hon ⟨r,s,ha,hb⟩
    obtain ⟨hw,hW,hu,hT⟩ := bounds r s ha
    exact hon _ _ hw hW hu hT ((exactTest r s ha).mp hb)

/-- For each shift the bad interval can have only the floor as its
integer witness. This converts two bounded row offsets into a test over
the whole interval of shifts, under the displayed floor bounds. -/
theorem shift_test (h W T : ℕ) (f : ℕ → ℝ) (τ : ℝ) (pos : 0 < τ)
    (floorBound : ∀ j ≤ T, (h : ℤ) ≤ ⌊f j⌋ ∧ ⌊f j⌋ ≤ (W : ℤ)) :
    (∀ w u : ℕ, h ≤ w → w ≤ W → w ≤ u → u ≤ w+T →
      ¬ (τ ≤ f (u-w) - w ∧ f (u-w) - w ≤ 1-τ)) ↔
    ∀ j ≤ T, f j - (⌊f j⌋ : ℝ) < τ ∨ 1-τ < f j - (⌊f j⌋ : ℝ) := by
  constructor
  · intro ht j hj
    obtain ⟨hl,hu⟩ := floorBound j hj
    let w := ⌊f j⌋.toNat
    have he : (w : ℤ) = ⌊f j⌋ := by dsimp [w]; omega
    have ha := ht w (w+j) (by omega) (by omega) (by omega) (by omega)
    rw [Nat.add_sub_cancel_left] at ha
    rw [← he, Int.cast_natCast]
    by_cases hlt : f j - w < τ
    · exact Or.inl hlt
    · exact Or.inr (lt_of_not_ge (fun hb => ha ⟨not_lt.mp hlt,hb⟩))
  · rintro ht w u _ _ hle hT ⟨hl,hu⟩
    have he : ⌊f (u-w)⌋ = (w : ℤ) := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have ha := ht (u-w) (by omega)
    rw [he, Int.cast_natCast] at ha
    rcases ha with ha|ha <;> linarith

end Extensions.Guard
