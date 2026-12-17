import Extensions.Middle

/-! The two incidence estimates of Rigidity §§5–6. The input fibre bound is
the conclusion of the middle-cell argument for fixed endpoint labels and
one length. All the quantities are finite, with no asymptotic constants. -/

namespace Extensions.Incidence

open Finset

variable {I H A : Type} [Fintype I] [Fintype H] [Fintype A]

/-- Count a family of events by the label of the event. -/
theorem by_label [DecidableEq A] (f : I → A) (v : I → ℕ) (D : ℕ)
    (bound : ∀ a, ∑ i, (if f i = a then v i else 0) ≤ D)
    :
    ∑ i, v i ≤ Fintype.card A * D := by
  calc
    _ = ∑ i, ∑ a, if f i = a then v i else 0 := by simp
    _ = ∑ a, ∑ i, if f i = a then v i else 0 := sum_comm
    _ ≤ ∑ _a : A, D := sum_le_sum (fun a _ => bound a)
    _ = _ := by simp

/-- At non-rich sites a label pair can occur at only one distance,
although that distance may depend on the pair. -/
theorem nonrich [DecidableEq A] (pair : I → H → A × A) (D : ℕ)
    (one : ∀ i j h k, pair i h = pair j k → h = k)
    (middle : ∀ h a, ∑ i, (if pair i h = a then 1 else 0 : ℕ) ≤ D) :
    Fintype.card I * Fintype.card H ≤ Fintype.card A ^ 2 * D := by
  let f : I × H → A × A := fun p => pair p.1 p.2
  have hb (a : A × A) : ∑ p, (if f p = a then 1 else 0 : ℕ) ≤ D := by
    by_cases h : ∃ p, f p = a
    · obtain ⟨⟨j,k⟩,hj⟩ := h
      rw [Fintype.sum_prod_type]
      have vanish (i : I) (s : H) (hne : s ≠ k) : f (i,s) ≠ a := by
        intro he
        exact hne (one i j s k (he.trans hj.symm))
      refine le_trans (le_of_eq ?_) (middle k a)
      apply sum_congr rfl
      intro i _
      rw [sum_eq_single k]
      · intro s _ hne
        exact if_neg (vanish i s hne)
      · simp
    · have h : ∀ p, f p ≠ a := not_exists.mp h
      simp [h]
  simpa [sq] using by_label f (fun _ => 1) D hb

/-- At the upper scale only a subset of distances need have nonexceptional
endpoints. Count *all* usable incidences and cancel the number of distances. -/
theorem two_scale [DecidableEq A] [Nonempty H]
    (pair : I → H → A × A) (good : I → H → ℕ) (D : ℕ)
    (many : ∀ i, Fintype.card H ≤ 2 * ∑ h, good i h)
    (middle : ∀ h a, ∑ i, (if pair i h = a then good i h else 0) ≤ D) :
    Fintype.card I ≤ 2 * (Fintype.card A ^ 2 * D) := by
  have point (h : H) : ∑ i, good i h ≤ Fintype.card A ^ 2 * D := by
    simpa only [Fintype.card_prod, sq] using
      by_label (fun i => pair i h) (fun i => good i h) D (middle h)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := H))
  calc
    _ = ∑ _i : I, Fintype.card H := by simp
    _ ≤ ∑ i, 2 * ∑ h, good i h := sum_le_sum (fun i _ => many i)
    _ = 2 * ∑ h, ∑ i, good i h := by rw [← mul_sum, sum_comm]
    _ ≤ 2 * ∑ _h : H, Fintype.card A ^ 2 * D :=
      Nat.mul_le_mul_left 2 (sum_le_sum (fun h _ => point h))
    _ = _ := by simp; ring

/-- The normalized obstruction cannot persist through arbitrarily many steps.
The start and ceiling are the inputs obtained from initial separation and
the final grid bound. The recurrence is needed only before the last index. -/
theorem obstruction (y : ℕ → ℝ) (j : ℕ) (ceiling : ℝ)
    (start : 9/10 ≤ y 0) (last : y j ≤ ceiling)
    (step : ∀ i < j, y i ≤ max (y (i+1)/2) (y (i+1)-1) + 1/10) :
    9/10 + (j : ℝ)/2 ≤ ceiling := by
  have grow (i : ℕ) (hi : i ≤ j) : 9/10 + (i : ℝ)/2 ≤ y i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have h := step i hi
      have h' := ih (by omega)
      have hn : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
      rw [Nat.cast_succ]
      rcases le_total (y (i+1)/2) (y (i+1)-1) with h₁ | h₂
      · rw [max_eq_right h₁] at h
        linarith
      · rw [max_eq_left h₂] at h
        linarith
  exact (grow j le_rfl).trans last

end Extensions.Incidence
