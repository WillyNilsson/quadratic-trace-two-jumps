import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-! Section 3 of Rigidity.md. At one fixed distance and endpoint label pair,
choose one occurrence for each occupied central cell. The half-displacements
are integral and may differ. The full displacement is common. -/
namespace Recurrence.Rigidity

theorem transported_small (a l r : ℂ) {δ F : ℝ} (hd : 0 ≤ δ)
    (h : ‖a‖ ≤ δ ∨ 1 ≤ δ * ‖a‖)
    (hl : ‖l‖ ≤ F) (hr : ‖r‖ ≤ F) (e : a * (a * l) = r) :
    ‖a * l‖ ≤ δ * F := by
  rcases h with ha|ha
  · rw [norm_mul]
    exact mul_le_mul ha hl (norm_nonneg _) hd
  · calc
      _ = 1 * ‖a * l‖ := (one_mul _).symm
      _ ≤ δ * ‖a‖ * ‖a * l‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = δ * ‖r‖ := by rw [← e, norm_mul a (a*l), mul_assoc]
      _ ≤ δ * F := mul_le_mul_of_nonneg_left hr hd

/-- If two half-displacements differ in one coordinate, the correction
has absolute value at most one. A third integer is never needed on either side. -/
theorem correction_bound {M u v : ℝ} {a b : ℤ} (hm : 1 ≤ M)
    (hu : -1 ≤ u - v) (hv : u - v ≤ 1)
    (hc : |(u + (a : ℝ)) - (v + (b : ℝ))| * M < 1) :
    -1 ≤ a - b ∧ a - b ≤ 1 := by
  have ht := lt_of_le_of_lt (le_mul_of_one_le_right (abs_nonneg _) hm) hc
  obtain ⟨hl,hr⟩ := abs_lt.mp ht
  have lo : (-2 : ℝ) < (a : ℝ) - b := by linarith
  have hi : (a : ℝ) - b < 2 := by linarith
  have l : (-2 : ℤ) < a - b := by exact_mod_cast lo
  have r : a - b < 2 := by exact_mod_cast hi
  omega

theorem same_cell_of_parity {M u v : ℝ} {i j : ℕ}
    (hu : (i : ℝ) ≤ (u+1/2)*M ∧ (u+1/2)*M < (i : ℝ)+1)
    (hv : (j : ℝ) ≤ (v+1/2)*M ∧ (v+1/2)*M < (j : ℝ)+1)
    (hc : |u-v| * M < 1) (hm : 1 ≤ M) (he : i%2 = j%2) : i=j := by
  have hs : |(u-v)*M| < 1 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ M by linarith)]
    exact hc
  obtain ⟨hl,hr⟩ := abs_lt.mp hs
  have a : (i : ℝ) < (j : ℝ)+2 := by linarith
  have b : (j : ℝ) < (i : ℝ)+2 := by linarith
  have a' : i < j+2 := by exact_mod_cast a
  have b' : j < i+2 := by exact_mod_cast b
  omega

/-- A finite family of occurrences with distinct middle cells, a common
full displacement, and the same diagonal transport over both halves.
The inverse estimate is only on the transported vector in embedding
coordinates. There is no assumption of closeness of the actual middles. -/
theorem middle_cell_bound {d : ℕ} {ι : Type} [Fintype ι]
    (M δ F : ℝ) (hm : 1 ≤ M) (hd : 0 ≤ δ)
    (a dis : Fin d → ℂ) (left right : ι → Fin d → ℂ)
    (middle : ι → Fin d → ℝ) (half : ι → Fin d → ℤ)
    (cell : ι → Fin d → ℕ) (hinj : Function.Injective cell)
    (E : (Fin d → ℝ) →+ (Fin d → ℂ))
    (inverse : ∀ w, (∀ j, ‖E w j‖ ≤ δ * F) → ∀ j, |w j| * M < 1)
    (gap : ∀ j, ‖a j‖ ≤ δ ∨ 1 ≤ δ * ‖a j‖)
    (hl : ∀ i k j, ‖left i j-left k j‖ ≤ F)
    (hr : ∀ i k j, ‖right i j-right k j‖ ≤ F)
    (full : ∀ i j, a j * (a j * left i j) = right i j + dis j)
    (move : ∀ i j, E (fun s => middle i s + (half i s : ℝ)) j = a j * left i j)
    (cube : ∀ i j, -1/2 ≤ middle i j ∧ middle i j < 1/2)
    (grid : ∀ i j, (cell i j : ℝ) ≤ (middle i j+1/2)*M ∧
                   (middle i j+1/2)*M < (cell i j : ℝ)+1) :
    Fintype.card ι ≤ 6^d := by
  classical
  have close (i k : ι) (j : Fin d) :
      |(middle i j + (half i j : ℝ)) - (middle k j + (half k j : ℝ))| * M < 1 := by
    let x := fun i s => middle i s + (half i s : ℝ)
    apply inverse (x i - x k) _ j
    intro t
    rw [map_sub,Pi.sub_apply]
    dsimp [x]
    rw [move,move,← mul_sub]
    apply transported_small _ _ _ hd (gap t) (hl i k t) (hr i k t)
    rw [mul_sub,mul_sub,full,full]
    abel
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr he =>
    let base := Classical.choice he
    have corr (i : ι) (j : Fin d) :
        -1 ≤ half i j - half base j ∧ half i j - half base j ≤ 1 := by
      have u := cube i j
      have v := cube base j
      exact correction_bound hm (by linarith) (by linarith) (close i base j)
    let tag : ι → Fin d → Fin 3 × Fin 2 := fun i j =>
      (⟨(half i j-half base j+1).toNat, by have := corr i j; omega⟩,
       ⟨cell i j%2, Nat.mod_lt _ (by decide)⟩)
    have inj : Function.Injective tag := by
      intro i k h
      apply hinj
      funext j
      have hc := congrArg (fun z : Fin 3 × Fin 2 => z.1.val) (congrFun h j)
      have hp := congrArg (fun z : Fin 3 × Fin 2 => z.2.val) (congrFun h j)
      dsimp [tag] at hc hp
      have a1 := corr i j
      have a2 := corr k j
      have eq : half i j = half k j := by omega
      have hnear := close i k j
      rw [eq, add_sub_add_right_eq_sub] at hnear
      exact same_cell_of_parity (grid i j) (grid k j) hnear hm hp
    simpa only [Fintype.card_pi_const,Fintype.card_prod,Fintype.card_fin] using
      Fintype.card_le_of_injective tag inj

end Recurrence.Rigidity
