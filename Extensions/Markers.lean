import Extensions.Measure

/-! Uniform separation between two distinct finite marker tables. -/
namespace Extensions.Markers
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Finset
noncomputable section

structure Layout (J : Type) where
  rank : J → ℕ
  inj : Function.Injective rank
  first : J
  low : ∀ i, rank first ≤ rank i
  sign : J → ℤ
  unit : ∀ i, |(sign i : ℝ)| = 1

variable {J : Type} [Fintype J] (D : Layout J)

def gap (J : Type) [Fintype J] := 100 * Fintype.card J + 1
def Sorted (k : J → ℕ) := ∀ i j, D.rank i < D.rank j → k i + gap J ≤ k j
def mass (b : ℝ) (k : J → ℕ) : ℝ := ∑ i, (D.sign i:ℝ)*b^(k i)

variable {D} {k l : J → ℕ}

theorem first_le (h : Sorted D k) (i : J) : k D.first ≤ k i := by
  rcases (D.low i).eq_or_lt with he|hl
  · rw [D.inj he]
  exact (Nat.le_add_right _ _).trans (h _ _ hl)

private theorem gap_size : 100*(Fintype.card J:ℝ) ≤ beta^(gap J) := by
  have h : ((100*Fintype.card J : ℕ):ℝ) ≤ gap J := by
    exact_mod_cast (show 100*Fintype.card J ≤ gap J by unfold gap;omega)
  push_cast at h
  exact h.trans (Measure.linear _)

private theorem bound (D : Layout J) {f : J → ℝ} {M : ℕ} (a : Finset J)
    (h : ∀ i ∈ a, |f i| * beta^(gap J) ≤ beta^M) :
    100 * |∑ i ∈ a, f i| ≤ beta^M := by
  have card : 1 ≤ Fintype.card J := Fintype.card_pos_iff.mpr ⟨D.first⟩
  have h₁ : |∑ i ∈ a, f i| * beta^(gap J) ≤ (Fintype.card J:ℝ)*beta^M := by
    calc
      _ ≤ (∑ i ∈ a, |f i|) * beta^(gap J) :=
        mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (pow_pos beta0 _).le
      _ = ∑ i ∈ a, |f i| * beta^(gap J) := by rw [Finset.sum_mul]
      _ ≤ ∑ _i ∈ a, beta^M := sum_le_sum h
      _ = (a.card:ℝ)*beta^M := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ a) (pow_pos beta0 _).le
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<Fintype.card J by exact_mod_cast card)
  nlinarith only [h₁,mul_le_mul_of_nonneg_left (gap_size (J:=J)) (abs_nonneg (∑ i ∈ a, f i))]

theorem mass_ends (a : Sorted D k) (i : J) (hi : ∀ j, D.rank j ≤ D.rank i)
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ beta) :
    100 * |mass D b k - (D.sign i:ℝ)*b^(k i)| ≤ beta^(k i) := by
  classical
  rw [mass,← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left]
  apply bound (D:=D)
  intro j hj
  have hne := (mem_erase.mp hj).1
  have hlt : D.rank j < D.rank i := lt_of_le_of_ne (hi j) (fun e => hne (D.inj e))
  rw [abs_mul,D.unit,one_mul,abs_of_nonneg (pow_nonneg hb _)]
  refine le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb hu _)
    (pow_pos beta0 (gap J)).le) ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ beta1.le (a _ _ hlt)

theorem sizes (a : Sorted D k) :
    ∃ M, k D.first ≤ M ∧ (∀ i, k i ≤ M) ∧
      99 * beta^M ≤ 100 * |mass D beta k| ∧ |mass D beta k| ≤ 2*beta^M ∧
      |mass D gamma k| ≤ 2*beta^M := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image (univ : Finset J) D.rank ⟨D.first,mem_univ _⟩
  have hmax := fun j => hi j (mem_univ _)
  have he := mass_ends a i hmax beta0.le le_rfl
  have hg := mass_ends a i hmax (b:=gamma) (by linarith [minor.low]) (by linarith [split])
  have e := abs_abs_sub_abs_le_abs_sub (mass D beta k) ((D.sign i:ℝ)*beta^(k i))
  have g := abs_abs_sub_abs_le_abs_sub (mass D gamma k) ((D.sign i:ℝ)*gamma^(k i))
  rw [abs_mul,D.unit,one_mul,abs_of_pos (pow_pos beta0 _)] at e
  rw [abs_mul,D.unit,one_mul,abs_of_pos (pow_pos (show 0<gamma by linarith [minor.low]) _)] at g
  have hg' := pow_le_pow_left₀ (show 0≤gamma by linarith [minor.low])
     (show gamma≤beta by linarith [split]) (k i)
  refine ⟨k i,first_le a i,?_,?_⟩
  · intro j
    rcases (hmax j).eq_or_lt with eq|lt
    · rw [D.inj eq]
    · exact (Nat.le_add_right _ _).trans (a _ _ lt)
  · rw [abs_le] at e g
    refine ⟨?_,?_,?_⟩ <;> linarith [pow_pos beta0 (k i)]

omit [Fintype J] in
private theorem leading {i : J} (hl : l i < k i) :
    beta^(k i) ≤ 2 * |(D.sign i:ℝ)*beta^(k i) - (D.sign i:ℝ)*beta^(l i)| := by
  have p := pow_le_pow_right₀ beta1.le (show l i+1 ≤ k i from hl)
  rw [pow_succ] at p
  rw [← mul_sub,abs_mul,D.unit,one_mul]
  nlinarith [le_abs_self (beta^(k i)-beta^(l i)),beta3,pow_pos beta0 (l i)]

private theorem separation_aux (a : Sorted D k) (b : Sorted D l) (i : J)
    (hl : l i < k i) (agree : ∀ j, D.rank i < D.rank j → k j=l j) :
    beta^(k i) ≤ 3 * |mass D beta k - mass D beta l| := by
  classical
  let A := univ.filter (fun j => D.rank j < D.rank i)
  let f (z : J → ℕ) (j : J) := (D.sign j:ℝ)*beta^(z j)
  have small (z : J → ℕ) (hz : Sorted D z) (hu : z i ≤ k i) :
      100*|∑ j ∈ A, f z j| ≤ beta^(k i) := by
    apply bound (D:=D)
    intro j hj
    unfold f
    rw [abs_mul,D.unit,one_mul,abs_of_pos (pow_pos beta0 _),← pow_add]
    exact pow_le_pow_right₀ beta1.le ((hz _ _ (mem_filter.mp hj).2).trans hu)
  have identity : mass D beta k - mass D beta l =
      f k i - f l i + ((∑ j ∈ A, f k j) - ∑ j ∈ A, f l j) := by
    change (∑ j, f k j) - (∑ j, f l j) = _
    rw [← sum_sub_distrib,← sum_sub_distrib]
    have hn : i ∉ A := by simp [A]
    rw [← sum_insert hn (f:=fun j => f k j - f l j)]
    symm
    apply sum_subset (subset_univ _)
    intro j _ hj
    have hu : D.rank i < D.rank j := lt_of_le_of_ne
      (le_of_not_gt (fun h => hj (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))))
      (fun h => hj (by rw [D.inj h];simp))
    rw [show f k j=f l j by unfold f;rw [agree _ hu],sub_self]
  have low : beta^(k i) ≤ 2 * |f k i - f l i| := leading (D:=D) hl
  have hi := abs_sub (mass D beta k - mass D beta l) ((∑ j ∈ A, f k j) - ∑ j ∈ A, f l j)
  rw [show mass D beta k - mass D beta l - _ = f k i - f l i from
    sub_eq_of_eq_add identity] at hi
  linarith [small k a le_rfl,small l b hl.le,abs_sub (∑ j ∈ A, f k j) (∑ j ∈ A, f l j),
    pow_pos beta0 (k i)]

theorem separation (a : Sorted D k) (b : Sorted D l) (hne : k ≠ l) :
    beta^(max (k D.first) (l D.first)) ≤ 3 * |mass D beta k - mass D beta l| := by
  classical
  let A := univ.filter (fun j => k j ≠ l j)
  have ha : A.Nonempty := by
    by_contra h
    exact hne (funext fun j => by
      by_contra h'
      exact h ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩)
  obtain ⟨i,hi,hm⟩ := exists_max_image A D.rank ha
  have hh (j : J) (gt : D.rank i < D.rank j) : k j=l j := by
    by_contra h
    exact (not_le_of_gt gt) (hm j (mem_filter.mpr ⟨mem_univ _,h⟩))
  rcases lt_or_gt_of_ne (mem_filter.mp hi).2 with hl|hl
  · rw [abs_sub_comm]
    exact le_trans (pow_le_pow_right₀ beta1.le
      (max_le ((first_le a i).trans hl.le) (first_le b i)))
      (separation_aux b a i hl (fun j h => (hh j h).symm))
  · exact le_trans (pow_le_pow_right₀ beta1.le
      (max_le (first_le a i) ((first_le b i).trans hl.le))) (separation_aux a b i hl hh)

end
end Extensions.Markers
