import Extensions.Visible
import Extensions.Anchors

/-! Inspect a table and bind its relative positions using only list entries. -/
namespace Extensions.TableCode
open FixedQuery.TraceFive Extensions.Syntax Extensions.Indexed Extensions.Visible
open Extensions.Guarded Extensions.Anchors Extensions.Markers Extensions.Tables
open Extensions.Layouts Finset
noncomputable section

variable {X Y J : Type} {E : X → ℕ} {F : Y → ℕ} {u : Y → X}
  {a s : X → ℕ} {k : X → J → ℕ}

/-- Work over the subtype where an already testable guard holds. -/
theorem assuming {p : X → Prop} {r : ℕ → X → Prop} (hp : Raw E (fun _ => p))
    (h : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u →
      (∀ y, p (u y)) → Raw F (fun z y => r z (u y))) :
    Raw E (fun z x => p x ∧ r z x) := by
  have he : Ext E (fun x : Subtype p => E x.val) Subtype.val := by
    rintro f ⟨i,hi⟩
    exact ⟨i,fun x => hi _⟩
  obtain ⟨w,hw,un,eq⟩ := h he (fun y => y.property)
  have f : Raw E (fun z x => Holds (w z) (E x)) := ⟨_,hw,un,fun _ _ => Iff.rfl⟩
  exact (hp.and f).iff fun z x => and_congr_right (fun hx => eq z ⟨x,hx⟩)

structure Named (E a : X → ℕ) (k : X → J → ℕ) : Prop where
  center : Index E a
  col : ∀ j, Index E (fun x => a x + k x j)

theorem Named.lift (t : Named E a k) (e : Ext E F u) :
    Named F (fun y => a (u y)) (fun y => k (u y)) :=
  ⟨t.center.lift e,fun j => (t.col j).lift e⟩

theorem bindTable [Finite J] (ha : Index E a) {p : ℕ → X → (J → ℕ) → Prop}
    (h : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u →
      ∀ v, Named F (fun y => a (u y)) v → Raw F (fun z y => p z (u y) (v y))) :
    Raw E (fun z x => ∃ k, p z x k) := by
  let r := fun z x (v : J → ℕ) =>
    (∀ i, a x ≤ v i) ∧ p z x (fun i => v i - a x)
  suffices hh : Raw E (fun z x => ∃ v, r z x v) by
    apply hh.iff
    intro z x
    constructor
    · rintro ⟨v,_,hv⟩
      exact ⟨_,hv⟩
    · rintro ⟨v,hv⟩
      exact ⟨fun i => a x + v i,fun i => Nat.le_add_right _ _,by simpa using hv⟩
  apply bindMany
  intro Y F u e v hv
  have guard := Raw.all (r:=fun _ y i => a (u y) ≤ v y i)
    (fun i => (ha.lift e).le (hv i))
  refine assuming (r:=fun z y => p z (u y) (fun i => v y i-a (u y))) guard ?_
  intro Z G w e' he
  refine h (e.comp e') (fun z i => v (w z) i - a (u (w z))) ⟨ha.lift (e.comp e'),?_⟩
  intro i
  have eq : (fun z => a (u (w z)) + (v (w z) i - a (u (w z)))) = (fun z => v (w z) i) :=
    funext fun z => Nat.add_sub_of_le (he z i)
  rw [eq]
  exact (hv i).lift e'

theorem truth (E : X → ℕ) : Raw E (fun _ _ => True) :=
  ((Value.const E 0).eq (Value.const E 0)).iff (by simp)

variable [Fintype J] (D : Layout J)

theorem residual (h : Named E a k) : Linear E (fun x => rem D (a x) (k x)) :=
  (nat h.center.weight).sub (Visible.sum (fun x j => (D.sign j:ℝ) * tr (a x+k x j))
    (fun j => (nat (h.col j).val).mul (D.sign j)))

theorem coarse (h : Named E a k) : Raw E (fun _ x => Coarse D (a x) (k x)) := by
  have so : Raw E (fun _ x => Sorted D (k x)) := by
    unfold Sorted
    apply Raw.all
    intro i
    apply Raw.all
    intro j
    by_cases hz : D.rank i < D.rank j
    · exact (((h.col i).shift (gap J)).le (h.col j)).iff (fun _ _ => by simp [hz,Nat.add_assoc])
    · exact (truth E).iff (by simp [hz])
  refine so.and (((number E 64).le h.center).and (Raw.and ?_ ?_))
  · exact ((h.center.shift 64).le (h.col D.first)).iff (by simp)
  · have H := ((residual D h).mul 32).abs_lt (nat (h.col D.first).val)
    apply H.iff
    intro z x
    rw [abs_mul]
    norm_num

def Safe (D : Layout J) (a : ℕ) (k : J → ℕ) (s : ℕ) :=
  Guard D a k s ∧ Coarse D s k

theorem safe (h : Named E a k) (base : ∀ x, Coarse D (a x) (k x)) (hs : Index E s)
    {p : ℕ → X → Prop}
    (use : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄,
      Ext E F u → Named F (fun y => s (u y)) (fun y => k (u y)) →
      Raw F (fun z y => p z (u y))) :
    Raw E (fun z x => Safe D (a x) (k x) (s x) ∧ p z x) := by
  let r := fun z x (l : J → ℕ) => (Coarse D (s x) l ∧
      s x ≤ a x+k x D.first ∧ a x ≤ s x+l D.first) ∧ p z x
  suffices hh : Raw E (fun z x => ∃ l, r z x l) by
    refine hh.iff ?_
    intro z x
    constructor
    · rintro ⟨l,⟨hc,hu,hd⟩,hp⟩
      have e := Guarded.unique (base x) hc hu hd
      subst l
      exact ⟨⟨⟨hu,hd⟩,hc⟩,hp⟩
    · rintro ⟨⟨⟨hu,hd⟩,hc⟩,hp⟩
      exact ⟨k x,⟨hc,hu,hd⟩,hp⟩
  apply bindTable hs
  intro Y F u e l hl
  have test := (coarse D hl).and
    ((hl.center.le ((h.lift e).col D.first)).and ((h.center.lift e).le (hl.col D.first)))
  apply assuming (r:=fun z y => p z (u y)) test
  intro Z G w e' he
  apply use (e.comp e')
  have eq : (fun z => k (u (w z))) = (fun z => l (w z)) :=
    funext fun z => Guarded.unique (base _) (he z).1 (he z).2.1 (he z).2.2
  rw [eq]
  exact hl.lift e'

end
end Extensions.TableCode
