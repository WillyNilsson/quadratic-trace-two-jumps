import Extensions.Syntax

/-! Binding the hidden index by binding an actual element of the list.
The lifted variable is the observed value, never the numerical index. -/
namespace Extensions.Indexed
open FixedQuery FixedQuery.Tarski FixedQuery.TraceFive Extensions.Syntax
variable {X Y : Type} {E : X → ℕ} {F : Y → ℕ} {u : Y → X}
  {f g : X → ℕ}

theorem next (a : Value E f) (b : Value E g) : Raw E (fun _ x => Rows.Next (f x) (g x)) :=
  a.mem.and (b.mem.and (((Value.const E 0).lt a).and ((a.lt b).and (b.lt (a.scale 8)))))

theorem row (a : Value E f) (b : Value E g) : Raw E (fun _ x => Rows.Row (f x) (g x)) := by
  unfold Rows.Row
  apply Syntax.ex
  apply Syntax.ex
  apply Syntax.ex
  have e₁ := grow E
  have e₂ := grow (push E)
  have e₃ := grow (push (push E))
  have x := a.lift ((e₁.comp e₂).comp e₃)
  have t := b.lift ((e₁.comp e₂).comp e₃)
  have y := (top E).val.lift (e₂.comp e₃)
  have z := (top (push E)).val.lift e₃
  have w := (top (push (push E))).val
  exact (next x y).and ((next y z).and ((next z w).and
    ((((t.scale 5).add (z.scale 8)).add (x.scale 15)).eq (w.add (y.scale 20)))))

def Index (E f : X → ℕ) := Value E (fun x => term (f x))

theorem Index.lift (a : Index E f) (e : Ext E F u) : Index F (fun y => f (u y)) :=
  Value.lift (f:=fun x => term (f x)) a e

theorem Index.weight (a : Index E f) : Value E (fun x => term (f x)) := a

theorem Index.val (a : Index E f) : Value E (fun x => tr (f x)) := by
  intro Y F u e k hk
  have x := (a.lift e).weight
  have h := (x.eq (Value.const F 0)).and ((Value.const F 2).eq hk.val)
  apply (h.or (row x hk.val)).iff
  intro z y
  dsimp only
  rw [Rows.rows_iff]
  have h0 : term (f (u y)) = 0 ↔ f (u y) = 0 :=
    (Rows.increasing.injective.eq_iff (a := f (u y)) (b := 0))
  rw [h0]
  constructor
  · rintro (⟨he,hk'⟩|⟨n,_,he,hk'⟩)
    · rw [he,trace_initial.1,hk']
    · rw [Rows.increasing.injective he,hk']
  · intro he
    by_cases h : f (u y)=0
    · exact Or.inl ⟨h,by rw [← he,h,trace_initial.1]⟩
    · exact Or.inr ⟨_,Nat.pos_of_ne_zero h,rfl,he.symm⟩

theorem Index.eq (a : Index E f) (b : Index E g) : Raw E (fun _ x => f x=g x) :=
  (a.weight.eq b.weight).iff fun _ _ => Rows.increasing.injective.eq_iff
theorem Index.le (a : Index E f) (b : Index E g) : Raw E (fun _ x => f x≤g x) :=
  (a.weight.le b.weight).iff fun _ _ => Rows.increasing.le_iff_le
theorem Index.lt (a : Index E f) (b : Index E g) : Raw E (fun _ x => f x<g x) :=
  (a.weight.lt b.weight).iff fun _ _ => Rows.increasing.lt_iff_lt

theorem number (E : X → ℕ) (n : ℕ) : Index E (fun _ => n) := Value.const E (term n)

theorem bindIndex {p : ℕ → X → ℕ → Prop}
    (h : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u → ∀ {i}, Index F i →
      Raw F (fun z y => p z (u y) (i y))) : Raw E (fun z x => ∃ i, p z x i) := by
  let R (x : X × ℕ) := TraceCode.member sequence x.2
  let Y := {x // R x}
  let F : Y → ℕ := fun y => push E y.val
  let u : Y → X := fun y => y.val.1
  have e : Ext E F u := by
    rintro a ⟨k,hk⟩
    exact ⟨k+1,fun y => (lookup_pair_succ _ _ _).trans (hk _)⟩
  have exi (y : Y) : ∃ n, y.val.2=term n := y.property
  choose i hi using exi
  have hs : Slot F (fun y => term (i y)) :=
    ⟨0,fun y => (lookup_pair_zero _ _).trans (hi y)⟩
  have ha : Index F i := hs.val
  obtain ⟨k,hk,un,eq⟩ := h e ha
  have raw : Raw (push E) (fun z x => Holds (k z) (push E x)) :=
    ⟨k,hk,un,fun _ _ => Iff.rfl⟩
  have hr : Raw (push E) (fun _ x => R x) := (top E).mem
  apply (Syntax.ex (r:=fun z x w => R (x,w) ∧ Holds (k z) (push E (x,w))) (hr.and raw)).iff
  intro z x
  constructor
  · rintro ⟨w,hw,ht⟩
    exact ⟨i ⟨(x,w),hw⟩,(eq z ⟨(x,w),hw⟩).mp ht⟩
  · rintro ⟨n,hn⟩
    let y : Y := ⟨(x,term n),⟨n,rfl⟩⟩
    have he : n=i y := Rows.increasing.injective (hi y)
    exact ⟨term n,y.property,(eq z y).mpr (show p z x (i y) from (he ▸ hn))⟩

theorem Index.succ (a : Index E f) : Index E (fun x => f x+1) := by
  intro Y F u e k hk
  have x := (a.lift e).weight
  have h := (x.eq (Value.const F 0)).and ((Value.const F (term 1)).eq hk.val)
  apply (h.or (next x hk.val)).iff
  intro z y
  dsimp only
  rw [Rows.next_iff]
  constructor
  · rintro (⟨he,hk'⟩|⟨n,_,he,hk'⟩)
    · have h0 : f (u y) = 0 := Rows.increasing.injective (show term _ = term 0 from he)
      rw [h0,hk']
    · rw [Rows.increasing.injective he,hk']
  · intro he
    by_cases h : f (u y)=0
    · exact Or.inl ⟨by rw [h];rfl,by rw [← he,h]⟩
    · exact Or.inr ⟨_,Nat.pos_of_ne_zero h,rfl,he.symm⟩

theorem Index.shift (a : Index E f) (n : ℕ) : Index E (fun x => f x+n) := by
  induction n with
  | zero => exact a
  | succ n ih => exact ih.succ

end Extensions.Indexed
