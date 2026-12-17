import Extensions.Program

/-! Binding a finite tuple of hidden positions and comparing signed
linear combinations of visible integer readings. -/
namespace Extensions.Visible
open FixedQuery.TraceFive Extensions.Syntax Extensions.Indexed Finset

variable {X Y I : Type} {E : X → ℕ} {F : Y → ℕ} {u : Y → X}
  {f g : X → ℝ}

theorem bindMany [Finite I] {p : ℕ → X → (I → ℕ) → Prop}
    (h : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u →
      ∀ (v : Y → I → ℕ), (∀ i, Index F (fun y => v y i)) →
      Raw F (fun z y => p z (u y) (v y))) :
    Raw E (fun z x => ∃ a : I → ℕ, p z x a) := by
  classical
  have := Fintype.ofFinite I
  suffices all : ∀ (s : Finset I) ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄,
      Ext E F u → ∀ v : Y → I → ℕ, (∀ i, Index F (fun y => v y i)) →
        Raw F (fun z y => ∃ a, p z (u y) a ∧ ∀ i ∉ s, a i = v y i) by
    exact (all univ (Ext.refl E) (fun _ _ => 0) (fun _ => number E 0)).iff (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro Y F u e v hv
    apply (h e v hv).iff
    intro z y
    simp only [notMem_empty,not_false_eq_true,forall_const]
    exact ⟨fun hp => ⟨_,hp,fun _ => rfl⟩,fun ⟨a,ha,he⟩ => (funext he) ▸ ha⟩
  | insert i s hi ih =>
    intro Y F u e v hv
    let r := fun z y k => ∃ a, p z (u y) a ∧
      ∀ j ∉ s, a j = Function.update (v y) i k j
    refine (bindIndex (p:=r) ?_).iff ?_
    · intro Z G w e' k hk
      apply ih (e.comp e') (fun z => Function.update (v (w z)) i (k z))
      intro j
      by_cases hj : j=i
      · subst j
        simp only [Function.update_self]
        exact hk
      · simp only [Function.update_of_ne hj]
        exact (hv j).lift e'
    · intro z y
      constructor
      · rintro ⟨k,a,ha,he⟩
        refine ⟨a,ha,?_⟩
        intro j hj
        simp only [mem_insert,not_or] at hj
        rw [he j hj.2,Function.update_of_ne hj.1]
      · rintro ⟨a,ha,he⟩
        refine ⟨a i,a,ha,?_⟩
        intro j hj
        by_cases hji : j=i
        · subst j; rw [Function.update_self]
        · rw [Function.update_of_ne hji,he j (by simp [hji,hj])]

def Linear (E : X → ℕ) (f : X → ℝ) :=
  ∃ a b : X → ℕ, Value E a ∧ Value E b ∧ ∀ x, f x = (a x:ℝ)-b x

theorem nat {a : X → ℕ} (h : Value E a) : Linear E (fun x => a x) :=
  ⟨a,fun _ => 0,h,Value.const E 0,by simp⟩
theorem zero (E : X → ℕ) : Linear E (fun _ => 0) := by
  simpa only [Nat.cast_zero] using nat (Value.const E 0)

theorem Linear.lift (a : Linear E f) (e : Ext E F u) : Linear F (fun x => f (u x)) := by
  obtain ⟨i,j,hi,hj,h⟩ := a
  exact ⟨_,_,hi.lift e,hj.lift e,fun _ => h _⟩

theorem Linear.neg (a : Linear E f) : Linear E (fun x => - f x) := by
  obtain ⟨i,j,hi,hj,h⟩ := a
  exact ⟨j,i,hj,hi,fun x => by dsimp only; rw [h];ring⟩

theorem Linear.add (a : Linear E f) (b : Linear E g) : Linear E (fun x => f x+g x) := by
  obtain ⟨i,j,hi,hj,h⟩ := a
  obtain ⟨k,l,hk,hl,h'⟩ := b
  exact ⟨_,_,hi.add hk,hj.add hl,fun x => by dsimp only; rw [h,h'];push_cast;ring⟩

theorem Linear.sub (a : Linear E f) (b : Linear E g) : Linear E (fun x => f x-g x) :=
  a.add b.neg

theorem Linear.mul (a : Linear E f) (k : ℤ) : Linear E (fun x => (k : ℝ)*f x) := by
  obtain ⟨i,j,hi,hj,h⟩ := a
  cases k with
  | ofNat n =>
    exact ⟨_,_,hi.scale n,hj.scale n,fun x => by dsimp only; rw [h,Int.ofNat_eq_natCast];push_cast;ring⟩
  | negSucc n =>
    exact ⟨_,_,hj.scale (n+1),hi.scale (n+1),fun x => by dsimp only; rw [h];push_cast;ring⟩

theorem sum [Fintype I] (v : X → I → ℝ) (h : ∀ i, Linear E (fun x => v x i)) :
    Linear E (fun x => ∑ i, v x i) := by
  classical
  suffices ∀ s : Finset I, Linear E (fun x => ∑ i ∈ s, v x i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [sum_empty] using zero E
  | insert i s hi ih => simp only [sum_insert hi]; exact (h i).add ih

theorem Linear.lt (a : Linear E f) (b : Linear E g) : Raw E (fun _ x => f x < g x) := by
  obtain ⟨i,j,hi,hj,h⟩ := a
  obtain ⟨k,l,hk,hl,h'⟩ := b
  apply ((hi.add hl).lt (hk.add hj)).iff
  intro z x
  rw [h,h']
  rw [← Nat.cast_lt (α:=ℝ)]
  push_cast
  constructor <;> intro hx <;> linarith

theorem Linear.abs_lt (a : Linear E f) (b : Linear E g) :
    Raw E (fun _ x => |f x| < g x) :=
  ((b.neg.lt a).and (a.lt b)).iff (fun _ _ => _root_.abs_lt.symm)

end Extensions.Visible
