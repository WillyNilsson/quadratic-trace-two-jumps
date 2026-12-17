import Extensions.TraceUpper
import Extensions.Rows

/-! A uniform compiler into the actual de Bruijn codes of TraceCode.
No atom beyond addition, weak order and the given list is
available. The first parameter of a family is its program number. -/
namespace Extensions.Syntax
open FixedQuery FixedQuery.Tarski FixedQuery.TraceFive
open Primrec

abbrev Holds := TraceCode.sat sequence

def both (i j : ℕ) := Nat.pair 5 (Nat.pair i j) + 1
def neg (i : ℕ) := Nat.pair 4 i + 1
def bindOne (i : ℕ) := Nat.pair 6 i + 1

@[simp] theorem eval_both (i j x : ℕ) :
    Holds (both i j) x ↔ Holds i x ∧ Holds j x := by
  simp [both,Holds,TraceCode.sat_succ]
@[simp] theorem eval_neg (i x : ℕ) : Holds (neg i) x ↔ ¬ Holds i x := by
  simp [neg,Holds,TraceCode.sat_succ]
@[simp] theorem eval_bind (i x : ℕ) : Holds (bindOne i) x ↔ ∃ y, Holds i (Nat.pair y x) := by
  simp [bindOne,Holds,TraceCode.sat_succ]

theorem both_pr : Primrec₂ both :=
  succ.comp (Primrec₂.natPair.comp (const 5) (Primrec₂.natPair.comp fst snd))
theorem neg_pr : Primrec neg := succ.comp (Primrec₂.natPair.comp (const 4) Primrec.id)
theorem bind_pr : Primrec bindOne := succ.comp (Primrec₂.natPair.comp (const 6) Primrec.id)

/-- A syntax certificate. At depth d an atom must refer to an actual binder.
The width w also bounds the slot numbers and the number of negations along
a branch. There is deliberately no constructor for literal constants. -/
inductive Form : ℕ → ℕ → ℕ → Prop
  | plus {w d i j k} (a : i < min w d) (b : j < min w d) (c : k < min w d) :
      Form w d (Nat.pair 0 (Nat.pair i (Nat.pair j k))+1)
  | le {w d i j} (a : i < min w d) (b : j < min w d) :
      Form w d (Nat.pair 1 (Nat.pair i (Nat.pair j 0))+1)
  | mem {w d i} (a : i < min w d) : Form w d (Nat.pair 3 (Nat.pair i 0)+1)
  | conj {w d k l} : Form w d k → Form w d l → Form w d (both k l)
  | flip {w d v k} : v < w → Form v d k → Form w d (neg k)
  | bind {w d k} : Form w (d+1) k → Form w d (bindOne k)

theorem Form.widen {w d k W D : ℕ} (a : Form w d k) (h : w ≤ W) (l : d ≤ D) :
    Form W D k := by
  induction a generalizing W D with
  | plus => exact .plus (by omega) (by omega) (by omega)
  | le => exact .le (by omega) (by omega)
  | mem => exact .mem (by omega)
  | conj _ _ i j => exact .conj (i h l) (j h l)
  | flip le _ i => exact .flip (le.trans_le h) (i le_rfl l)
  | bind _ i => exact .bind (i h (by omega))

def Uniform (k : ℕ → ℕ) := ∃ w, ∀ z, Form w w (k z)

private def wrapCode (k : ℕ) : ℕ → ℕ
  | 0 => k
  | n+1 => bindOne (wrapCode k n)

theorem close {k : ℕ → ℕ} {P : ℕ → Prop} (hk : Primrec k) (hw : Uniform k)
    (h : ∀ z x, Holds (k z) x ↔ P z) :
    ∃ w, ∃ f : ℕ → ℕ, Primrec f ∧ (∀ z, Form w 0 (f z)) ∧ ∀ z x, Holds (f z) x ↔ P z := by
  obtain ⟨w,ok⟩ := hw
  have aux (n d : ℕ) (e : d+n=w) :
      Primrec (fun z => wrapCode (k z) n) ∧ (∀ z, Form w d (wrapCode (k z) n)) ∧
        ∀ z x, Holds (wrapCode (k z) n) x ↔ P z := by
    induction n generalizing d with
    | zero =>
      rw [Nat.add_zero] at e
      subst d
      exact ⟨hk,ok,h⟩
    | succ n ih =>
      obtain ⟨p,q,r⟩ := ih (d+1) (by omega)
      refine ⟨bind_pr.comp p,fun z => .bind (q z),?_⟩
      intro z x
      simp only [wrapCode,eval_bind,r,exists_const]
  exact ⟨w,_,aux w 0 (zero_add w)⟩

variable {X Y Z : Type}
def Raw (E : X → ℕ) (p : ℕ → X → Prop) :=
  ∃ k : ℕ → ℕ, Primrec k ∧ Uniform k ∧ ∀ z x, Holds (k z) (E x) ↔ p z x

def Slot (E f : X → ℕ) := ∃ i, ∀ x, lookup (E x) i = f x

def Ext (E : X → ℕ) (F : Y → ℕ) (u : Y → X) :=
  ∀ f, Slot E f → Slot F (fun y => f (u y))

def push (E : X → ℕ) (x : X × ℕ) := Nat.pair x.2 (E x.1)

variable {E : X → ℕ} {F : Y → ℕ} {G : Z → ℕ} {p q : ℕ → X → Prop}
    {f g h : X → ℕ} {u : Y → X} {v : Z → Y}

theorem top (E : X → ℕ) : Slot (push E) Prod.snd := ⟨0,fun _ => lookup_pair_zero _ _⟩
theorem grow (E : X → ℕ) : Ext E (push E) Prod.fst := by
  rintro f ⟨i,hi⟩
  exact ⟨i+1,fun x => (lookup_pair_succ _ _ _).trans (hi _)⟩

theorem Ext.refl (E : X → ℕ) : Ext E E (fun x => x) := fun _ h => h
theorem Ext.comp (a : Ext E F u) (b : Ext F G v) :
    Ext E G (fun x => u (v x)) := fun f h => b _ (a f h)

theorem Raw.iff (a : Raw E p) (e : ∀ z x, p z x ↔ q z x) : Raw E q := by
  obtain ⟨k,hk,⟨d,t⟩,h⟩ := a
  exact ⟨k,hk,⟨d,t⟩,fun z x => (h z x).trans (e z x)⟩
theorem Raw.and (a : Raw E p) (b : Raw E q) :
    Raw E (fun z x => p z x ∧ q z x) := by
  obtain ⟨k,hk,⟨d,t⟩,h⟩ := a
  obtain ⟨l,hl,⟨d₁,t₁⟩,e⟩ := b
  exact ⟨_,both_pr.comp hk hl,⟨d+d₁,fun z => .conj ((t z).widen (by omega) (by omega))
    ((t₁ z).widen (by omega) (by omega))⟩,fun z x => (eval_both _ _ _).trans (and_congr (h z x) (e z x))⟩
theorem Raw.not (a : Raw E p) : Raw E (fun z x => ¬ p z x) := by
  obtain ⟨k,hk,⟨d,t⟩,h⟩ := a
  exact ⟨_,neg_pr.comp hk,⟨d+1,fun z => .flip (Nat.lt_succ_self d) ((t z).widen le_rfl (by omega))⟩,
    fun z x => (eval_neg _ _).trans (not_congr (h z x))⟩
theorem Raw.or (a : Raw E p) (b : Raw E q) : Raw E (fun z x => p z x ∨ q z x) :=
  (a.not.and b.not).not.iff fun _ _ => by tauto
theorem Raw.all {I : Type} [Finite I] {r : ℕ → X → I → Prop}
    (a : ∀ i, Raw E (fun z x => r z x i)) : Raw E (fun z x => ∀ i, r z x i) := by
  classical
  have b (s : Finset I) : Raw E (fun z x => ∀ i ∈ s, r z x i) := by
    induction s using Finset.induction_on with
    | empty =>
      let k := Nat.pair 1 (Nat.pair 0 (Nat.pair 0 0))+1
      exact ⟨fun _ => bindOne k,const _,⟨1,fun _ => .bind (.le (by decide) (by decide))⟩,
        by simp [k,bindOne,Holds,TraceCode.sat_succ,TraceCode.atom]⟩
    | insert i s _ ih => exact ((a i).and ih).iff (by simp)
  have := Fintype.ofFinite I
  exact (b Finset.univ).iff (by simp)
theorem ex {r : ℕ → X → ℕ → Prop}
    (a : Raw (push E) (fun z x => r z x.1 x.2)) : Raw E (fun z x => ∃ y, r z x y) := by
  obtain ⟨k,hk,⟨d,t⟩,h⟩ := a
  exact ⟨_,bind_pr.comp hk,⟨d,fun z => .bind ((t z).widen le_rfl (by omega))⟩,
    fun z x => (eval_bind _ _).trans (exists_congr (fun y => h z (x,y)))⟩

theorem Slot.add (a : Slot E f) (b : Slot E g) (c : Slot E h) :
    Raw E (fun _ x => f x + g x = h x) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  obtain ⟨k,hk⟩ := c
  exact ⟨fun _ => Nat.pair 0 (Nat.pair i (Nat.pair j k))+1,const _,⟨i+j+k+1,fun _ => .plus (by omega) (by omega) (by omega)⟩,
    by simp [Holds,TraceCode.sat_succ,TraceCode.atom,hi,hj,hk]⟩

theorem Slot.le (a : Slot E f) (b : Slot E g) :
    Raw E (fun _ x => f x ≤ g x) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  exact ⟨fun _ => Nat.pair 1 (Nat.pair i (Nat.pair j 0))+1,const _,⟨i+j+1,fun _ => .le (by omega) (by omega)⟩,
    by simp [Holds,TraceCode.sat_succ,TraceCode.atom,hi,hj]⟩

theorem Slot.eq (a : Slot E f) (b : Slot E g) :
    Raw E (fun _ x => f x = g x) :=
  ((a.le b).and (b.le a)).iff (fun _ _ => le_antisymm_iff.symm)

theorem Slot.below (a : Slot E f) (b : Slot E g) : Raw E (fun _ x => f x < g x) :=
  (b.le a).not.iff fun _ _ => not_le

theorem Slot.step (a : Slot E f) (b : Slot E g) : Raw E (fun _ x => g x=f x+1) := by
  have mid : Raw E (fun _ x => ∃ j, f x < j ∧ j < g x) := by
    apply Syntax.ex
    exact (((grow E) _ a).below (top E)).and ((top E).below ((grow E) _ b))
  apply ((a.below b).and mid.not).iff
  intro z x
  constructor
  · rintro ⟨he,h⟩
    by_contra hn
    exact h ⟨f x+1,by omega,by omega⟩
  · intro h
    exact ⟨by omega,fun ⟨_,_,_⟩ => by omega⟩

theorem Slot.num (a : Slot E f) (n : ℕ) : Raw E (fun _ x => f x = n) := by
  induction n generalizing X with
  | zero => exact (a.add a a).iff fun _ _ => by omega
  | succ n ih =>
    have h : Raw E (fun _ x => ∃ j, j=n ∧ f x=j+1) := by
      apply Syntax.ex
      exact (ih (top E)).and ((top E).step ((grow E) _ a))
    exact h.iff fun _ _ => by simp

theorem Slot.mem (a : Slot E f) :
    Raw E (fun _ x => TraceCode.member sequence (f x)) := by
  obtain ⟨i,hi⟩ := a
  exact ⟨fun _ => Nat.pair 3 (Nat.pair i 0)+1,const _,⟨i+1,fun _ => .mem (by omega)⟩,
    by simp [Holds,TraceCode.sat_succ,TraceCode.atom,hi]⟩

/-- A natural-valued expression available in any extension of the stack. -/
def Value (E f : X → ℕ) : Prop := ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄,
    Ext E F u → ∀ {k}, Slot F k → Raw F (fun _ y => f (u y) = k y)

theorem Slot.val (a : Slot E f) : Value E f := fun _ _ _ ext _ b => (ext _ a).eq b
theorem Value.lift (a : Value E f) (e : Ext E F u) :
    Value F (fun y => f (u y)) := fun _ _ _ ext _ b => a (e.comp ext) b
theorem Value.const (E : X → ℕ) (n : ℕ) : Value E (fun _ => n) :=
  fun _ _ _ _ _ a => (a.num n).iff (fun _ _ => eq_comm)

theorem Value.use {r : ℕ → X → ℕ → Prop} (a : Value E f)
    (b : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u → ∀ {k}, Slot F k →
      Raw F (fun z y => r z (u y) (k y))) :
    Raw E (fun z x => r z x (f x)) := by
  have h := (a (grow E) (top E)).and (b (grow E) (top E))
  apply (ex (r:=fun z x k => f x = k ∧ r z x k) h).iff
  intro z x
  simp

theorem Value.add (a : Value E f) (b : Value E g) : Value E (fun x => f x + g x) := by
  intro Y F u e k hk
  apply (a.lift e).use (r:=fun _ y i => i + g (u y) = k y)
  intro Z G v e' j hj
  apply (b.lift (e.comp e')).use (r:=fun _ z i => j z + i = k (v z))
  intro W H w e'' l hl
  exact (e'' _ hj).add hl (e'' _ (e' _ hk))

theorem Value.scale (a : Value E f) (n : ℕ) : Value E (fun x => n * f x) := by
  induction n with
  | zero => simpa only [zero_mul] using Value.const E 0
  | succ n ih => simpa only [Nat.succ_mul] using ih.add a

theorem Value.le (a : Value E f) (b : Value E g) :
    Raw E (fun _ x => f x ≤ g x) := by
  apply a.use (r:=fun _ x i => i ≤ g x)
  intro Y F u e k hk
  apply (b.lift e).use (r:=fun _ y i => k y ≤ i)
  intro Z G v e' j hj
  exact (e' _ hk).le hj

theorem Value.eq (a : Value E f) (b : Value E g) :
    Raw E (fun _ x => f x = g x) :=
  ((a.le b).and (b.le a)).iff (fun _ _ => le_antisymm_iff.symm)

theorem Value.lt (a : Value E f) (b : Value E g) :
    Raw E (fun _ x => f x < g x) :=
  (b.le a).not.iff (fun _ _ => not_le)

theorem Value.mem (a : Value E f) :
    Raw E (fun _ x => TraceCode.member sequence (f x)) := by
  apply a.use (r:=fun _ _ i => TraceCode.member sequence i)
  intro Y F u e k hk
  exact hk.mem

end Extensions.Syntax
