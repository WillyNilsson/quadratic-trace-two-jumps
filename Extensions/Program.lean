import Extensions.Indexed

/-! A computable code for an arbitrary number of hidden-row successor
steps. Reuse two stack slots at every stage, regardless of the numeral. -/
namespace Extensions.Program
open FixedQuery FixedQuery.Tarski FixedQuery.TraceFive Extensions.Syntax Extensions.Indexed

def Step (x y : ℕ) := (x=0 ∧ y=term 1) ∨ Rows.Next x y

theorem step_iff (i y : ℕ) : Step (term i) y ↔ y=term (i+1) := by
  rw [Step,Rows.next_iff]
  have hz : term i=0 ↔ i=0 := Rows.increasing.injective.eq_iff (b:=0)
  rw [hz]
  constructor
  · rintro (⟨he,h⟩|⟨n,_,he,h⟩)
    · rw [he];exact h
    · rw [Rows.increasing.injective he];exact h
  · intro he
    by_cases h : i=0
    · exact Or.inl ⟨h,by rw [h] at he;exact he⟩
    · exact Or.inr ⟨_,Nat.pos_of_ne_zero h,rfl,he⟩

private theorem fixed {p : ℕ → Prop} (d : Raw (fun x : ℕ => x) (fun _ x => p x)) :
    ∃ k w, Form w w k ∧ ∀ e, Holds k e ↔ p e := by
  obtain ⟨k,_,⟨w,ok⟩,h⟩ := d
  exact ⟨_,w,ok 0,h 0⟩
private theorem look (i : ℕ) : Slot (fun x : ℕ => x) (fun e => lookup e i) :=
  ⟨i,fun _ => rfl⟩

private def codes (start step copy : ℕ) : ℕ → ℕ
  | 0 => start
  | n+1 => bindOne (both step (bindOne (both copy (codes start step copy n))))

private theorem codes_pr (start step copy : ℕ) : Primrec (codes start step copy) := by
  have loop := Primrec.nat_rec (g:=fun (_ : ℕ) (p : ℕ × ℕ) =>
      bindOne (both step (bindOne (both copy p.2))))
      (Primrec.const start) (bind_pr.comp (both_pr.comp (Primrec.const step)
        (bind_pr.comp (both_pr.comp (Primrec.const copy) (Primrec.snd.comp Primrec.snd)))))
  apply (loop.comp Primrec.id Primrec.id).of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [codes]
    exact congrArg (fun k => bindOne (both step (bindOne (both copy k)))) ih

/-- Uniform program port. Slot zero is the starting entry. Slot one
is the proposed endpoint. Correctness is independent of the stack tail. -/
theorem variable_path :
    ∃ k, Primrec k ∧ Uniform k ∧ ∀ z e i, lookup e 0 = term i →
      (Holds (k z) e ↔ lookup e 1 = term (i+z)) := by
  obtain ⟨start,a,sa,hs⟩ := fixed ((look 1).eq (look 0))
  obtain ⟨step,b,sb,ht⟩ := fixed (p:=fun e => Step (lookup e 0) (lookup e 2))
    ((((look 0).num 0).and ((look 2).num (term 1))).or
      (Indexed.next (look 0).val (look 2).val))
  obtain ⟨copy,c,sc,hc⟩ := fixed ((look 0).eq (look 2))
  refine ⟨codes start step copy,codes_pr _ _ _,⟨a+b+c,?_⟩,?_⟩
  · intro z
    induction z with
    | zero => exact sa.widen (by omega) (by omega)
    | succ z ih =>
      exact .bind (.conj (sb.widen (by omega) (by omega)) (.bind (.conj
        (sc.widen (by omega) (by omega)) (ih.widen le_rfl (by omega)))))
  intro z
  induction z with
  | zero =>
    intro e i he
    rw [codes, hs,he,Nat.add_zero]
  | succ z ih =>
    intro e i he
    simp only [codes,eval_bind,eval_both,ht,hc,lookup_pair_zero,
      lookup_pair_succ,he]
    constructor
    · rintro ⟨a,ha,b,hb,h⟩
      subst b
      have hw := (ih (Nat.pair (term i) (Nat.pair a e)) i (lookup_pair_zero _ _)).mp h
      simp only [lookup_pair_succ,lookup_pair_zero] at hw
      rw [hw,step_iff] at ha
      exact ha
    · intro h
      refine ⟨term (i+z),(step_iff _ _).mpr h,term i,rfl,?_⟩
      exact (ih _ i (by simp)).mpr (by simp)

variable {X : Type} {E : X → ℕ} {a b : X → ℕ}

theorem port (ha : Index E a) (hb : Index E b) :
    Raw E (fun z x => b x = a x + z) := by
  obtain ⟨k,hk,w,h⟩ := variable_path
  let e := push (push E)
  have read : Raw e (fun z x => Holds (k z) (e x)) := ⟨k,hk,w,fun _ _ => Iff.rfl⟩
  have left := ha.weight.lift ((grow E).comp (grow (push E)))
  have right := hb.weight.lift (grow E)
  have test := (left.eq (top (push E)).val).and read
  have inner := Syntax.ex (r:=fun z (x : X × ℕ) m =>
    term (a x.1) = m ∧ Holds (k z) (Nat.pair m (Nat.pair x.2 (E x.1)))) test
  have outer := (right.eq (top E).val).and inner
  refine (Syntax.ex (r:=fun z x n => term (b x) = n ∧ ∃ m,
     term (a x)=m ∧ Holds (k z) (Nat.pair m (Nat.pair n (E x)))) outer).iff ?_
  intro z x
  simp only [exists_eq_left']
  rw [h _ _ (a x) (lookup_pair_zero _ _)]
  simp [Rows.increasing.injective.eq_iff]

end Extensions.Program
