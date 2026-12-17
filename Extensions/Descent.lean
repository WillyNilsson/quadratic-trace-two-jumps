import Extensions.Unbounded

/-! No change in infinitude under either reindexing or finite-witness projection. -/
namespace Extensions.Descent
open Extensions.Forms Extensions.Encoding Extensions.Presentation
open Extensions.Syntax Extensions.Unbounded Extensions.Networks
open FixedQuery FixedQuery.TraceFive

variable {I : Type} [Finite I]
def Slice (P : Vec I → Prop) (i : I) (z : ℕ) : Set (Vec I) := {v | v i=z ∧ P v}

theorem reindex (P : Vec I → Prop) (i : I) (h : Test P) :
    Raw (fun x : ℕ => x) (fun z _ => (Slice P i z).Infinite) := by
  let _ := Fintype.ofFinite I
  let n := Fintype.card I
  let e : I ≃ Fin n := Fintype.equivFin I
  let f := fun v : V n => fun j => v (e j)
  let g := fun w : Vec I => fun j => w (e.symm j)
  have he (v) : f (g v)=v := by funext j;simp [f,g]
  have hg (v) : g (f v)=v := by funext j;simp [f,g]
  have m : Maps f := by
    intro j
    exact ⟨[some (e j)],fun v => by simp [Paths.len,Paths.cost,f]⟩
  apply (Unbounded.compile _ (e i) (h m)).iff
  intro z x
  constructor
  · intro hi hf
    apply hi
    apply (hf.image g).subset
    exact fun v hv => ⟨f v,hv,hg v⟩
  · intro hi hf
    apply hi
    apply (hf.image f).subset
    intro v hv
    refine ⟨g v,?_,he v⟩
    change f (g v) i = z ∧ P (f (g v))
    rwa [he]

theorem translate (P : Vec I → Prop) (i : I) (h : Pres P) :
    Raw (fun x : ℕ => x) (fun z _ => (Slice P i z).Infinite) := by
  obtain ⟨J,_,R,hr,e⟩ := h
  apply (reindex R (.inl i) hr).iff
  intro z x
  constructor
  · intro hi hf
    apply hi
    apply (hf.biUnion (fun v _ => (e v).2.image (join v))).subset
    intro w hw
    have hh : R (join (left w) (right w)) := by rw [eta];exact hw.2
    exact Set.mem_iUnion₂.mpr ⟨left w,⟨hw.1,(e _).1.mpr ⟨right w,hh⟩⟩,right w,hh,eta w⟩
  · intro hi hf
    apply hi
    apply (hf.image left).subset
    intro v hv
    obtain ⟨w,hw⟩ := (e v).1.mp hv.2
    exact ⟨join v w,⟨hv.1,hw⟩,rfl⟩

/-- All reduction outputs agree in every environment. The only parameter
that varies in the code generator is the program number. -/
theorem inf_reduces :
    ∃ w, ∃ k : ℕ → ℕ, Primrec k ∧ (∀ z, Form w 0 (k z)) ∧ ∀ z x,
      TraceCode.sat sequence (k z) x ↔ Runs.InfDomain (Jump.decodeCode z) := by
  obtain ⟨B,d,c,h,l,e,t,g,ref⟩ := infinitude
  obtain ⟨k,hk,hw,hg⟩ := translate _ e (Gates.network B d c g)
  apply Syntax.close hk hw
  intro z x
  apply (hg z x).trans
  rw [← Jump.infOracle_iff,(ref z).2.2,finite_iff]
  rfl

end Extensions.Descent
