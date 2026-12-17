import Extensions.Fibres
import FixedQuery.Single

/-! Composition with the pinned single-fold result. This theorem concerns
offset assignments and all their witnesses, not the original unary syntax. -/
namespace Extensions.Networks
open FixedQuery FixedQuery.Wiring Fibres
open Nat.Partrec (Code)
open Computable
noncomputable section

/-- A square wire stores a doubled square in the old network format.
Include its half as an explicit bounded variable, with an additive equality. -/
def Evidence {I : Type} (B d c : ℕ) (v : I → ℕ) : Atom I → Type
  | .const x k => PLift (v x = k)
  | .add x y z => PLift (v x+v y=v z)
  | .eq x y => PLift (v x=v y)
  | .sq x y =>
    Σ b : Fin (v y+1), { _w : Witness B (Cap.tower (v x+c) d) (v x) b.val //
      3 ≤ v x ∧ v y = b.val+b.val }

def Correct (B d c : ℕ) := ∀ x b, Nonempty (Witness B (Cap.tower (x+c) d) x b) ↔ x^2=b

theorem finite_evidence {I : Type} (B d c : ℕ) (v : I → ℕ) (g : Atom I) :
    Finite (Evidence B d c v g) := by
  cases g with
  | const | add | eq => unfold Evidence; infer_instance
  | sq x y =>
    have f (i : Fin (v y+1)) :
        Finite (Witness B (Cap.tower (v x+c) d) (v x) i.val) := finite_witness _ _ _ _
    unfold Evidence
    infer_instance

variable {B d c h l : ℕ}

theorem atom_iff (ok : Correct B d c) (v : Fin h → ℕ) (g : Atom (Fin h)) :
    Nonempty (Evidence B d c v g) ↔ g.Holds v := by
  cases g with
  | const | add | eq => exact ⟨fun ⟨a⟩ => a.down,fun a => ⟨⟨a⟩⟩⟩
  | sq x y =>
    constructor
    · rintro ⟨⟨b,⟨w,hx,hy⟩⟩⟩
      have hh := (ok _ _).mp ⟨w⟩
      exact ⟨hx,by rw [hh];omega⟩
    · rintro ⟨hx,hy⟩
      obtain ⟨w⟩ := (ok (v x) ((v x)^2)).mpr rfl
      exact ⟨⟨⟨(v x)^2,by omega⟩,⟨w,hx,by dsimp;omega⟩⟩⟩

abbrev Payload (B d c : ℕ) (g : Fin l → Atom (Fin h)) (v : Fin h → ℕ) :=
  ∀ i, Evidence B d c v (g i)

def inputs (B d c : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (z : ℕ) :
    Set (Fin h → ℕ) := {v | v e = z ∧ Nonempty (Payload B d c g v)}

abbrev Solutions (B d c : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (z : ℕ) :=
  Σ v : inputs B d c e g z, Payload B d c g v.val

theorem input_iff (ok : Correct B d c) (e : Fin h) (g : Fin l → Atom (Fin h))
    (z : ℕ) (v : Fin h → ℕ) :
    v ∈ inputs B d c e g z ↔ v e=z ∧ ∀ i, (g i).Holds v := by
  constructor
  · rintro ⟨he,⟨w⟩⟩
    exact ⟨he,fun i => (atom_iff ok v (g i)).mp ⟨w i⟩⟩
  · rintro ⟨he,hh⟩
    exact ⟨he,⟨fun i => Classical.choice ((atom_iff ok v (g i)).mpr (hh i))⟩⟩

theorem finite_iff (B d c : ℕ) (e : Fin h) (g : Fin l → Atom (Fin h)) (z : ℕ) :
    Finite (Solutions B d c e g z) ↔ (inputs B d c e g z).Finite := by
  rw [← Set.finite_coe_iff]
  constructor
  · intro hs
    apply Finite.of_surjective (fun s : Solutions B d c e g z => s.1)
    intro v
    exact ⟨⟨v,Classical.choice v.property.2⟩,rfl⟩
  · intro hs
    have f (v : inputs B d c e g z) (i : Fin l) :
        Finite (Evidence B d c v.val (g i)) := finite_evidence _ _ _ _ _
    unfold Solutions Payload
    infer_instance

/-- One fixed offset network. Its label projection is precisely the set
of halting inputs, with one wire assignment and finitely many proof records
per such input. The final equivalence includes every proof record. -/
theorem infinitude :
    ∃ B d c h l : ℕ, ∃ e t : Fin h, ∃ g : Fin l → Atom (Fin h), ∀ z : ℕ,
      (∀ a, ((Jump.decodeCode z).eval a).Dom ↔
        ∃ v ∈ inputs B d c e g z, v t=a) ∧
      Set.InjOn (fun v => v t) (inputs B d c e g z) ∧
      (0 ∈ Jump.infOracle z ↔ ¬Finite (Solutions B d c e g z)) := by
  obtain ⟨B,d,c,cert⟩ := finite_square
  have ok : Correct B d c := fun x b => (cert x b).2
  let S : Set (Fin 2 → ℕ) := {p | ((Jump.decodeCode (p 0)).eval (p 1)).Dom}
  have hS : REPred (fun p => p ∈ S) := by
    have hc : Computable (fun p : Fin 2 → ℕ => Jump.decodeCode (p 0)) :=
      Jump.decodeCode_computable.comp (fin_app.comp Computable.id (const 0))
    have ht : Computable (fun p : Fin 2 → ℕ => p 1) := fin_app.comp Computable.id (const 1)
    exact (Code.eval_part.comp hc ht).dom_re
  obtain ⟨h,l,e,t,g,net⟩ := Synthesis.network S hS
  refine ⟨B,d,c,h,l,e,t,g,fun z => ?_⟩
  have hit (a : ℕ) : ((Jump.decodeCode z).eval a).Dom ↔
      ∃ v ∈ inputs B d c e g z, v t=a := by
    change (![z,a] : Fin 2 → ℕ) ∈ S ↔ _
    rw [(net ![z,a]).1]
    constructor
    · rintro ⟨v,he,ht,hg⟩
      exact ⟨v,(input_iff ok e g z v).mpr ⟨he,hg⟩,ht⟩
    · rintro ⟨v,hv,ht⟩
      obtain ⟨he,hg⟩ := (input_iff ok e g z v).mp hv
      exact ⟨v,he,ht,hg⟩
  have inj : Set.InjOn (fun v => v t) (inputs B d c e g z) := by
    intro v hv w hw heq
    obtain ⟨he,ha⟩ := (input_iff ok e g z v).mp hv
    obtain ⟨he',ha'⟩ := (input_iff ok e g z w).mp hw
    exact (net ![z,v t]).2 v w ⟨he,rfl,ha⟩ ⟨he',heq.symm,ha'⟩
  refine ⟨hit,inj,?_⟩
  have eq : {a | ((Jump.decodeCode z).eval a).Dom} =
      (fun v => v t) '' inputs B d c e g z := by
    ext a
    exact hit a
  rw [Jump.infOracle_iff, Runs.infDomain_iff_infinite,eq, finite_iff]
  exact ⟨fun hi hf => hi (hf.image _),fun hi hf => hi (hf.of_finite_image inj)⟩

end
end Extensions.Networks
