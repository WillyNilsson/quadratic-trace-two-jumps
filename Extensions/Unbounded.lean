import Extensions.Gates

namespace Extensions.Unbounded
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding

open Extensions Extensions.Presentation
variable {n : ℕ} {r : Path n}

def Family (P : V n → Prop) (i : Fin n) (z : ℕ) : Set (V n) := {v | v i=z ∧ P v}
def Large (r : Path n) := ∀ v, 64 ≤ len v r ∧ n+1 ≤ len v r ∧ g n ≤ len v r ∧
  ∀ i, v i ≤ len v r

theorem choose_path (n d : ℕ) : ∃ r : Path n, Fits r d ∧ Large r := by
  let c := d+64+(n+1)+g n
  let r := times (width n) c
  have fit : Fits r c := fun v => by unfold r;rw [times_len]
  refine ⟨r,shrink fit (by unfold c;omega),?_⟩
  intro v
  have hh := constant fit v
  unfold c at hh
  refine ⟨by omega,by omega,by omega,fun i => (width_index _ _).trans ?_⟩
  have := shrink fit (show 1 ≤ c by unfold c;omega) v
  simpa only [one_mul] using this

def Hit (P : V n → Prop) (i : Fin n) (r : Path n) (z b : ℕ) := ∃ a : ℕ, b < a ∧
  ∃ k, Capped (layout n) a k (len (data k) r) ∧ data k i=z ∧ P (data k)

theorem unlimited (P : V n → Prop) (i : Fin n) (hr : Large r) (z : ℕ) :
    (¬ ∃ b, ¬ Hit P i r z b) ↔ (Family P i z).Infinite := by
  classical
  constructor
  · intro hh hf
    let C := fun v : V n => {p : ℕ × (Col n → ℕ) | Capped (layout n) p.1 p.2 (len v r)}
    have hc := (hf.biUnion (fun v _ => (show (C v).Finite from
      finite_anchor (layout n) (len v r)))).image Prod.fst
    obtain ⟨b,hb⟩ := hc.bddAbove
    apply hh
    refine ⟨b,?_⟩
    rintro ⟨a,ha,k,hk,e,h⟩
    exact (not_le_of_gt ha) (hb ⟨(a,k),Set.mem_iUnion₂.mpr
      ⟨data k,⟨e,h⟩,hk⟩,rfl⟩)
  · rintro hi ⟨b,hb⟩
    apply hi
    let F := Fintype.piFinset (fun _ : Fin n => Finset.range (2*b+1))
    apply (Finset.finite_toSet F).subset
    intro v hv
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hr v
    obtain ⟨a,k,hk,rfl⟩ := exists_table v h₁ h₂ h₃ h₄
    have le : a ≤ b := le_of_not_gt (fun h => hb ⟨a,h,k,hk,hv⟩)
    apply Fintype.mem_piFinset.mpr
    intro j
    have hm : (k (U j):ℝ) ≤ 2*(a:ℝ) :=
      (Measure.linear _).trans ((Tables.size hk.1.1).1 _)
    have h : k (U j) ≤ 2*a := by exact_mod_cast hm
    apply Finset.mem_range.mpr
    unfold data
    omega

theorem port {X : Type} {E A : X → ℕ} {K : X → Col n → ℕ}
    (i : Fin n) (hr : Large r) (fr : Frame E A K r) :
    Raw E (fun z x => data (K x) i=z) := by
  have hs : Index E (fun x => A x + data (K x) i) := by
    apply locate fr [some i] []
    · intro x
      simpa only [len,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,cost,add_zero]
        using (hr (data (K x))).2.2.2 i
    · simp [len]
    · intro x
      simp [rowAt,len,cost];omega
  exact (Program.port fr.center hs).iff fun _ _ => Nat.add_left_cancel_iff

theorem compile (P : V n → Prop) (i : Fin n) (h : Code P) :
    Raw (fun x : ℕ => x) (fun z _ => (Family P i z).Infinite) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨r,fit,hr⟩ := choose_path n d
  let E := fun x : ℕ => x
  have hits : Raw E (fun z _ => ∃ b, ¬ Hit P i r z b) := by
    apply bindIndex
    intro Y F f e b hb
    apply Raw.not
    unfold Hit
    apply bindIndex
    intro Z G j e' a ha
    apply ((hb.lift e').lt ha).and
    apply bindFrame ha r (fun v => (hr v).1)
    intro W H u e'' k fr
    exact (port i hr fr).and (h fit fr)
  exact hits.not.iff fun z _ => unlimited P i hr z

end
end Extensions.Unbounded
