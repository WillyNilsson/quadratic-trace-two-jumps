import Extensions.Forms

namespace Extensions.Encoding
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals

open Extensions.Forms
variable {n : ℕ} {I : Type} {u : V n → Vec I}

def Fits (r : Path n) (d : ℕ) :=
  ∀ v, d*len v (width n) ≤ len v r

theorem shrink {d e : ℕ} {r : Path n} (h : Fits r d) (le : e ≤ d) : Fits r e :=
  fun v => (Nat.mul_le_mul_right _ le).trans (h v)

theorem constant {d : ℕ} {r : Path n} (h : Fits r d) (v : V n) : d ≤ len v r :=
  (Nat.le_mul_of_pos_right _ (width_one v)).trans (h v)

def Code (P : V n → Prop) := ∃ d : ℕ,
  ∀ ⦃X : Type⦄ ⦃E A : X → ℕ⦄ ⦃K : X → Col n → ℕ⦄ ⦃r : Path n⦄,
    Fits r d → Frame E A K r → Raw E (fun _ x => P (data (K x)))

def Test (P : Vec I → Prop) :=
  ∀ ⦃n : ℕ⦄ ⦃u : V n → Vec I⦄, Maps u → Code (fun v => P (u v))

def Readable (f : V n → ℝ) := ∃ d c : ℕ,
  ∀ ⦃X : Type⦄ ⦃E A : X → ℕ⦄ ⦃K : X → Col n → ℕ⦄ ⦃r : Path n⦄,
    Frame E A K r → ∀ M : X → ℕ,
    (∀ x, d*len (data (K x)) (width n) ≤ M x) →
    (∀ x, M x ≤ len (data (K x)) r) →
    ∃ t, Linear E t ∧ ∀ x, Good (A x) (len (data (K x)) r) (M x) c (f (data (K x))) (t x)

theorem read_atom {w : Vec I → ℤ} (b : Bool) (hw : Signed w) (hu : Maps u) :
    Readable (fun v => (Signals.coeff b (w (u v)):ℝ)*beta^(w (u v))) := by
  obtain ⟨i,j,hi,hj,he⟩ := hw
  obtain ⟨p,hp⟩ := hi hu
  obtain ⟨q,hq⟩ := hj hu
  dsimp only at hp hq
  let d := p.length+q.length+1
  refine ⟨d,2,?_⟩
  intro X E A K r fr M big le
  let v := fun x => data (K x)
  let y := fun x => w (u (v x))
  have eq (x) : y x = (len (v x) p:ℤ)-len (v x) q := by unfold y;rw [he,hp,hq]
  have bd (x) : len (v x) p ≤ M x ∧ len (v x) q ≤ M x ∧ 1 ≤ M x := by
    have hh := big x
    change d*len (v x) (width n) ≤ M x at hh
    unfold d at hh
    rw [Nat.succ_mul,add_mul] at hh
    have := width_one (v x)
    constructor
    · exact (bound _ _).trans (by omega)
    exact ⟨(bound _ _).trans (by omega),by omega⟩
  have limits' (x) : -(M x:ℤ) ≤ y x ∧ y x ≤ M x := by
    have := bd x
    rw [eq];omega
  let s := fun x => rowAt (A x) (y x)
  have hs : Index E s := locate fr p q (fun x => (bd x).1.trans (le x))
    (fun x => (bd x).2.1.trans (le x)) (fun x => by unfold s;rw [eq])
  have hg (x) : Guard (layout n) (A x) (K x) (s x) := by
    have := limits' x
    have := le x
    exact (at_row (w:=y x) (fr.ok x).1 (by omega) (by omega)).1
  refine ⟨fun x => Signals.read b (K x) (s x),?_,fun x =>
    calibrated b (fr.ok x).1 (bd x).2.2 (le x) (limits' x).1 (limits' x).2⟩
  cases b with
  | false => exact nat hs.val
  | true => exact residual (layout n) (shifted fr hs hg)

theorem readable {f : Vec I → ℝ} (hf : Calc f) (hu : Maps u) : Readable (fun v => f (u v)) := by
  induction hf with
  | atom b hw => exact read_atom b hw hu
  | neg _ ih =>
    obtain ⟨d,c,h⟩ := ih
    refine ⟨d,c,?_⟩
    intro X E A K r fr M big le
    obtain ⟨t,ht,he⟩ := h fr M big le
    exact ⟨_,ht.neg,fun x => (he x).neg⟩
  | add _ _ h g =>
    obtain ⟨d,c,h⟩ := h
    obtain ⟨e,b,g⟩ := g
    refine ⟨d+e,c+b+1,?_⟩
    intro X E A K r fr M big le
    obtain ⟨t,ht,he⟩ := h fr M (fun x => (Nat.mul_le_mul_right _
      (show d ≤ d+e by omega)).trans (big x)) le
    obtain ⟨s,hs,hg⟩ := g fr M (fun x => (Nat.mul_le_mul_right _
      (show e ≤ d+e by omega)).trans (big x)) le
    exact ⟨_,ht.add hs,fun x => (he x).add (hg x)⟩

theorem positive {f : Vec I → ℝ} (hf : Calc f) : Test (fun v => 0 < f v) := by
  intro n u hu
  obtain ⟨d,c,h⟩ := readable hf hu
  refine ⟨4*d+c+2,?_⟩
  intro X E A K r fits fr
  let M := fun x => d*len (data (K x)) (width n)
  have hl (x) : 4*M x+c+2 ≤ len (data (K x)) r := by
    have e := fits (data (K x))
    rw [add_mul,add_mul,mul_assoc] at e
    unfold M
    have := width_one (data (K x))
    have := Nat.le_mul_of_pos_right c this
    omega
  obtain ⟨t,ht,he⟩ := h fr M (fun _ => le_rfl) (fun x => by have := hl x;omega)
  apply ((nat (back fr).val).lt ht).iff
  intro z x
  exact (he x).compare (hl x) (by have := limits (fr.ok x).1;omega)

end
end Extensions.Encoding
