import Extensions.Networks
import Extensions.Encoding

namespace Extensions.Encoding
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding

variable {I J : Type} {P Q : Vec I → Prop} {p q : Vec I → ℕ} {a b : Vec I → ℝ}
theorem Test.iff (h : Test P) (e : ∀ v, P v ↔ Q v) : Test Q := by
  rwa [show Q=P from funext fun v => propext (e v).symm]

theorem Test.and (h : Test P) (g : Test Q) : Test (fun v => P v ∧ Q v) := by
  intro n u hu
  obtain ⟨d,h⟩ := h hu
  obtain ⟨c,g⟩ := g hu
  exact ⟨d+c,fun _ _ _ _ _ hf fr =>
    (h (shrink hf (by omega)) fr).and (g (shrink hf (by omega)) fr)⟩

theorem Test.not (h : Test P) : Test (fun v => ¬ P v) := by
  intro n u hu
  obtain ⟨d,h⟩ := h hu
  exact ⟨d,fun _ _ _ _ _ hf fr => (h hf fr).not⟩

theorem Test.or (h : Test P) (g : Test Q) : Test (fun v => P v ∨ Q v) :=
  (h.not.and g.not).not.iff fun _ => by tauto

theorem Test.pull (h : Test P) {f : Vec J → Vec I} (g : ∀ i, NatForm (fun v => f v i)) :
    Test (fun v => P (f v)) := fun _ u hu => h (u:=fun v => f (u v)) (fun i => g i hu)

theorem less (ha : Calc a) (hb : Calc b) : Test (fun v => a v < b v) :=
  (positive (hb.sub ha)).iff fun _ => sub_pos
theorem le (ha : Calc a) (hb : Calc b) : Test (fun v => a v ≤ b v) :=
  (less hb ha).not.iff fun _ => not_lt

theorem cmp (hp : NatForm p) (hq : NatForm q) : Test (fun v => p v ≤ q v) :=
  (le (power hp).toCalc (power hq).toCalc).iff fun _ => pow_le_pow_iff_right₀ beta1
theorem lt (hp : NatForm p) (hq : NatForm q) : Test (fun v => p v < q v) :=
  (cmp hq hp).not.iff fun _ => not_le
theorem eq (hp : NatForm p) (hq : NatForm q) : Test (fun v => p v = q v) :=
  ((cmp hp hq).and (cmp hq hp)).iff fun _ => le_antisymm_iff.symm
theorem fixed (B : Prop) : Test (I:=I) (fun _ => B) := by
  by_cases h : B
  · exact (eq (num 0) (num 0)).iff fun _ => by simp [h]
  · exact (lt (num 0) (num 0)).iff fun _ => by simp [h]

theorem every [Finite J] {B : Vec I → J → Prop} (h : ∀ i, Test (fun v => B v i)) :
    Test (fun v => ∀ i, B v i) := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ s : Finset J, Test (fun v => ∀ i ∈ s, B v i) from
    (this Finset.univ).iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (fixed True).iff fun _ => by simp
  | insert i s _ ih => exact ((h i).and ih).iff fun _ => by simp

theorem cast_le (hp : NatForm p) (hq : NatForm q) :
    Test (fun v => (p v:ℝ) ≤ beta^(q v)) := by
  apply (le (weight hp) (power (hp.add hq)).toCalc).iff
  intro v
  rw [pow_add,mul_comm (beta^_),mul_le_mul_iff_left₀ (pow_pos beta0 _)]

theorem band (hp : NatForm p) (hq : NatForm q) :
    Test (fun v => Extensions.Annulus.Band (p v) (q v)) := by
  apply Test.and (cast_le hp hq)
  have hc := (weight hp).add (weight hp)
  apply (le (power (hq.add hp)).toCalc (hc.add hc)).iff
  intro v
  rw [pow_add,show (p v:ℝ)*beta^(p v)+p v*beta^(p v)+
     (p v*beta^(p v)+p v*beta^(p v))=4*p v*beta^(p v) by ring,
     mul_le_mul_iff_left₀ (pow_pos beta0 _)]

end
end Extensions.Encoding
