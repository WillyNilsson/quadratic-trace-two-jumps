import Extensions.Tests

namespace Extensions.Presentation
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding

variable {I J L : Type}

def join (v : Vec I) (w : Vec J) : Vec (I ⊕ J) := Sum.elim v w
def left (v : Vec (I ⊕ J)) : Vec I := fun i => v (.inl i)
def right (v : Vec (I ⊕ J)) : Vec J := fun i => v (.inr i)
theorem eta (v : Vec (I ⊕ J)) : join (left v) (right v)=v := by
  funext i;cases i <;> rfl
theorem inputs {u : Vec I → Vec J} {w : Vec I → Vec L}
    (hu : ∀ i, NatForm (fun v => u v i)) (hw : ∀ j, NatForm (fun v => w v j)) :
    ∀ i, NatForm (fun v => join (u v) (w v) i) := by
  rintro (i|i)
  · exact hu i
  · exact hw i

def Pres (P : Vec I → Prop) :=
  ∃ J : Type, Finite J ∧ ∃ R : Vec (I ⊕ J) → Prop, Test R ∧
    ∀ v, (P v ↔ ∃ w, R (join v w)) ∧ {w | R (join v w)}.Finite

variable {P Q : Vec I → Prop}
theorem base (h : Test P) : Pres P := by
  refine ⟨Empty,inferInstance,fun v => P (left v),h.pull (fun i => var _),fun v => ⟨?_,?_⟩⟩
  · exact ⟨fun hp => ⟨fun _ => 0,hp⟩,fun ⟨_,hp⟩ => hp⟩
  · exact Set.toFinite _

theorem Pres.iff (h : Pres P) (e : ∀ v, P v ↔ Q v) : Pres Q := by
  rwa [show Q=P from funext fun v => propext (e v).symm]

theorem Pres.project [Finite J] {B : Vec (I ⊕ J) → Prop}
    (h : Pres B) (hf : ∀ v : Vec I, {w | B (join v w)}.Finite) :
    Pres (fun v => ∃ w, B (join v w)) := by
  obtain ⟨L,_,C,hc,e⟩ := h
  let f := fun v : Vec (I ⊕ J ⊕ L) => join (join (left v) (left (right v))) (right (right v))
  have g : ∀ i, NatForm (fun v => f v i) := by
    rintro ((i|j)|l) <;> exact var _
  refine ⟨J ⊕ L,inferInstance,_,hc.pull g,fun v => ⟨?_,?_⟩⟩
  · constructor
    · rintro ⟨w,hw⟩
      obtain ⟨z,hz⟩ := (e _).1.mp hw
      exact ⟨join w z,hz⟩
    · rintro ⟨r,hr⟩
      exact ⟨left r,(e _).1.mpr ⟨right r,hr⟩⟩
  · apply ((hf v).biUnion (fun w _ => (e (join v w)).2.image (join w))).subset
    intro r hr
    exact Set.mem_iUnion₂.mpr ⟨left r,(e _).1.mpr ⟨right r,hr⟩,right r,hr,eta r⟩

theorem Pres.and (h : Pres P) (g : Pres Q) : Pres (fun v => P v ∧ Q v) := by
  obtain ⟨J,_,B,hb,e⟩ := h
  obtain ⟨L,_,C,hc,d⟩ := g
  let f := fun v : Vec (I ⊕ J ⊕ L) => join (left v) (left (right v))
  let u := fun v : Vec (I ⊕ J ⊕ L) => join (left v) (right (right v))
  have a : ∀ i, NatForm (fun v => f v i) := by rintro (i|j) <;> exact var _
  have b : ∀ i, NatForm (fun v => u v i) := by rintro (i|j) <;> exact var _
  refine ⟨J ⊕ L,inferInstance,_,(hb.pull a).and (hc.pull b),fun v => ⟨?_,?_⟩⟩
  · dsimp only
    rw [(e v).1,(d v).1]
    exact ⟨fun ⟨⟨w,hw⟩,⟨z,hz⟩⟩ => ⟨join w z,hw,hz⟩,
      fun ⟨r,hr⟩ => ⟨⟨left r,hr.1⟩,⟨right r,hr.2⟩⟩⟩
  · apply (((e v).2.prod (d v).2).image (fun x => join x.1 x.2)).subset
    intro r hr
    exact ⟨(left r,right r),⟨hr.1,hr.2⟩,eta r⟩

theorem zeros [Finite J] {f : Vec I → Vec J} (h : ∀ i, NatForm (fun v => f v i)) :
    Test (fun v => f v = fun _ => 0) :=
  (every (B:=fun v i => f v i = 0) (fun i => Encoding.eq (h i) (num 0))).iff fun _ =>
    funext_iff.symm

theorem Pres.or (h : Pres P) (g : Pres Q) : Pres (fun v => P v ∨ Q v) := by
  obtain ⟨J,_,B,hb,e⟩ := h
  obtain ⟨L,_,C,hc,d⟩ := g
  let f := fun v : Vec (I ⊕ J ⊕ L) => join (left v) (left (right v))
  let u := fun v : Vec (I ⊕ J ⊕ L) => join (left v) (right (right v))
  have a : ∀ i, NatForm (fun v => f v i) := by rintro (i|j) <;> exact var _
  have b : ∀ i, NatForm (fun v => u v i) := by rintro (i|j) <;> exact var _
  have s := zeros (f:=fun v : Vec (I ⊕ J ⊕ L) => right (right v)) (fun _ => var _)
  have t := zeros (f:=fun v : Vec (I ⊕ J ⊕ L) => left (right v)) (fun _ => var _)
  refine ⟨J ⊕ L,inferInstance,_,((hb.pull a).and s).or ((hc.pull b).and t),
    fun v => ⟨?_,?_⟩⟩
  · dsimp only
    rw [(e v).1,(d v).1]
    constructor
    · rintro (⟨w,hw⟩|⟨z,hz⟩)
      · exact ⟨join w (fun _ => 0),Or.inl ⟨hw,rfl⟩⟩
      · exact ⟨join (fun _ => 0) z,Or.inr ⟨hz,rfl⟩⟩
    · rintro ⟨r,h|h⟩
      · exact Or.inl ⟨left r,h.1⟩
      · exact Or.inr ⟨right r,h.1⟩
  · apply (((e v).2.image (fun w => join w (fun _ : L => 0))).union
      ((d v).2.image (join (fun _ : J => 0)))).subset
    rintro r (⟨h,hz⟩|⟨h,hz⟩)
    · exact Or.inl ⟨left r,h,by change right r = _ at hz;rw [← hz];exact eta r⟩
    · exact Or.inr ⟨right r,h,by change left r = _ at hz;rw [← hz];exact eta r⟩

theorem each [Finite J] {B : Vec I → J → Prop} (h : ∀ i, Pres (fun v => B v i)) :
    Pres (fun v => ∀ i, B v i) := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ s : Finset J, Pres (fun v => ∀ i ∈ s, B v i) from
    (this Finset.univ).iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (base (fixed True)).iff fun _ => by simp
  | insert i s _ ih => exact ((h i).and ih).iff fun _ => by simp

theorem someCase [Finite J] {B : Vec I → J → Prop} (h : ∀ i, Pres (fun v => B v i)) :
    Pres (fun v => ∃ i, B v i) := by
  classical
  let _ := Fintype.ofFinite J
  suffices ∀ s : Finset J, Pres (fun v => ∃ i ∈ s, B v i) from
    (this Finset.univ).iff fun _ => by simp
  intro s
  induction s using Finset.induction_on with
  | empty => exact (base (fixed False)).iff fun _ => by simp
  | insert i s _ ih => exact ((h i).or ih).iff fun _ => by simp

theorem prev {p : Vec I → ℕ} (h : NatForm p) : NatForm (fun v : Vec (I ⊕ J) => p (left v)) :=
  fun _ u hu => h (u:=fun v => left (u v)) (fun i => hu (.inl i))

end
end Extensions.Presentation
