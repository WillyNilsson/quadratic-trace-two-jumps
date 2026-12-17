import Extensions.Observed

namespace Extensions.Gates
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding
open Extensions.Flatten Extensions.Offsets Extensions.Measure Extensions.Lattice
open Extensions Extensions.Presentation Extensions.Fibres Extensions.Readout

open FixedQuery FixedQuery.Wiring
variable {I : Type} {T x b : Vec I → ℕ}

abbrev Triple := Fin 1000 × Fin 1000 × Fin 1000
def atPoint (B T x b : ℕ) (u : Vec (Fin 3)) (i : Fin 1000) :=
  Observed B T (u 0+i.val*x) (u 1+i.val) (u 2+i.val*b)
def tri (B T x b : ℕ) (a : Triple) (u : Vec (Fin 3)) :=
  (a.1.val ≠ a.2.1.val ∧ a.1.val ≠ a.2.2.val ∧ a.2.1.val ≠ a.2.2.val) ∧
  atPoint B T x b u a.1 ∧ atPoint B T x b u a.2.1 ∧ atPoint B T x b u a.2.2

theorem finite_tri (B T x b : ℕ) (a : Triple) : {u | tri B T x b a u}.Finite := by
  apply (Set.finite_range (fun r : Fibres.Index T =>
    ![r.2.2.2.1.val,r.2.2.2.2.1.val,r.2.2.2.2.2.val])).subset
  intro u h
  obtain ⟨_,_,hq,l,hb,hp,ht,_⟩ := h.2.1
  have he : (beta^l)^2 ≤ 16*(T:ℝ)^2 := by
    have hh : beta^l ≤ 4*T := hb.2.trans (by gcongr)
    exact (pow_le_pow_left₀ (pow_pos beta0 l).le hh 2).trans (by apply le_of_eq;ring)
  have hp' : u 0 + a.1.val*x ≤ 16*T^2 := by exact_mod_cast hp.trans he
  have ht' : u 2 + a.1.val*b ≤ 16*T^2 := by exact_mod_cast ht.trans he
  refine ⟨(a.1,a.2.1,a.2.2,⟨u 0,by omega⟩,⟨u 1,by omega⟩,⟨u 2,by omega⟩),?_⟩
  funext i;fin_cases i <;> rfl

theorem square (B : ℕ) (hT : NatForm T) (hx : NatForm x) (hb : NatForm b) :
    Pres (fun v => Square B (T v) (x v) (b v)) := by
  have ht (i : Fin 1000) : Pres (fun v : Vec (I ⊕ Fin 3) =>
      atPoint B (T (left v)) (x (left v)) (b (left v)) (right v) i) :=
    Records.observed B (prev hT)
      ((var (Sum.inr 0)).add ((prev hx).scale i.val))
      ((var (Sum.inr 1)).add (num i.val))
      ((var (Sum.inr 2)).add ((prev hb).scale i.val))
  have g : Pres (fun v => ∃ a : Triple, ∃ u, tri B (T v) (x v) (b v) a u) := by
    apply someCase
    intro a
    have h : Pres (fun v : Vec (I ⊕ Fin 3) =>
        tri B (T (left v)) (x (left v)) (b (left v)) a (right v)) :=
      (Presentation.base (fixed _)).and ((ht a.1).and ((ht a.2.1).and (ht a.2.2)))
    exact h.project (fun v => finite_tri B (T v) (x v) (b v) a)
  apply g.iff
  intro v
  constructor
  · rintro ⟨⟨i,j,k⟩,u,⟨h₁,h₂,h₃⟩,h⟩
    exact ⟨i,j,k,i.isLt,j.isLt,k.isLt,h₁,h₂,h₃,u 0,u 1,u 2,h⟩
  · rintro ⟨i,j,k,hi,hj,hk,h₁,h₂,h₃,p,y,t,h⟩
    exact ⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩),![p,y,t],⟨h₁,h₂,h₃⟩,h⟩

theorem one {P : Vec I → ℕ → Prop}
    (h : Pres (fun v : Vec (I ⊕ Unit) => P (left v) (right v ())))
    (hu : ∀ v w z, P v w → P v z → w=z) :
    Pres (fun v => ∃ w, P v w) := by
  apply (h.project _).iff
  · intro v
    exact ⟨fun ⟨w,hw⟩ => ⟨w (),hw⟩,fun ⟨w,hw⟩ => ⟨fun _ => w,hw⟩⟩
  · intro v
    apply Set.Subsingleton.finite
    intro w hw z hz
    funext i
    cases i
    exact hu v _ _ hw hz

theorem tower (hx : NatForm x) (hb : NatForm b) (d : ℕ) :
    Pres (fun v => Cap.tower (x v) d = b v) := by
  induction d generalizing I with
  | zero => exact Presentation.base (Encoding.eq hx hb)
  | succ d ih =>
    have n : NatForm (fun v : Vec (I ⊕ Unit) => right v ()) := var (Sum.inr ())
    have h : Test (fun v : Vec (I ⊕ Unit) => Cap.nextSize (right v ()) = b (left v)) := by
      have u := weight (prev (J:=Unit) hb)
      have e := (power ((prev hb).add n)).toCalc
      exact ((Encoding.le u e).and (less e (u.add (power (prev hb)).toCalc))).iff
        fun _ => (Cap.next_iff _ _).symm
    have g : Pres (fun v => ∃ w, Cap.tower (x v) d = w ∧ Cap.nextSize w = b v) := by
      apply one
      · exact (ih (prev hx) n).and (Presentation.base h)
      · exact fun _ _ _ a g => a.1.symm.trans g.1
    exact g.iff fun _ => by simp [Cap.tower]

theorem capped (B d c : ℕ) (hx : NatForm x) (hb : NatForm b) :
    Pres (fun v => Square B (Cap.tower (x v+c) d) (x v) (b v)) := by
  have n : NatForm (fun v : Vec (I ⊕ Unit) => right v ()) := var (Sum.inr ())
  have g : Pres (fun v => ∃ T, Cap.tower (x v+c) d = T ∧ Square B T (x v) (b v)) := by
    apply one
    · exact (tower (prev (hx.add (num c))) n d).and (square B n (prev hx) (prev hb))
    · exact fun _ _ _ a g => a.1.symm.trans g.1
  exact g.iff fun _ => by simp

theorem evidence (B d c : ℕ) (e : Atom I) :
    Pres (fun v => Nonempty (Networks.Evidence B d c v e)) := by
  cases e with
  | const i n => exact (Presentation.base (Encoding.eq (var i) (num n))).iff (fun _ => ⟨fun h => ⟨⟨h⟩⟩,fun ⟨h⟩ => h.down⟩)
  | add i j k => exact (Presentation.base (Encoding.eq ((var i).add (var j)) (var k))).iff (fun _ => ⟨fun h => ⟨⟨h⟩⟩,fun ⟨h⟩ => h.down⟩)
  | eq i j => exact (Presentation.base (Encoding.eq (var i) (var j))).iff (fun _ => ⟨fun h => ⟨⟨h⟩⟩,fun ⟨h⟩ => h.down⟩)
  | sq i j =>
    have n : NatForm (fun v : Vec (I ⊕ Unit) => right v ()) := var (Sum.inr ())
    have h : Pres (fun v : Vec I => ∃ w, (3 ≤ v i ∧ v j=w+w) ∧
        Square B (Cap.tower (v i+c) d) (v i) w) := by
      apply one
      · exact (Presentation.base ((cmp (num 3) (prev (var i))).and
          (Encoding.eq (prev (var j)) (n.add n)))).and (capped B d c (prev (var i)) n)
      · intro v w z hw hz
        have := hw.1.2
        have := hz.1.2
        omega
    apply h.iff
    intro v
    constructor
    · rintro ⟨w,⟨hx,hy⟩,hs⟩
      obtain ⟨f⟩ := (witness_iff _ _ _ _).mpr hs
      exact ⟨⟨⟨w,by omega⟩,f,hx,hy⟩⟩
    · rintro ⟨⟨w,f,hx,hy⟩⟩
      exact ⟨w.val,⟨hx,hy⟩,(witness_iff _ _ _ _).mp ⟨f⟩⟩

theorem network {h l : ℕ} (B d c : ℕ) (g : Fin l → Atom (Fin h)) :
    Pres (fun v => Nonempty (Networks.Payload B d c g v)) := by
  apply (each (B:=fun v i => Nonempty (Networks.Evidence B d c v (g i)))
    (fun i => evidence B d c (g i))).iff
  exact fun _ => ⟨fun hh => ⟨fun i => Classical.choice (hh i)⟩,
    fun ⟨r⟩ i => ⟨r i⟩⟩
end
end Extensions.Gates
