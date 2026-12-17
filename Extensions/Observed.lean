import Extensions.Records

namespace Extensions.Records
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding
open Extensions.Flatten Extensions.Offsets Extensions.Measure Extensions.Lattice
open Extensions Extensions.Presentation Extensions.Fibres Extensions.Readout

variable {I : Type} {T p q t : Vec I → ℕ} {r : Vec I → Data}
theorem big (hq : NatForm q) : Test (fun v => Certificate.Big (q v)) := by
  classical
  by_cases h : ∃ n, Certificate.Big n
  · apply (cmp (num (Nat.find h)) hq).iff
    intro v
    constructor
    · intro he
      obtain ⟨hl,hh⟩ := Nat.find_spec h
      exact ⟨hl.trans he,hh.trans_le (by gcongr)⟩
    · exact fun hz => Nat.find_min' h hz
  · exact (fixed False).iff fun _ => ⟨False.elim,fun hb => h ⟨_,hb⟩⟩

theorem scalar_test (hq : NatForm q) (n : ℕ) {f : Vec I → Fin n → ℕ}
    (h : ∀ i, NatForm (fun v => f v i)) :
    Plain (fun v => scalar (q v) n (f v)) := by
  induction n with
  | zero => exact Plain.zero
  | succ n ih =>
    exact (power (h 0)).add (((power hq).sub Forms.unit).mul
      (ih (f:=fun v => Fin.tail (f v)) (fun i => h i.succ)))

theorem record_test (B : ℕ) (hT : NatForm T) (hp : NatForm p) (hq : NatForm q)
    (ht : NatForm t) (h : ∀ i, NatForm (fun v => r v i)) :
    Test (fun v => Validity B (T v) (p v) (q v) (t v) (r v)) := by
  have sm (i) : NatForm (fun v => small (r v) i) := h _
  have dg (i) : NatForm (fun v => digit (r v) i) := h _
  have sd (b i) : NatForm (fun v => side (r v) b i) := h _
  have sg (i) : Signed (fun v => signed (r v) i) := (sd true i).int.sub (sd false i).int
  have pr (i) : Boxes.SignedPair (fun v => pair (r v) i) := ⟨sg _,sg _⟩
  have st : Boxes.SignedTuple (fun v => tuple (r v)) := ⟨pr 0,pr 1,pr 2,pr 3,pr 4⟩
  have sc (b) := scalar_test hq 22 (f:=fun v i => digit (r v) (b,i)) (fun i => dg _)
  have he : Plain (fun v => field (q v) (r v)) :=
    ((sc true).sub (sc false)).mul ((power (sm 2)).sub (power (sm 1)))
  have cap (x : Vec I → ℕ) (hx : NatForm x) :
      Test (fun v => (x v:ℝ) ≤ (beta^(small (r v) 0))^2) := by
    simp only [← pow_mul,mul_comm (small _ _) 2]
    exact cast_le hx ((sm 0).scale 2)
  have hl : Test (fun v => Limits (T v) (q v) (r v)) := by
    unfold Limits
    refine (lt (sm 0) ((hT.scale 4).add (num 1))).and
      ((lt (sm 1) ((hT.scale 258).add (num 1))).and
      ((lt (sm 2) ((hT.scale 258).add (num 1))).and (Test.and ?_ ?_)))
    · apply every;intro i;exact lt (dg i) hq
    · apply every;intro i
      exact (Encoding.eq (sd true i) (num 0)).or (Encoding.eq (sd false i) (num 0))
  exact hl.and ((big hq).and ((cmp (num 1000) hq).and ((cmp hq hT).and
    ((band hq (sm 0)).and ((cap p hp).and ((cap t ht).and ((lt (sm 1) (sm 2)).and
    (Boxes.checks B hp hq ht (sm 0) he st))))))))

theorem observed (B : ℕ) (hT : NatForm T) (hp : NatForm p) (hq : NatForm q) (ht : NatForm t) :
    Pres (fun v => Observed B (T v) (p v) (q v) (t v)) :=
  ⟨Fields,inferInstance,_,record_test B (prev hT) (prev hp) (prev hq) (prev ht)
    (r:=@right I Fields) (fun i => var (Sum.inr i)),fun v => represent B (T v) (p v) (q v) (t v)⟩

end
end Extensions.Records
