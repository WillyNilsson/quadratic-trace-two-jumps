import Extensions.Tests

namespace Extensions.Boxes
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals
open Extensions.Forms Extensions.Encoding
open Extensions.Flatten Extensions.Offsets Extensions.Measure Extensions.Lattice

variable {I : Type} {p q l t : Vec I → ℕ} {a : Vec I → ℤ}
  {Y L H : Vec I → ℝ}

theorem difference (hp : NatForm p) (ha : Signed a) (n : ℕ) :
    Calc (fun v => diff (p v) n (a v)) := by
  induction n generalizing a with
  | zero => exact weighted ha
  | succ n ih => exact (ih (ha.add hp.int)).sub (ih ha)

theorem series (h : Plain Y) (n : ℕ) : Plain (fun v => geom (Y v) n) := by
  induction n with
  | zero => exact Plain.zero
  | succ n ih => exact (h.pow n).add ih

theorem shift (hq : NatForm q) (ha : Signed a) (n : ℕ) :
    Signed (fun v => index (a v) (q v) n) := by
  simpa only [index,Nat.cast_mul,Nat.cast_ofNat] using ha.sub (((hq.scale 160).scale n).int)

theorem residual_test (hq : NatForm q) (ha : Signed a) (hY : Plain Y) (n : ℕ) :
    Calc (fun v => residual (Y v) (a v) (q v) n) :=
  ((Plain.power ha).mul (hY.mul ((series (power hq) 160).pow n))).toCalc.sub
    (difference (hq.scale 160) ha n)

theorem scale_test (hq : NatForm q) (ha : Signed a) (n : ℕ) :
    Plain (fun v => scaleBy (a v) (q v) n) :=
  (Plain.power ha).mul (((power (hq.scale 160)).sub Forms.unit).pow n)

theorem below (hq : NatForm q) (hY : Plain Y) (hH : Plain H) (ha : Signed a) (n : ℕ) :
    Test (fun v => Below (q v) n (Y v) (H v) (a v)) := by
  have r := residual_test hq (shift hq ha n) hY n
  have s := ((scale_test hq (shift hq ha n) n).mul hH).toCalc
  exact ((less s.neg r).and (less r s)).iff fun _ => abs_lt.symm

theorem above (hq : NatForm q) (hY : Plain Y) (hH : Plain H) (ha : Signed a) (n : ℕ) :
    Test (fun v => Above (q v) n (Y v) (H v) (a v)) := by
  have r := residual_test hq (shift hq ha n) hY n
  have s := ((scale_test hq (shift hq ha n) n).mul hH).toCalc
  apply ((less s r).or (less s r.neg)).iff
  intro v
  unfold Above
  rw [show ∀ x : ℝ, |x| = max x (-x) from fun _ => rfl,lt_max_iff]

def SignedPair (a : Vec I → Offsets.Pair) := Signed (fun v => (a v).1) ∧ Signed (fun v => (a v).2)

theorem box {b : Vec I → Offsets.Pair} (hq : NatForm q) (hY : Plain Y)
    (hl : Plain L) (hh : Plain H) (hb : SignedPair b) (n : ℕ) :
    Test (fun v => Box (q v) n (Y v) (L v) (H v) (b v)) := by
  have hy := hY.mul (show Plain (I:=I) (fun _ => beta) by simpa using power (I:=I) (num 1))
  exact ((above hq hY hl hb.1 n).or (above hq hy hl hb.2 n)).and
    ((below hq hY hh hb.1 n).and (below hq hy hh hb.2 n))

theorem inv (hp : NatForm p) : Plain (fun v => 1 / beta^(p v)) := by
  simpa only [one_div,zpow_neg,zpow_natCast] using Plain.power hp.int.neg

theorem polynomial (h : Plain Y) (P : Polynomial ℤ) :
    Plain (fun v => Period.value P (Y v)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simpa [Period.value,Polynomial.eval₂_add] using hp.add hq
  | monomial n a => simpa [Period.value] using (integer a).mul (h.pow n)

theorem gaps (hp : NatForm p) : Plain (fun v => ev beta (Lattice.gap (p v))) := by
  simp only [Lattice.gap,map_sub,map_pow,evX,map_one]
  exact (power hp).sub Forms.unit

theorem defects (hp : NatForm p) (hq : NatForm q) (ht : NatForm t) :
    Plain (fun v => ev beta (defect Quadratic.coeff 22 (p v) (q v) (t v))) := by
  simp only [defect,map_sub,map_mul,map_pow,Lattice.map_value]
  exact ((polynomial (gaps hp) _).pow 2).sub
    ((polynomial (gaps hq) _).mul (polynomial (gaps ht) _))

def SignedTuple (a : Vec I → Tuple) := SignedPair (fun v => (a v).1) ∧
  SignedPair (fun v => (a v).2.1) ∧ SignedPair (fun v => (a v).2.2.1) ∧
  SignedPair (fun v => (a v).2.2.2.1) ∧ SignedPair (fun v => (a v).2.2.2.2)

theorem checks {b : Vec I → Tuple} (B : ℕ) (hp : NatForm p) (hq : NatForm q) (ht : NatForm t)
    (hl : NatForm l) (hY : Plain Y) (hb : SignedTuple b) :
    Test (fun v => Checks B (p v) (q v) (t v) (l v) (Y v) (b v)) := by
  have e : Plain (fun v => eps (q v)) := inv (hq.scale 100)
  have f : Plain (fun v => allowance B (p v) (q v) (t v)) := by
    simpa only [Offsets.allowance,one_div,← div_eq_mul_inv] using e.mul (inv (((hp.add hq).add ht).scale B))
  have g : Plain (fun v => outer (l v)) := by
    simp only [outer,← pow_mul,mul_comm (l _) 8]
    exact inv (hl.scale 8)
  have h := (show Plain (I:=I) (fun _ => 3) by simpa using natural (I:=I) 3).mul e
  have r (x : Vec I → ℕ) (hx : NatForm x) :
      Plain (fun v => ev beta (Lattice.gap (x v)^24)*Y v) := by
    simp only [map_pow];exact ((gaps hx).pow 24).mul hY
  exact (box hq hY Forms.unit.neg f hb.1 0).and
    ((box hq (r p hp) Forms.unit.neg h hb.2.1 24).and
    ((box hq (r t ht) Forms.unit.neg h hb.2.2.1 24).and
    ((box hq ((defects hp hq ht).mul hY) Forms.unit.neg h hb.2.2.2.1 24).and
    (box hq hY h g hb.2.2.2.2 22))))

end
end Extensions.Boxes
