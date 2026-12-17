import Extensions.Boxes
import Extensions.Presentation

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

abbrev Digit := Bool × Fin 22
abbrev Part := Fin 5 × Bool
abbrev Fields := Fin 3 ⊕ Digit ⊕ (Bool × Part)
abbrev Data := Vec Fields
def small (v : Data) (i : Fin 3) := v (.inl i)
def digit (v : Data) (i : Digit) := v (.inr (.inl i))
def side (v : Data) (b : Bool) (i : Part) := v (.inr (.inr (b,i)))
def signed (v : Data) (i : Part) : ℤ := (side v true i:ℤ)-side v false i
def pair (v : Data) (i : Fin 5) : Offsets.Pair := (signed v (i,true),signed v (i,false))
def tuple (v : Data) : Tuple := (pair v 0,pair v 1,pair v 2,pair v 3,pair v 4)
def get (a : Tuple) (i : Part) :=
  let p := ![a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2] i.1
  if i.2 then p.1 else p.2
theorem decode (v : Data) (i : Part) : get (tuple v) i = signed v i := by
  obtain ⟨i,b⟩ := i
  fin_cases i <;> cases b <;> rfl

def scalar (q : ℕ) : (n : ℕ) → (Fin n → ℕ) → ℝ
  | 0, _ => 0
  | n+1, f => beta^(f 0)+(beta^q-1)*scalar q n (Fin.tail f)

theorem agree (q n : ℕ) (f : Fin n → Fin q) :
    scalar q n (fun i => (f i).val)=Shadow.scalar q n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [scalar,Shadow.scalar,← ih];rfl

def field (q : ℕ) (v : Data) :=
  (scalar q 22 (fun i => digit v (true,i))-scalar q 22 (fun i => digit v (false,i)))*
    (beta^(small v 2)-beta^(small v 1))

def Limits (T q : ℕ) (v : Data) :=
  small v 0 < 4*T+1 ∧ small v 1 < 258*T+1 ∧ small v 2 < 258*T+1 ∧
  (∀ i, digit v i < q) ∧ (∀ i, side v true i=0 ∨ side v false i=0)

def Validity (B T p q t : ℕ) (v : Data) :=
  Limits T q v ∧ Certificate.Big q ∧ 1000 ≤ q ∧ q ≤ T ∧ Annulus.Band q (small v 0) ∧
  (p:ℝ) ≤ (beta^(small v 0))^2 ∧ (t:ℝ) ≤ (beta^(small v 0))^2 ∧
  small v 1 < small v 2 ∧ Checks B p q t (small v 0) (field q v) (tuple v)

variable {B T p q t : ℕ}
def unpack (v : Data) (h : Limits T q v) : Choice T q × Tuple :=
  ((⟨_,h.1⟩,⟨_,h.2.1⟩,⟨_,h.2.2.1⟩,
    fun i => ⟨_,h.2.2.2.1 (true,i)⟩,fun i => ⟨_,h.2.2.2.1 (false,i)⟩),tuple v)

theorem valid (v : Data) (h : Limits T q v) :
    Valid B T p q t (unpack v h) ↔ Validity B T p q t v := by
  simp only [Valid,unpack,Shadow.signal,Bridge.base,← agree,Validity,field,and_iff_right h]

def pack (u : Choice T q × Tuple) : Data :=
  join ![u.1.1.val,u.1.2.1.val,u.1.2.2.1.val] (join
   (fun i => if i.1 then (u.1.2.2.2.1 i.2).val else (u.1.2.2.2.2 i.2).val)
   (fun i => if i.1 then (get u.2 i.2).toNat else (-get u.2 i.2).toNat))

theorem limits_pack (u : Choice T q × Tuple) : Limits T q (pack u) := by
  refine ⟨u.1.1.isLt,u.1.2.1.isLt,u.1.2.2.1.isLt,?_,?_⟩
  · rintro ⟨b,i⟩
    cases b
    · exact (u.1.2.2.2.2 i).isLt
    · exact (u.1.2.2.2.1 i).isLt
  · intro i
    change (get u.2 i).toNat = 0 ∨ (-get u.2 i).toNat=0
    omega

theorem restore (u : Choice T q × Tuple) : unpack (pack u) (limits_pack u) = u := by
  have e (i) : signed (pack u) i = get u.2 i := by
    change ((get u.2 i).toNat:ℤ) - (-get u.2 i).toNat = _
    omega
  apply Prod.ext
  · rfl
  · change tuple (pack u)=u.2
    unfold tuple pair
    simp only [e]
    rfl

theorem canonical (v : Data) (h : Limits T q v) : pack (unpack v h) = v := by
  funext i
  rcases i with i|⟨b,j⟩|⟨b,j⟩
  · fin_cases i <;> rfl
  · cases b <;> rfl
  · have hh := h.2.2.2.2 j
    change (if b then (get (tuple v) j).toNat else (-get (tuple v) j).toNat) = side v b j
    rw [decode,signed];cases b <;> simp only [Bool.false_eq_true,if_false,if_true] <;> omega

theorem represent (B T p q t : ℕ) :
    (Observed B T p q t ↔ ∃ v, Validity B T p q t v) ∧
      {v | Validity B T p q t v}.Finite := by
  constructor
  · rw [← records]
    constructor
    · rintro ⟨⟨u,h⟩⟩
      exact ⟨_,(valid _ (limits_pack u)).mp (by rwa [restore])⟩
    · rintro ⟨v,h⟩
      exact ⟨⟨_,(valid _ h.1).mpr h⟩⟩
  · have := finite_record B T p q t
    apply (Set.finite_range (fun r : Record B T p q t => pack r.val)).subset
    intro v h
    exact ⟨⟨_,(valid _ h.1).mpr h⟩,canonical _ h.1⟩
end
end Extensions.Records
