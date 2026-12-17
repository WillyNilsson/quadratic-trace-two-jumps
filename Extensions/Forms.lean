import Extensions.Signals

namespace Extensions.Forms
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

open Extensions.Addresses Extensions.Conjugates Extensions.Signals

abbrev Vec (I : Type) := I → ℕ
abbrev V (n : ℕ) := Vec (Fin n)
def LinearNat {n : ℕ} (f : V n → ℕ) := ∃ p : Path n, ∀ v, f v = len v p
def Maps {I : Type} {n : ℕ} (f : V n → Vec I) :=
  ∀ i, LinearNat (fun v => f v i)
variable {I : Type}
def NatForm (f : Vec I → ℕ) := ∀ ⦃n : ℕ⦄ ⦃u : V n → Vec I⦄, Maps u → LinearNat (fun v => f (u v))
def Signed (f : Vec I → ℤ) := ∃ p q, NatForm p ∧ NatForm q ∧ ∀ v, f v = (p v:ℤ)-q v

variable {p q : Vec I → ℕ} {a b : Vec I → ℤ}
theorem var (i : I) : NatForm (fun v => v i) :=
  fun _ _ h => by obtain ⟨r,e⟩ := h i; exact ⟨r,e⟩
theorem num (k : ℕ) : NatForm (I:=I) (fun _ => k) := by
  intro n u h
  exact ⟨times [none] k,fun v => by rw [times_len];simp [len,cost]⟩
theorem NatForm.add (hp : NatForm p) (hq : NatForm q) : NatForm (fun v => p v+q v) := by
  intro n u h
  obtain ⟨i,hi⟩ := hp h
  obtain ⟨j,hj⟩ := hq h
  dsimp only at hi hj
  exact ⟨i++j,fun v => by dsimp only;rw [hi,hj];simp [len]⟩
theorem NatForm.scale (hp : NatForm p) (k : ℕ) : NatForm (fun v => k*p v) := by
  intro n u h
  obtain ⟨i,hi⟩ := hp h
  dsimp only at hi
  exact ⟨times i k,fun v => by dsimp only;rw [hi,times_len]⟩
theorem NatForm.int (hp : NatForm p) : Signed (fun v => p v) :=
  ⟨p,_,hp,num 0,by simp⟩
theorem Signed.add (ha : Signed a) (hb : Signed b) : Signed (fun v => a v+b v) := by
  obtain ⟨i,j,hi,hj,h⟩ := ha
  obtain ⟨k,l,hk,hl,g⟩ := hb
  exact ⟨_,_,hi.add hk,hj.add hl,fun v => by dsimp only;rw [h,g];push_cast;ring⟩
theorem Signed.neg (ha : Signed a) : Signed (fun v => -a v) := by
  obtain ⟨i,j,hi,hj,h⟩ := ha
  exact ⟨_,_,hj,hi,fun v => by dsimp only;rw [h];ring⟩
theorem Signed.sub (ha : Signed a) (hb : Signed b) : Signed (fun v => a v-b v) :=
  ha.add hb.neg

inductive Plain : (Vec I → ℝ) → Prop
  | zero : Plain (fun _ => 0)
  | power {a : Vec I → ℤ} : Signed a → Plain (fun v => beta^(a v))
  | neg {f} : Plain f → Plain (fun v => -f v)
  | add {f g} : Plain f → Plain g → Plain (fun v => f v+g v)

inductive Calc : (Vec I → ℝ) → Prop
  | atom {a : Vec I → ℤ} (b : Bool) : Signed a →
    Calc (fun v => (Signals.coeff b (a v):ℝ)*beta^(a v))
  | neg {f} : Calc f → Calc (fun v => -f v)
  | add {f g} : Calc f → Calc g → Calc (fun v => f v+g v)

variable {f g : Vec I → ℝ}
theorem power (hp : NatForm p) : Plain (fun v => beta^(p v)) := by
  simpa only [zpow_natCast] using Plain.power hp.int
theorem weighted (ha : Signed a) : Calc (fun v => (a v:ℝ)*beta^(a v)) := Calc.atom true ha
theorem weight (hp : NatForm p) : Calc (fun v => (p v:ℝ)*beta^(p v)) := by
  simpa only [zpow_natCast,Int.cast_natCast] using weighted hp.int
theorem unit : Plain (I:=I) (fun _ => 1) := by simpa using power (I:=I) (num 0)
theorem Plain.toCalc (hf : Plain f) : Calc f := by
  induction hf with
  | zero =>
    have h : Calc (I:=I) (fun _ => 1) := by simpa [Signals.coeff] using Calc.atom false (I:=I) (num 0).int
    simpa using h.add h.neg
  | power h => simpa [Signals.coeff] using Calc.atom false h
  | neg _ ih => exact ih.neg
  | add _ _ h g => exact h.add g
theorem Plain.sub (hf : Plain f) (hg : Plain g) : Plain (fun v => f v-g v) := hf.add hg.neg
theorem Calc.sub (hf : Calc f) (hg : Calc g) : Calc (fun v => f v-g v) := hf.add hg.neg
theorem Plain.shift (hf : Plain f) (ha : Signed a) : Plain (fun v => f v*beta^(a v)) := by
  induction hf with
  | zero => simp [Plain.zero]
  | power h => simpa only [zpow_add₀ beta0.ne'] using Plain.power (h.add ha)
  | neg _ ih => simp only [neg_mul];exact ih.neg
  | add _ _ h g => simp only [add_mul];exact h.add g
theorem Plain.mul (hf : Plain f) (hg : Plain g) : Plain (fun v => f v*g v) := by
  induction hg with
  | zero => simp [Plain.zero]
  | power h => exact hf.shift h
  | neg _ ih => simp only [mul_neg];exact ih.neg
  | add _ _ h g => simp only [mul_add];exact h.add g
theorem Plain.pow (hf : Plain f) (n : ℕ) : Plain (fun v => f v^n) := by
  induction n with
  | zero => simpa using (unit (I:=I))
  | succ n ih => simp only [pow_succ];exact ih.mul hf
theorem natural (k : ℕ) : Plain (I:=I) (fun _ => (k:ℝ)) := by
  induction k with
  | zero => simpa using (Plain.zero (I:=I))
  | succ k ih => simpa using ih.add unit
theorem integer (k : ℤ) : Plain (I:=I) (fun _ => (k:ℝ)) := by
  cases k with
  | ofNat k => simpa using natural (I:=I) k
  | negSucc k => simpa using (natural (I:=I) (k+1)).neg

end
end Extensions.Forms
