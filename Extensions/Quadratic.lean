import Extensions.Lattice
import Mathlib.Analysis.Real.Sqrt

/-! A concrete lattice version of Period §3 for (X²−5X+5)².
The ambient norm is the sup norm on pairs. -/
namespace Extensions.Quadratic
open Polynomial Extensions.Lattice
noncomputable section

abbrev Plane := ℝ × ℝ

def A : Module.End ℝ Plane where
  toFun x := (x.2, -5*x.1 + 5*x.2)
  map_add' x y := by ext <;> simp; ring
  map_smul' c x := by ext <;> simp; ring

def grid : AddSubgroup Plane where
  carrier := {x | ∃ i j : ℤ, x = ((i : ℝ), (j : ℝ))}
  zero_mem' := ⟨0,0,by ext <;> simp⟩
  add_mem' := by
    rintro _ _ ⟨i,j,rfl⟩ ⟨k,l,rfl⟩
    exact ⟨i+k,j+l,by ext <;> simp⟩
  neg_mem' := by
    rintro _ ⟨i,j,rfl⟩
    exact ⟨-i,-j,by ext <;> simp⟩

theorem integral : ∀ v ∈ grid, A v ∈ grid := by
  rintro _ ⟨i,j,rfl⟩
  exact ⟨j,-5*i+5*j,by simp [A]⟩

theorem discrete (v : Plane) (hv : v ∈ grid) (hn : ‖v‖ < 1) : v=0 := by
  obtain ⟨i,j,rfl⟩ := hv
  rw [Prod.norm_def, max_lt_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hn
  change |(i : ℝ)| < 1 ∧ |(j : ℝ)| < 1 at hn
  have hi : |i| < 1 := by exact_mod_cast hn.1
  have hj : |j| < 1 := by exact_mod_cast hn.2
  rw [abs_lt] at hi hj
  rw [show i=0 by omega, show j=0 by omega]
  simp

private theorem left (b : ℝ) (hb : b^2+5=5*b) (x : Plane) (q : ℕ) :
    ((A^q) x).2 - b*((A^q) x).1 = (5-b)^q * (x.2-b*x.1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ' A, Module.End.mul_apply,pow_succ' (5-b),mul_assoc, ← ih]
    change -5*((A^q) x).1 + 5*((A^q) x).2 - b*((A^q) x).2 = _
    linear_combination -((A^q) x).1 * hb

private theorem no_fix (b : ℝ) (hb : b^2+5=5*b) (hl : 1 < 5-b)
    (x : Plane) (q : ℕ) (hq : 0 < q) (hx : (A^q) x=x) : x.2-b*x.1=0 := by
  have he := left b hb x q
  rw [hx] at he
  have hn := one_lt_pow₀ hl hq.ne'
  exact (mul_eq_zero.mp (show ((5-b)^q-1)*(x.2-b*x.1)=0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr hn.ne')

theorem nonsingular (q : ℕ) (hq : 0 < q) : Function.Injective (aeval A (gap q)) := by
  rw [gap,map_sub,map_pow,aeval_X,map_one]
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [LinearMap.sub_apply,Module.End.one_apply,sub_eq_zero] at hx
  have hs := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have hp := Real.sqrt_pos.2 (show (0:ℝ) < 5 by norm_num)
  have hlt : Real.sqrt 5 < 3 := by nlinarith
  have h₁ := no_fix ((5+Real.sqrt 5)/2) (by nlinarith) (by linarith) x q hq hx
  have h₂ := no_fix ((5-Real.sqrt 5)/2) (by nlinarith) (by linarith) x q hq hx
  have h : Real.sqrt 5 * x.1 = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left hp.ne'
  have hy : x.2=0 := by rw [hz] at h₁; simpa using h₁
  exact Prod.ext hz hy

def scale : ℤ := 5354228880
def coeff (i : ℕ) : ℤ := scale / ((i : ℤ)+1) * (-1)^i

theorem coefficients : coeffOK coeff 22 scale := by
  have h : ∀ i : Fin 23, coeff i * ((i.val : ℤ)+1) = scale * (-1)^i.val := by decide
  exact fun i hi => h ⟨i,hi⟩

/-- An actual lift of a small nonzero point modulo the integer grid. -/
def Lift (q : ℕ) (M z : Plane) : Prop :=
  z ≠ 0 ∧ ‖z‖ * (q : ℝ)^8 < 2 ∧
  ∃ w ∈ grid, aeval A (gap q ^ 22) (z+w) = M

theorem lifted_multiple (q : ℕ) (hq : 0 < q) (M z : Plane)
    (hz : Lift q M z) (r : ℤ)
    (h : ∃ v ∈ grid, r • M = aeval A (gap q ^ 22) v) :
    r • z ∈ grid := by
  obtain ⟨_,_,w,hw,hM⟩ := hz
  obtain ⟨v,hv,hv'⟩ := h
  rw [← hM, ← map_zsmul] at hv'
  have inj : Function.Injective (aeval A (gap q ^ 22)) := by
    rw [map_pow, show ⇑((aeval A (gap q))^22) = (⇑(aeval A (gap q)))^[22] from
        funext (Module.End.pow_apply _ _)]
    exact (nonsingular q hq).iterate 22
  have he := inj hv'
  rw [smul_add] at he
  rw [eq_sub_of_add_eq he]
  exact grid.sub_mem hv (grid.zsmul_mem hw r)


private theorem size (p q t : ℕ) (hq : 0 < q)
    (hp : p ≤ 16*q^2) (ht : t ≤ 16*q^2) :
    |(p : ℝ)^2-q*t| ≤ 272*(q : ℝ)^4 := by
  have hp' : (p : ℝ) ≤ 16*(q : ℝ)^2 := by exact_mod_cast hp
  have ht' : (t : ℝ) ≤ 16*(q : ℝ)^2 := by exact_mod_cast ht
  have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg p) hp' 2
  have h₂ := mul_le_mul_of_nonneg_left ht' (Nat.cast_nonneg (α := ℝ) q)
  have h₃ := mul_le_mul_of_nonneg_left hq' (show 0 ≤ (q : ℝ)^3 by positivity)
  have h₄ : 0 ≤ (q : ℝ)*t := by positivity
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (p : ℝ)]

/-- Concrete soundness. Only the exact lattice tests, numerical bounds,
and existence of the small nonzero lift are premises. No quotient identities,
torsion order, or eigenvector hypotheses are supplied by the caller. -/
theorem one_modulus (M z : Plane) (p q t : ℕ) (hM : M ∈ grid) (hq : 0 < q)
    (hp : p ≤ 16*q^2) (ht : t ≤ 16*q^2)
    (large : 544 * (scale : ℝ)^44 < (q : ℝ)^4)
    (hz : Lift q M z) (data : tests A grid M coeff 22 p q t) :
    p^2 = q*t := by
  let k : ℤ := ((p : ℤ)^2-q*t)*scale^44
  have hk : k • z ∈ grid := lifted_multiple q hq M z hz k
    (cleared A grid integral M hM coeff scale 22 p q t coefficients (nonsingular q hq) data)
  have hc : 0 < (scale : ℝ) := by unfold scale; norm_num
  have normk : ‖k‖ * 2 < (q : ℝ)^8 := by
    rw [← Int.norm_cast_real]
    simp only [k,Real.norm_eq_abs,Int.cast_mul,Int.cast_sub,Int.cast_pow,
      Int.cast_natCast,abs_mul,abs_pow,abs_of_pos hc]
    have h := size p q t hq hp ht
    calc
      _ ≤ 272*(q : ℝ)^4 * (scale : ℝ)^44 * 2 := by gcongr
      _ = 544 * (scale : ℝ)^44 * (q : ℝ)^4 := by ring
      _ < (q : ℝ)^4 * (q : ℝ)^4 := by gcongr
      _ = _ := by ring
  have small : ‖k • z‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ (show (0:ℝ) ≤ (q:ℝ)^8 by positivity)
    rw [one_mul, norm_smul, mul_assoc]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz.2.1.le (norm_nonneg k)) normk
  have hk0 := (smul_eq_zero.mp (discrete _ hk small)).resolve_right hz.1
  have hz0 : scale^44 ≠ 0 := by apply pow_ne_zero; unfold scale; decide
  have he := sub_eq_zero.mp ((mul_eq_zero.mp hk0).resolve_right hz0)
  exact_mod_cast he

/-- At the intended parameter pairs every integral M passes the three
exact congruences, independently of its lift. -/
theorem genuine (M : Plane) (hM : M ∈ grid) (q x : ℕ) :
    tests A grid M coeff 22 (q*x) q (q*x^2) :=
  tests_of_square A grid integral M hM coeff scale 22 q x coefficients

end
end Extensions.Quadratic
