import Extensions.Guard
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Period §§3–5. The period operators are polynomials in a single endomorphism.
Use the commutative polynomial ring even when the endomorphism ring is
noncommutative. The quotient below is constructed, not an extra input. -/
namespace Extensions.Lattice
open Polynomial
noncomputable section

def gap (j : ℕ) : ℤ[X] := X^j - 1

def defect (a : ℕ → ℤ) (e p q t : ℕ) : ℤ[X] :=
  let L := Log.series a (e+1)
  Period.value L (gap p) ^ 2 - Period.value L (gap q) * Period.value L (gap t)

def coeffOK (a : ℕ → ℤ) (e : ℕ) (c : ℤ) : Prop :=
  ∀ i < e+1, a i * ((i : ℤ)+1) = c * (-1)^i

theorem map_value {R : Type} [CommRing R] (f : ℤ[X] →+* R)
    (L P : ℤ[X]) : f (Period.value L P) = Period.value L (f P) := by
  unfold Period.value
  rw [Polynomial.hom_eval₂]
  have h : f.comp (Int.castRingHom ℤ[X]) = Int.castRingHom R := by
    ext z
    simp
  rw [h]

theorem quotient_test (I : Ideal ℤ[X]) (a : ℕ → ℤ) (c : ℤ) (e p q t : ℕ)
    (ha : coeffOK a e c)
    (hp : gap p ^ (e+2) ∈ I) (hq : gap q ^ (e+2) ∈ I)
    (ht : gap t ^ (e+2) ∈ I) (hl : defect a e p q t ∈ I) :
    gap q ^ 2 * ((((p : ℤ)^2-q*t)*c^(2*e) : ℤ) : ℤ[X]) ∈ I := by
  let f := Ideal.Quotient.mk I
  have hh (j : ℕ) (h : gap j ^ (e+2) ∈ I) : (f X ^ j - 1)^(e+2) = 0 := by
    have H : f (gap j ^ (e+2)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    simpa only [gap, map_pow, map_sub, map_one] using H
  have test : f (defect a e p q t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hl
  simp only [defect, map_sub, map_pow, map_mul, map_value, gap, map_one,
    sub_eq_zero] at test
  have h := Period.logarithm_implication a c p q t e (f X) ha
    (hh p hp) (hh q hq) (hh t ht) test
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  rw [map_mul, map_intCast]
  simp only [gap, map_pow, map_sub, map_one, Int.cast_mul, Int.cast_sub, Int.cast_pow,
    Int.cast_natCast]
  rw [← mul_assoc, mul_comm ((f X ^ q - 1)^2)]
  exact h

variable {V : Type} [AddCommGroup V] [Module ℝ V]

/-- Every integer polynomial in an integral action preserves its lattice. -/
theorem stable (A : Module.End ℝ V) (L : AddSubgroup V)
    (pres : ∀ v ∈ L, A v ∈ L) (P : ℤ[X]) (v : V) (hv : v ∈ L) :
    aeval A P v ∈ L := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [aeval_C]
    change (a : Module.End ℝ V) v ∈ L
    simpa using L.zsmul_mem hv a
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact L.add_mem hp hq
  | monomial n a ih =>
    rw [pow_succ', ← mul_assoc, mul_comm (C a) X, mul_assoc,
        map_mul, aeval_X, Module.End.mul_apply]
    exact pres _ ih

def kernel (A : Module.End ℝ V) (L : AddSubgroup V)
    (pres : ∀ v ∈ L, A v ∈ L) (M : V) (B : ℤ[X]) : Ideal ℤ[X] where
  carrier := {P | ∃ v ∈ L, aeval A P M = aeval A B v}
  zero_mem' := ⟨0,L.zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨v,hv,he⟩ ⟨w,hw,hf⟩
    exact ⟨v+w,L.add_mem hv hw,by rw [map_add,LinearMap.add_apply,he,hf,map_add]⟩
  smul_mem' := by
    rintro a b ⟨v,hv,he⟩
    refine ⟨aeval A a v,stable A L pres a v hv,?_⟩
    rw [smul_eq_mul, map_mul, Module.End.mul_apply, he, ← Module.End.mul_apply,
      ← map_mul, mul_comm a B, map_mul, Module.End.mul_apply]

def congruent (A : Module.End ℝ V) (L : AddSubgroup V)
    (M : V) (B P : ℤ[X]) : Prop :=
  ∃ v ∈ L, aeval A P M = aeval A B v

def tests (A : Module.End ℝ V) (L : AddSubgroup V) (M : V)
    (a : ℕ → ℤ) (e p q t : ℕ) : Prop :=
  let accepts := congruent A L M (gap q ^ (e+2))
  accepts (gap p ^ (e+2)) ∧ accepts (gap t ^ (e+2)) ∧ accepts (defect a e p q t)

/-- The three nonautomatic lattice congruences imply that the explicit
integer multiple of the lifted point belongs to the original lattice. -/
theorem cleared (A : Module.End ℝ V) (L : AddSubgroup V)
    (pres : ∀ v ∈ L, A v ∈ L) (M : V) (hM : M ∈ L)
    (a : ℕ → ℤ) (c : ℤ) (e p q t : ℕ) (ha : coeffOK a e c)
    (inj : Function.Injective (aeval A (gap q)))
    (data : tests A L M a e p q t) :
    ∃ v ∈ L, (((p : ℤ)^2-q*t)*c^(2*e)) • M = aeval A (gap q ^ e) v := by
  let I := kernel A L pres M (gap q ^ (e+2))
  obtain ⟨hp,ht,hl⟩ := data
  have hq : gap q ^ (e+2) ∈ I := ⟨M,hM,rfl⟩
  obtain ⟨v,hv,h⟩ := quotient_test I a c e p q t ha hp hq ht hl
  refine ⟨v,hv,?_⟩
  rw [map_mul, Module.End.mul_apply, map_intCast, Nat.add_comm e 2,
      pow_add, map_mul, Module.End.mul_apply] at h
  have hi : Function.Injective (aeval A (gap q ^ 2)) := by
    rw [map_pow, show ⇑((aeval A (gap q))^2) = (⇑(aeval A (gap q)))^[2] from
        funext (Module.End.pow_apply _ _)]
    exact inj.iterate 2
  have cast (z : ℤ) : (z : Module.End ℝ V) M = z • M := by simp
  rw [← cast]
  exact hi h


/-- The converse holds without an order assumption. This is the data used
at p=xq, t=x²q in the completeness direction. -/
theorem tests_of_square (A : Module.End ℝ V) (L : AddSubgroup V)
    (pres : ∀ v ∈ L, A v ∈ L) (M : V) (hM : M ∈ L)
    (a : ℕ → ℤ) (c : ℤ) (e q x : ℕ) (ha : coeffOK a e c) :
    tests A L M a e (q*x) q (q*x^2) := by
  let I := kernel A L pres M (gap q ^ (e+2))
  let f := Ideal.Quotient.mk I
  have hq : gap q ^ (e+2) ∈ I := ⟨M,hM,rfl⟩
  have nil : (f X ^ q - 1)^(e+2) = 0 := by
    have H : f (gap q ^ (e+2)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hq
    simpa only [gap, map_pow, map_sub, map_one] using H
  have vanish (n : ℕ) : gap (q*n) ^ (e+2) ∈ I := by
    have dvd : f X ^ q - 1 ∣ (f X ^ q)^n - 1 := by
      simpa using sub_dvd_pow_sub_pow (f X ^ q) 1 n
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change f _ = 0
    simp only [gap, map_pow, map_sub, map_one, pow_mul (f X) q n]
    have dd := pow_dvd_pow_of_dvd dvd (e+2)
    rw [nil,zero_dvd_iff] at dd
    exact dd
  refine ⟨vanish x,vanish (x^2),?_⟩
  change defect a e (q*x) q (q*x^2) ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change f _ = 0
  let F := Log.series a (e+1)
  have law (n : ℕ) : Period.value F ((f X)^(q*n)-1) =
      (n : ℤ[X] ⧸ I) * Period.value F (f X ^ q-1) := by
    have hs := Log.specialize F c (e+1) n (Log.series_zero a (e+1))
      (Log.series_derivative a (e+1) c ha) (f X ^ q-1) nil
    rw [add_sub_cancel, ← pow_mul] at hs
    exact hs
  simp only [defect, map_sub, map_pow, map_mul, map_value, gap, map_one]
  unfold F at law
  rw [law x, law (x^2),Nat.cast_pow]
  ring

end
end Extensions.Lattice
