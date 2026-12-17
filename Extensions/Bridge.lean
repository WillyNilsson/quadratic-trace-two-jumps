import Extensions.Shadow
import Mathlib.Combinatorics.Pigeonhole

/-! Composition of the exact square certificate. It starts with a finite
set of sufficiently accurate primitive returns. Its output is a predicate
on actual integer lattice points with sparse signals. The translation
into the unary first-order language is a separate proof obligation. -/
namespace Extensions.Bridge
open Extensions.Lattice Extensions.Quadratic Extensions.Amplify Extensions.Certificate
open Extensions.Shadow FixedQuery.TraceFive Finset
noncomputable section

def base (l k : ℕ) : ℝ := beta^k-beta^l

/-- Input to amplification, including the precision needed for rounding.
A different return and residue ring may be used for each modulus. -/
def Return (τ : ℕ → ℝ) (x q : ℕ) : Prop :=
  Big q ∧ x^2 ≤ q ∧ τ q ≤ 1 ∧ ∃ (l k : ℕ) (M : Plane),
    l < k ∧ Seed q M ∧ loss q * ‖base l k • v - M‖ < τ q

/-- Direct mathematical specification. There is no seed, residue ring
or arithmetic-square conclusion in the definition of this test. -/
def Reading (τ : ℕ → ℝ) (p q t : ℕ) : Prop :=
  Big q ∧ p ≤ 16*q^2 ∧ t ≤ 16*q^2 ∧
  ∃ (l k : ℕ) (f g : Fin 22 → Fin q) (U z : Plane),
    l < k ∧ signal q (base l k) f g ≠ 0 ∧ U ∈ grid ∧
    ‖signal q (base l k) f g • v - U‖ < τ q ∧
    Lift q U z ∧ ‖z‖ * (q:ℝ)^11 < 2 ∧ tests A grid U coeff 22 p q t

/-- Fixed offsets inside a block of length 1000, with shared intercepts.
Only this exact certificate is addressed, before translation to syntax. -/
def Accept (τ : ℕ → ℝ) (x b : ℕ) : Prop :=
  ∃ i j k : ℕ, i < 1000 ∧ j < 1000 ∧ k < 1000 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ p y t : ℕ,
    Reading τ (p+i*x) (y+i) (t+i*b) ∧ Reading τ (p+j*x) (y+j) (t+j*b) ∧
    Reading τ (p+k*x) (y+k) (t+k*b)

theorem one_reading {τ : ℕ → ℝ} {p q t : ℕ} (h : Reading τ p q t) :
    p^2=q*t := by
  obtain ⟨hb,hp,ht,_,_,_,_,U,z,_,_,hU,_,hz,_,he⟩ := h
  exact Certificate.sound ⟨hb,hp,ht,U,z,hU,hz,he⟩

/-- Unconditional soundness, including for fake or absent returns. -/
theorem sound {τ : ℕ → ℝ} {x b : ℕ} (h : Accept τ x b) : x^2=b := by
  obtain ⟨i,j,k,_,_,_,hij,hik,hjk,p,y,t,hi,hj,hk⟩ := h
  have H := Period.interpolate p t y x b i j k
    (by exact_mod_cast hij) (by exact_mod_cast hik) (by exact_mod_cast hjk)
    (by exact_mod_cast one_reading hi) (by exact_mod_cast one_reading hj)
    (by exact_mod_cast one_reading hk)
  exact_mod_cast H

theorem read_return {τ : ℕ → ℝ} {x q : ℕ} (h : Return τ x q) :
    Reading τ (q*x) q (q*x^2) := by
  obtain ⟨hb,hx,ht,l,k,M,hl,hs,hsmall⟩ := h
  obtain ⟨f,g,hn,U,z,hU,hu,hz,hbound,he⟩ :=
    amplify_return q x hb M hs (base l k) (τ q) hsmall ht
  have hx' : x ≤ q := by nlinarith
  exact ⟨hb,by nlinarith,by nlinarith,l,k,f,g,U,z,hl,hn,hU,hu,hz,hbound,he⟩

theorem select_block (Q : ℕ) (S : Finset ℕ) (size : 1000 ≤ Q)
    (many : Q ≤ 100*S.card) (bounded : ∀ q ∈ S, q ≤ Q) :
    ∃ y i j k : ℕ, i < 1000 ∧ j < 1000 ∧ k < 1000 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      y+i ∈ S ∧ y+j ∈ S ∧ y+k ∈ S := by
  let bins := range (Q/1000+1)
  have inside (q : ℕ) (h : q ∈ S) : q/1000 ∈ bins := by
    have := bounded q h
    exact mem_range.mpr (by omega)
  have count : bins.card * 2 < S.card := by
    rw [show bins = range _ from rfl,card_range]
    omega
  obtain ⟨b,_,h⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun q : ℕ => q/1000) inside count
  obtain ⟨i,j,k,hi,hj,hk,ne,ne',ne''⟩ := two_lt_card_iff.mp h
  simp only [mem_filter] at hi hj hk
  refine ⟨b*1000,i%1000,j%1000,k%1000,by omega,by omega,by omega,
    by omega,by omega,by omega,?_,?_,?_⟩
  · rw [show b*1000+i%1000=i by omega]; exact hi.1
  · rw [show b*1000+j%1000=j by omega]; exact hj.1
  · rw [show b*1000+k%1000=k by omega]; exact hk.1

/-- The finite density conclusion of Rigidity, in the explicit form needed
for the gate, suffices. No three chosen nearby moduli are assumed. -/
theorem certificate_iff (τ : ℕ → ℝ) (x b Q : ℕ) (S : Finset ℕ)
    (size : 1000 ≤ Q) (many : Q ≤ 100*S.card) (bounded : ∀ q ∈ S, q ≤ Q)
    (supply : ∀ q ∈ S, Return τ x q) :
    Accept τ x b ↔ x^2=b := by
  refine ⟨sound,?_⟩
  rintro rfl
  obtain ⟨y,i,j,k,hi,hj,hk,hij,hik,hjk,si,sj,sk⟩ := select_block Q S size many bounded
  have get (r : ℕ) (hr : y+r ∈ S) :
      Reading τ (y*x+r*x) (y+r) (y*x^2+r*x^2) := by
    rw [← add_mul, ← add_mul]
    exact read_return (supply _ hr)
  exact ⟨i,j,k,hi,hj,hk,hij,hik,hjk,y*x,y,y*x^2,get i si,get j sj,get k sk⟩

end
end Extensions.Bridge
