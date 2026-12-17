import Extensions.Incidence
import Extensions.Log
import Mathlib.Tactic.LinearCombination

/-! Period §§3,5. Work *in* the quotient by the annihilator of the
tested residue. No inversion of a possible zero divisor. The inputs
to the quadratic test include the two scaled formal-log identities. -/
namespace Extensions.Period

variable {R : Type} [CommRing R]

/-- On the annihilator of C+dV the powers of C act like powers of -dV. -/
theorem clear_once (x d C V : R) (e : ℕ)
    (hx : x * (C + d*V) = 0) (hd : x * d^e = 0) :
    x * C^e = 0 := by
  have move (n : ℕ) : x * C^n = x * (d*(-V))^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mul_assoc, ih, pow_succ]
      linear_combination (d*(-V))^n * hx
  rw [move, mul_pow, ← mul_assoc, hd, zero_mul]

/-- From the two identities for the truncated logarithms and the
quadratic congruence, deduce the cleared square test. The result holds
even in rings of positive characteristic and with nilpotents. -/
theorem square_test (p q t d C V Lp Lt : R) (e : ℕ)
    (nil : d^(e+2) = 0)
    (hp : q * Lp = p * (d*(C+d*V)))
    (ht : q * Lt = t * (d*(C+d*V)))
    (test : Lp^2 = (d*(C+d*V))*Lt) :
    (p^2-q*t) * d^2 * C^(2*e) = 0 := by
  let x := (p^2-q*t)*d^2
  have annih : x * d^e = 0 := by
    dsimp [x]
    rw [mul_assoc, ← pow_add, Nat.add_comm, nil, mul_zero]
  have h : x * (C+d*V) * (C+d*V) = 0 := by
    dsimp [x]
    linear_combination
      q^2 * test - (q * Lp + p * (d*(C+d*V))) * hp + (q * (d*(C+d*V))) * ht
  have h₁ := clear_once (x * (C+d*V)) d C V e h (by
    rw [mul_right_comm, annih, zero_mul])
  have h₂ := clear_once (x * C^e) d C V e (by rw [mul_right_comm]; exact h₁)
    (by rw [mul_right_comm, annih, zero_mul])
  rw [two_mul, pow_add, ← mul_assoc]
  exact h₂

/-- A single truncated logarithm law implies both identities, by applying
it to the two factorizations of the exponent product. -/
theorem log_pair (L : R → R) (u : R) (p q : ℕ)
    (hp : L (((u^p)^q)-1) = q * L (u^p-1))
    (hq : L (((u^q)^p)-1) = p * L (u^q-1)) :
    (q : R) * L (u^p-1) = (p : R) * L (u^q-1) := by
  rw [← hp, ← hq, ← pow_mul, ← pow_mul, Nat.mul_comm p q]

open Polynomial
noncomputable section

def value (L : ℤ[X]) (x : R) : R := eval₂ (Int.castRingHom R) x L

theorem leading (a : ℕ → ℤ) (e : ℕ) (x : R) :
    ∃ V : R, value (Log.series a (e+1)) x = x*((a 0 : R)+x*V) := by
  induction e with
  | zero =>
    refine ⟨0, ?_⟩
    simp only [Log.series, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    rw [value, eval₂_mul, eval₂_C, eval₂_X]
    simp [mul_comm]
  | succ e ih =>
    obtain ⟨V,h⟩ := ih
    refine ⟨V+(a (e+1) : R)*x^e, ?_⟩
    have split : Log.series a (e+1+1) =
        Log.series a (e+1) + C (a (e+1)) * X^(e+1+1) := by
      unfold Log.series
      rw [Finset.sum_range_succ]
    unfold value at *
    rw [split,eval₂_add,h,eval₂_mul,eval₂_pow,eval₂_X,eval₂_C]
    simp only [Int.coe_castRingHom, pow_succ]
    ring

/-- Entire logarithm implication inside the quotient ring, with m=e+2.
The three nilpotence hypotheses are among the degree-m monomial tests.
Coefficients are specified without division in R. -/
theorem logarithm_implication (a : ℕ → ℤ) (c : ℤ) (p q t e : ℕ) (u : R)
    (coef : ∀ i < e+1, a i * ((i : ℤ)+1) = c * (-1)^i)
    (np : (u^p-1)^(e+2)=0) (nq : (u^q-1)^(e+2)=0)
    (nt : (u^t-1)^(e+2)=0)
    (test : (value (Log.series a (e+1)) (u^p-1))^2 =
        value (Log.series a (e+1)) (u^q-1) * value (Log.series a (e+1)) (u^t-1)) :
    ((p : R)^2-(q : R)*t) * (u^q-1)^2 * (c : R)^(2*e) = 0 := by
  let L := Log.series a (e+1)
  have law (j n : ℕ) (nil : (u^j-1)^(e+2)=0) :
      value L ((u^j)^n-1) = (n : R) * value L (u^j-1) := by
    have hs := Log.specialize L c (e+1) n (Log.series_zero a (e+1))
      (Log.series_derivative a (e+1) c coef) (u^j-1) nil
    rw [add_sub_cancel] at hs
    exact hs
  have hp := log_pair (value L) u p q (law p q np) (law q p nq)
  have ht := log_pair (value L) u t q (law t q nt) (law q t nq)
  obtain ⟨V,hv⟩ := leading a e (u^q-1)
  have hc : a 0 = c := by simpa using coef 0 (Nat.zero_lt_succ e)
  rw [hc] at hv
  change value L (u^q-1) = _ at hv
  rw [hv] at hp ht
  change (value L (u^p-1))^2 = value L (u^q-1) * value L (u^t-1) at test
  rw [hv] at test
  exact square_test (p : R) q t (u^q-1) (c : R) V _ _ e nq hp ht test

end

/-- External integer order bound after evaluating the quotient relation.
Both signed sides are allowed. -/
theorem force_square (p q t a order : ℤ)
    (ha : 0 < a) (divides : order ∣ a * (p^2 - q*t))
    (small : |a * (p^2 - q*t)| < order) : p^2 = q*t := by
  have h : a * (p^2 - q*t) = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := divides
    have hk0 : k ≠ 0 := by intro he; rw [he, mul_zero] at hk; contradiction
    have hk1 : 1 ≤ |k| := by have := abs_pos.mpr hk0; omega
    rw [hk, abs_mul] at small
    have hpos : 0 < order := lt_of_le_of_lt (by positivity) small
    have hle := mul_le_mul_of_nonneg_left hk1 (abs_nonneg order)
    rw [abs_of_pos hpos, mul_one] at hle
    rw [abs_of_pos hpos] at small
    exact (not_lt_of_ge hle) small
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ha.ne')

/-- Subtracting three square tests eliminates the auxiliary variables.
Only their pairwise distinct offsets matter. -/
theorem interpolate (p t y x b i j k : ℤ)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (p+i*x)^2=(y+i)*(t+i*b))
    (hj : (p+j*x)^2=(y+j)*(t+j*b))
    (hk : (p+k*x)^2=(y+k)*(t+k*b)) :
    x^2=b := by
  have h : ((i-j)*(i-k)*(j-k))*(x^2-b)=0 := by
    linear_combination (j-k)*hi - (i-k)*hj + (i-j)*hk
  have ne := mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hij)
    (sub_ne_zero.mpr hik)) (sub_ne_zero.mpr hjk)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ne)

end Extensions.Period
