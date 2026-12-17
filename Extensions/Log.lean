import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring

/-! The truncated logarithm law in the integer polynomial ring.
We differentiate over ℤ, then specialize to an arbitrary commutative
ring, even when some of the cleared denominators become zero divisors. -/
namespace Extensions.Log
open Polynomial
noncomputable section

def series (a : ℕ → ℤ) (m : ℕ) : ℤ[X] :=
  ∑ i ∈ Finset.range m, C (a i) * X^(i+1)

theorem series_zero (a : ℕ → ℤ) (m : ℕ) :
    eval 0 (series a m) = 0 := by
  induction m with
  | zero => simp [series]
  | succ n ih =>
    unfold series at *
    rw [Finset.sum_range_succ, eval_add, ih]
    simp

theorem series_derivative (a : ℕ → ℤ) (m : ℕ) (c : ℤ)
    (coef : ∀ i < m, a i * ((i : ℤ)+1) = c * (-1)^i) :
    (1+X) * derivative (series a m) = C c * (1-(-X)^m) := by
  induction m with
  | zero => simp [series]
  | succ n ih =>
    have prev := ih (fun i hi => coef i (by omega))
    have step : derivative (C (a n) * X^(n+1)) = C c * (-X)^n := by
      rw [derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one, ← mul_assoc, ← map_mul, coef n (by omega),
          map_mul, map_pow, map_neg, map_one, neg_eq_neg_one_mul (X : ℤ[X]), mul_pow]
      ring
    have split : series a (n+1) = series a n + C (a n)*X^(n+1) := by
      simp only [series, Finset.sum_range_succ]
    rw [split, map_add, step, mul_add, prev, pow_succ (-X)]
    ring

private theorem clear_factor {p : ℤ[X]} {m : ℕ}
    (h : X^m ∣ (1+X)*p) : X^m ∣ p := by
  rw [X_pow_dvd_iff] at *
  intro i hi
  induction i with
  | zero =>
    have hh := h 0 hi
    simpa [add_mul] using hh
  | succ n ih =>
    have hh := h (n+1) hi
    rw [add_mul, one_mul, coeff_add, coeff_X_mul, ih (by omega), add_zero] at hh
    exact hh

private theorem integrate {p : ℤ[X]} {m : ℕ}
    (h : X^m ∣ derivative p) (e : eval 0 p = 0) : X^(m+1) ∣ p := by
  rw [X_pow_dvd_iff] at h ⊢
  rintro (_|n) hn
  · rw [coeff_zero_eq_eval_zero, e]
  · have hh := h n (by omega)
    rw [coeff_derivative] at hh
    exact (mul_eq_zero.mp hh).resolve_right (by positivity)

theorem log_law (L : ℤ[X]) (c : ℤ) (m n : ℕ)
    (zero : eval 0 L = 0)
    (der : (1+X) * derivative L = C c * (1-(-X)^m)) :
    X^(m+1) ∣ L.comp ((1+X)^n-1) - C (n : ℤ) * L := by
  let Y : ℤ[X] := (1+X)^n-1
  have cy : (1+Y) * (derivative L).comp Y = C c * (1-(-Y)^m) := by
    have hc := congrArg (fun p : ℤ[X] => p.comp Y) der
    simpa only [mul_comp,add_comp,one_comp,X_comp,C_comp,sub_comp,pow_comp,neg_comp] using hc
  have hy : (1+X) * derivative Y = C (n : ℤ) * (1+Y) := by
    dsimp [Y]
    cases n with
    | zero => simp
    | succ k =>
      rw [map_sub, derivative_pow, Nat.add_sub_cancel, pow_succ]
      simp only [derivative_one,derivative_X,map_add]
      ring
  have hd : (1+X) * derivative (L.comp Y - C (n : ℤ)*L) =
      C (n : ℤ) * C c * ((-X)^m-(-Y)^m) := by
    rw [map_sub, derivative_comp, derivative_C_mul, mul_sub,
        ← mul_assoc, hy, mul_assoc (C (n : ℤ)), cy,
        mul_left_comm (1+X) (C (n : ℤ)), der]
    ring
  apply integrate
  · apply clear_factor
    rw [hd]
    apply dvd_mul_of_dvd_right
    apply dvd_sub
    · exact pow_dvd_pow_of_dvd (dvd_neg.mpr (dvd_refl X)) m
    · apply pow_dvd_pow_of_dvd
      rw [dvd_neg, X_dvd_iff, coeff_zero_eq_eval_zero]
      simp [Y]
  · rw [eval_sub,eval_comp,eval_mul,zero]
    simp [zero]

theorem specialize {R : Type} [CommRing R] (L : ℤ[X]) (c : ℤ) (m n : ℕ)
    (zero : eval 0 L = 0)
    (der : (1+X) * derivative L = C c * (1-(-X)^m))
    (x : R) (nil : x^(m+1)=0) :
    eval₂ (Int.castRingHom R) ((1+x)^n-1) L =
      (n : R) * eval₂ (Int.castRingHom R) x L := by
  obtain ⟨p,hp⟩ := log_law L c m n zero der
  have ht := congrArg (fun p : ℤ[X] => eval₂ (Int.castRingHom R) x p) hp
  simp only [eval₂_sub, eval₂_comp, eval₂_mul, eval₂_C, eval₂_pow, eval₂_add,
    eval₂_X, eval₂_one, nil, zero_mul] at ht
  simpa using sub_eq_zero.mp ht

end
end Extensions.Log
