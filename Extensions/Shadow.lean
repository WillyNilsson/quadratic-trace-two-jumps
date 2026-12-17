import Extensions.Representatives
import Extensions.Sparse
import Extensions.TraceUpper

/-! Period §5. Turn a primitive return into a sparse scalar on the actual
expanding line and control its rounding error. -/
namespace Extensions.Shadow
open Extensions.Lattice Extensions.Amplify Extensions.Quadratic Extensions.Certificate
open FixedQuery.TraceFive Polynomial
noncomputable section

def v : Plane := (1,beta)

theorem eigen : A v = beta • v := by
  have hb : beta^2+5=5*beta := by
    unfold beta
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]
  ext <;> simp [A,v]; nlinarith

private theorem powers (n : ℕ) (r : ℝ) :
    (A^n) (r • v) = (beta^n*r) • v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A,Module.End.mul_apply,ih,map_smul,eigen,smul_smul]
    congr 1
    ring

private theorem norm_A (x : Plane) : ‖A x‖ ≤ 10*‖x‖ := by
  have ha := norm_fst_le x
  have hb := norm_snd_le x
  rw [Real.norm_eq_abs,abs_le] at ha hb
  rw [Prod.norm_def (A x), max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  change |x.2| ≤ _ ∧ |-5*x.1+5*x.2| ≤ _
  rw [abs_le,abs_le]
  constructor <;> constructor <;> linarith

theorem norm_pow (n : ℕ) (x : Plane) : ‖(A^n) x‖ ≤ 10^n*‖x‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A,Module.End.mul_apply, pow_succ' (10:ℝ),mul_assoc]
    exact (norm_A _).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

def factor (q : ℕ) : ℝ := 10^q + 1

theorem norm_D (q : ℕ) (x : Plane) : ‖D q x‖ ≤ factor q * ‖x‖ := by
  rw [D, LinearMap.sub_apply,Module.End.one_apply,factor,add_mul,one_mul]
  exact (norm_sub_le _ _).trans (add_le_add_left (norm_pow q x) _)

def scalar (q : ℕ) : (n : ℕ) → (Fin n → Fin q) → ℝ
  | 0, _ => 0
  | n+1, f => beta^(f 0).val + (beta^q-1)*scalar q n (Fin.tail f)

theorem acts (q n : ℕ) (r : ℝ) (f : Fin n → Fin q) :
    word q (r • v) n f = (scalar q n f * r) • v := by
  induction n with
  | zero => simp [word,scalar]
  | succ n ih =>
    rw [word, scalar, D, LinearMap.sub_apply,Module.End.one_apply,
        ih,powers,powers, ← sub_smul, ← add_smul]
    congr 1
    ring

private theorem word_sub (q n : ℕ) (x y : Plane) (f : Fin n → Fin q) :
    word q (x-y) n f = word q x n f - word q y n f := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word, word, word, map_sub, ih, map_sub]
    abel

theorem word_bound (q n : ℕ) (x : Plane) (f : Fin n → Fin q) :
    ‖word q x n f‖ ≤ ((2 * factor q)^n - 1) * ‖x‖ := by
  have h : 1 ≤ factor q := by unfold factor; simp
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [word]
    have hn : (10 : ℝ)^(f 0).val ≤ factor q :=
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (f 0).isLt.le).trans
        (by unfold factor; linarith)
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_pow _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
      ((norm_D _ _).trans (mul_le_mul_of_nonneg_left (ih _) (by linarith)))).trans ?_)
    rw [← mul_assoc, ← add_mul, pow_succ]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg x)
    have hpow : 1 ≤ (2 * factor q)^n := one_le_pow₀ (by linarith)
    nlinarith

def signal (q : ℕ) (H : ℝ) (f g : Fin 22 → Fin q) :=
  (scalar q 22 f - scalar q 22 g)*H

def loss (q : ℕ) : ℝ := 2*((2 * factor q)^22 - 1)

theorem error (q : ℕ) (H : ℝ) (M : Plane) (f g : Fin 22 → Fin q) :
    ‖signal q H f g • v - (word q M 22 f - word q M 22 g)‖ ≤
      loss q * ‖H • v - M‖ := by
  have he : signal q H f g • v - (word q M 22 f - word q M 22 g) =
      word q (H • v - M) 22 f - word q (H • v - M) 22 g := by
    rw [word_sub, word_sub, acts, acts, signal,sub_mul,sub_smul]
    abel
  rw [he]
  refine (norm_sub_le _ _).trans ((add_le_add (word_bound q 22 _ f) (word_bound q 22 _ g)).trans ?_)
  rw [loss]
  apply le_of_eq
  ring

/-- A seed at distance < τ/loss gives a nonzero signed scalar made of two
digit words. The resulting integer vector is close to the eigenline, passes
the exact logarithm tests and has a nonzero lift in the q^-11 window. -/
theorem amplify_return (q x : ℕ) (h : Big q) (M : Plane) (hs : Seed q M)
    (H τ : ℝ) (tiny : loss q * ‖H • v - M‖ < τ) (small : τ ≤ 1) :
    ∃ f g : Fin 22 → Fin q, signal q H f g ≠ 0 ∧
      ∃ U z : Plane, U ∈ grid ∧ ‖signal q H f g • v - U‖ < τ ∧
      Lift q U z ∧ ‖z‖ * (q:ℝ)^11 < 2 ∧ tests A grid U coeff 22 (q*x) q (q*x^2) := by
  obtain ⟨f,g,hfg,z,hU,hz,hbound,he⟩ := produce q x h M hs
  have close := lt_of_le_of_lt (error q H M f g) tiny
  refine ⟨f,g,?_,_,z,hU,close,hz,hbound,he⟩
  intro hzero
  rw [hzero,zero_smul,zero_sub,norm_neg] at close
  have hu := discrete _ hU (close.trans_le small)
  obtain ⟨hm,R,inst,u,hr,hu',hunit,hv⟩ := hs
  exact hfg (unique_word (by have := h.1; omega) M hm
    (orbit q u hr hu' hunit M hm hv) 22 f g 0 grid.zero_mem (by rw [hu,map_zero]))

end
end Extensions.Shadow
