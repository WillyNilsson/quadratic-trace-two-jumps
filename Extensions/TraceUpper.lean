import Extensions.TraceFive
import Extensions.TraceCode
import Extensions.Guard
import Mathlib.Analysis.Real.Sqrt

namespace FixedQuery.TraceFive

noncomputable def beta : ℝ := (5 + Real.sqrt 5)/2
noncomputable def gamma : ℝ := (5 - Real.sqrt 5)/2

private theorem root_beta : beta^2+5=5*beta := by
  unfold beta
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private theorem root_gamma : gamma^2+5=5*gamma := by
  unfold gamma
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)]

private theorem root_step (z : ℝ) (hz : z^2+5=5*z) (k : ℕ) :
    z^(k+2)+5*z^k = 5*z^(k+1) := by
  rw [pow_add, pow_succ]
  linear_combination z^k * hz

theorem trace_formula (n : ℕ) : (tr n : ℝ) = beta^n + gamma^n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [trace_initial.1]; norm_num
  | one => rw [trace_initial.2]; unfold beta gamma; norm_num; ring
  | more n h0 h1 =>
    have h : (tr (n+2) : ℝ) + 5*tr n = 5*tr (n+1) := by exact_mod_cast trace_rec n
    rw [h0,h1] at h
    linarith [root_step beta root_beta n,root_step gamma root_gamma n]

/-- The actual membership relation in the coded atomic language. -/
theorem range_iff (y : ℕ) : TraceCode.member sequence y ↔
    ∃ n : ℕ, (y : ℝ) = (n : ℝ)*(beta^n + gamma^n) := by
  change (∃ n : ℕ, y = n*tr n) ↔ _
  apply exists_congr
  intro n
  rw [← trace_formula n]
  norm_cast

/-- All syntactic depths. The oracle decides if a coded program has
infinitely many halting inputs. The output programs are ordinary. -/
theorem compiler_upper :
    Jump.Compiles {Jump.infOracle} (TraceCode.sat sequence) :=
  TraceCode.upper sequence cut (.oracle _ (Set.mem_singleton _))

theorem truth_upper :
    Nat.RecursiveIn {Jump.infOracle} (TraceCode.truth sequence) :=
  TraceCode.truth_upper sequence cut _ (.oracle _ (Set.mem_singleton _))

end FixedQuery.TraceFive
