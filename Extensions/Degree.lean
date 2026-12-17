import FixedQuery.Second
import Extensions.Descent

/-! Exact degrees for the actual unary predicate, with the sequence fixed. -/
namespace FixedQuery.TraceFive

open Extensions.Descent
open scoped Classical

theorem compiler_truth (O : Set (ℕ →. ℕ)) (h : Jump.Compiles O (TraceCode.sat sequence)) :
    Nat.RecursiveIn O (TraceCode.truth sequence) := by
    obtain ⟨d,hd,ok⟩ := h
    have cv : Computable (fun y : ℕ => 1 - y) :=
      Primrec.nat_sub.to_comp.comp (Computable.const 1) Computable.id
    have run : Partrec (fun n : ℕ => ((Jump.decodeCode n).eval 0).map (fun y => 1-y)) :=
      (Nat.Partrec.Code.eval_part.comp Jump.decodeCode_computable
        (Computable.const 0)).map (cv.comp Computable.snd).to₂
    apply ((Partrec.nat_iff.mp run).recursiveIn.comp hd).of_eq
    intro z
    obtain ⟨r,hr⟩ := Part.dom_iff_mem.mp ((ok z).total 0)
    have e := (ok z).spec 0
    rw [Part.eq_some_iff.mpr hr,Part.mem_some_iff] at e
    change (Part.some (Encodable.encode (d z)) >>= fun k => ((Jump.decodeCode k).eval 0).map (fun y => 1-y)) = _
    simp [Part.eq_some_iff.mpr hr,TraceCode.truth]
    split <;> rename_i hh
    · have h' : 0 ≠ r := fun h' => e.mp h' hh
      omega
    · have h' := e.mpr hh
      omega


theorem truth_degree (O : Set (ℕ →. ℕ)) :
    Nat.RecursiveIn O (TraceCode.truth sequence) ↔ Nat.RecursiveIn O Jump.infOracle := by
  constructor
  · intro h
    obtain ⟨_,g,hg,_,ok⟩ := inf_reduces
    have q : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
      RecursiveIn.iff_nat.mp hg.to_comp.computableIn
    exact (h.comp q).of_eq (fun z => by
      change (Part.some (g z)).bind (fun i => TraceCode.truth sequence i) = _
      rw [Part.bind_some]
      by_cases hh : Runs.InfDomain (Jump.decodeCode z)
      · simp [TraceCode.truth,Jump.infOracle,hh,(ok z 0).mpr hh]
      · simp [TraceCode.truth,Jump.infOracle,hh,mt (ok z 0).mp hh])
  · exact TraceCode.truth_upper sequence cut O

theorem compiler_degree (O : Set (ℕ →. ℕ)) :
    Jump.Compiles O (TraceCode.sat sequence) ↔ Nat.RecursiveIn O Jump.infOracle :=
  ⟨fun h => (truth_degree O).mp (compiler_truth O h),TraceCode.upper sequence cut⟩

theorem truth_domains (O : Set (ℕ →. ℕ)) :
    Nat.RecursiveIn O (TraceCode.truth sequence) ↔
      ∀ g : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} g →
        Nat.RecursiveIn O (fun x => Part.some (if (g x).Dom then 0 else 1)) :=
  (truth_degree O).trans Jump.second_jump

/-- A solver may diverge or be wrong outside the promise. On this fixed
fragment alone, it already computes the second jump. -/
theorem fragment_degree :
    ∃ w, ∀ O : Set (ℕ →. ℕ),
      (∃ h : ℕ →. ℕ, Nat.RecursiveIn O h ∧
        ∀ k, Extensions.Syntax.Form w 0 k → h k = TraceCode.truth sequence k) ↔
      Nat.RecursiveIn O Jump.infOracle := by
  obtain ⟨w,g,hg,well,ok⟩ := inf_reduces
  refine ⟨w,fun O => ⟨?_,fun h => ⟨_,(truth_degree O).mpr h,fun _ _ => rfl⟩⟩⟩
  rintro ⟨h,hh,he⟩
  have q : Nat.RecursiveIn O (fun z => Part.some (g z)) :=
    RecursiveIn.iff_nat.mp hg.to_comp.computableIn
  apply (hh.comp q).of_eq
  intro z
  change (Part.some (g z)).bind (fun i => h i) = _
  rw [Part.bind_some,he _ (well z)]
  by_cases hz : Runs.InfDomain (Jump.decodeCode z)
  · simp [TraceCode.truth,Jump.infOracle,hz,(ok z 0).mpr hz]
  · simp [TraceCode.truth,Jump.infOracle,hz,mt (ok z 0).mp hz]

/-- Every single formula has an ordinary decision program, even though
compiling all formulas and deciding even the indicated closed fragment
both exceed ordinary halting. -/
theorem separation :
    (∀ k, ∃ c, Compiler.Decides c (TraceCode.sat sequence k)) ∧
    ¬ Jump.Compiles {Jump.haltOracle} (TraceCode.sat sequence) ∧
    ∃ w, ¬ ∃ h : ℕ →. ℕ, Nat.RecursiveIn {Jump.haltOracle} h ∧
      ∀ k, Extensions.Syntax.Form w 0 k → h k = TraceCode.truth sequence k := by
  obtain ⟨c,_,correct⟩ := compiler_upper
  obtain ⟨w,hard⟩ := fragment_degree
  exact ⟨fun k => ⟨c k,correct k⟩,
    fun h => Jump.beyond_halting ((compiler_degree _).mp h),
    w,fun h => Jump.beyond_halting ((hard _).mp h)⟩

end FixedQuery.TraceFive
