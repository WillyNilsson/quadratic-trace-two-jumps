import Extensions.Scales

/-! No external supply assumption. These bands use full length of the
orbit of the difference modulo (A^q-I)ℤ², without a prime order witness. -/
namespace Extensions.Supply
open Extensions.Separation Extensions.Orbit Extensions.Quadratic Extensions.Counts
open Extensions.Scales Extensions.Amplify Extensions.Shadow Extensions.Bridge
open Finset
noncomputable section

def Hit (a b r q : ℕ) :=
  ∃ l k : ℕ, a ≤ l ∧ l < k ∧ k ≤ b ∧ label r k=label r l ∧ distinct q (m k-m l)

def hits (a b r K : ℕ) : Finset ℕ := by
  classical
  exact (Ioc K (2*K)).filter (Hit a b r)

theorem member {a b r K q : ℕ} :
    q ∈ hits a b r K ↔ (K < q ∧ q ≤ 2*K) ∧ Hit a b r q := by
  classical
  simp only [hits,mem_filter,mem_Ioc]

private theorem reverse {q : ℕ} {x y : Plane} (sep : distinct q (x-y)) :
    distinct q (y-x) := by
  intro i j w hw eq
  apply sep i j (-w) (grid.neg_mem hw)
  rw [← neg_sub y x,map_neg,map_neg,map_neg,← eq]
  abel

theorem bad_band (a b r t K : ℕ) (hk : 10 ≤ K) (pt : 1 ≤ t)
    (small : 2*r ≤ t) (budget : 1800*t ≤ K*K)
    (few : 100*(hits a b r K).card < 2*K) : Bad a b t r := by
  refine ⟨pt,small,K,hits a b r K,hk,budget,⟨fun _ h => (member.mp h).1,few⟩,?_⟩
  intro i j ai bi aj bj he
  apply to_rel _ _ _ (grid.sub_mem (integral_m _) (integral_m _))
  intro q hq hq' miss sep
  apply miss
  rw [member]
  refine ⟨⟨hq,hq'⟩,?_⟩
  rcases lt_trichotomy i j with hi|hi|hi
  · exact ⟨i,j,ai,hi,bj,he.symm,reverse sep⟩
  · subst j
    have e := sep ⟨0,by omega⟩ ⟨1,by omega⟩ 0 grid.zero_mem (by simp)
    exact False.elim (by have := congrArg Fin.val e; simp at this)
  · exact ⟨j,i,aj,hi,bi,he,sep⟩

theorem wide (M j : ℕ) (hm : 1 ≤ M) :
    M ≤ width M j ∧ 1000 ≤ width M j := by
  have he := positive j
  unfold width
  constructor <;> nlinarith

theorem exists_band (M : ℕ) (hm : 1 ≤ M) :
    ∃ j ≤ 2*steps M, 2*width M j ≤
    100*(hits (horizon M) (258*horizon M) (radius M j) (width M j)).card := by
  by_contra hn
  push Not at hn
  apply obstruction M hm
  intro j hj
  obtain ⟨hu,hr,hk,_⟩ := scales hm j
  have h := positive j
  have h' := (wide M j hm).2
  exact bad_band _ _ _ _ _ (by omega) (by omega) hr (by omega) (hn j hj)

theorem within {M j : ℕ} (hm : 1 ≤ M) (hj : j ≤ 2*steps M) :
    radius M j ≤ horizon M := by
  have mono : Monotone (radius M) := by
    apply monotone_nat_of_le_succ
    intro n
    exact le_trans (by omega) (scales hm n).2.1
  exact mono hj

/-- Finite horizon result. The precision parameter M and all cutoffs are
explicit; no assumption on Diophantine approximation or number fields. -/
theorem supply (M : ℕ) (hm : 1 ≤ M) :
    ∃ K : ℕ, M ≤ K ∧ 1000 ≤ K ∧ M*K ≤ horizon M ∧
    ∃ S : Finset ℕ, 2*K ≤ 100*S.card ∧ ∀ q ∈ S, K < q ∧ q ≤ 2*K ∧
      ∃ l k : ℕ, horizon M ≤ l ∧ l < k ∧ k ≤ 258*horizon M ∧
        distinct q (m k-m l) ∧
        ‖base l k • v - (m k-m l)‖ * (2:ℝ)^(M*K) < 1 := by
  obtain ⟨j,hj,hc⟩ := exists_band M hm
  obtain ⟨h₁,h₂⟩ := wide M j hm
  have he := (scales hm j).2.2.2
  refine ⟨width M j,h₁,h₂,he ▸ within hm hj,_,hc,?_⟩
  intro q hq
  obtain ⟨⟨lo,hi⟩,l,k,hl,hlk,hk,h,sep⟩ := member.mp hq
  refine ⟨lo,hi,l,k,hl,hlk,hk,sep,?_⟩
  have ha := close h
  have diff : base l k • v - (m k-m l) = frac k-frac l := by
    unfold base frac point
    rw [sub_smul]
    abel
  rw [diff,← he]
  exact ha

end
end Extensions.Supply
