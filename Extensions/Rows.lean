import Extensions.Exact

/-! Recover the synchronized trace and weighted trace from only the
membership relation of the original unary predicate. -/
namespace Extensions.Rows
open FixedQuery FixedQuery.TraceFive

private theorem estimates (n : ℕ) (hn : 1 ≤ n) :
    0 < (state n).1 ∧ (state n).1 ≤ (state n).2 ∧
      (state n).2 < 2*(state n).1 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n _ ih =>
    rw [state]
    unfold step
    omega

theorem growth (n : ℕ) (hn : 1 ≤ n) :
    0 < term n ∧ 3*term n < term (n+1) ∧ term (n+1) < 8*term n := by
  obtain ⟨hp,hl,hh⟩ := estimates n hn
  unfold term tr
  rw [state]
  unfold step
  dsimp only
  refine ⟨Nat.mul_pos hn hp,?_,?_⟩
  · nlinarith
  · have h1 := Nat.mul_lt_mul_of_pos_left hh (show 0<n+1 by omega)
    nlinarith

theorem increasing : StrictMono term := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => decide
  | succ i =>
    have := (growth (i+1) (by omega)).2.1
    omega

def Next (x y : ℕ) : Prop :=
  TraceCode.member sequence x ∧ TraceCode.member sequence y ∧
  0 < x ∧ x < y ∧ y < 8*x

theorem next_iff (x y : ℕ) :
    Next x y ↔ ∃ n : ℕ, 1 ≤ n ∧ x=term n ∧ y=term (n+1) := by
  constructor
  · rintro ⟨⟨n,hx⟩,⟨k,hy⟩,px,hxy,hbound⟩
    change x=term n at hx
    change y=term k at hy
    subst x y
    have hn : 1 ≤ n := by
      by_contra! h
      rw [show n=0 by omega] at px
      exact (by decide : ¬ 0 < term 0) px
    have lt := increasing.lt_iff_lt.mp hxy
    refine ⟨n,hn,rfl,?_⟩
    have h1 := (growth n hn).2.1
    have h2 := (growth (n+1) (by omega)).2.1
    by_cases h : k=n+1
    · rw [h]
    · have h3 := increasing.monotone (show n+1+1 ≤ k by omega)
      omega
  · rintro ⟨n,hn,rfl,rfl⟩
    have h := growth n hn
    exact ⟨⟨n,rfl⟩,⟨n+1,rfl⟩,h.1,increasing (by omega),h.2.2⟩

theorem recover (n : ℕ) :
    5*tr n + 8*term (n+2) + 15*term n = term (n+3)+20*term (n+1) := by
  have ha := trace_rec n
  have hb := trace_rec (n+1)
  have hc := congrArg (fun k : ℕ => n*k) ha
  have hd := congrArg (fun k : ℕ => n*k) hb
  unfold term
  nlinarith only [ha,hb,hc,hd]

/-- Every multiplication in this formula has a fixed numeral as one input. -/
def Row (x t : ℕ) : Prop :=
  ∃ y z w, Next x y ∧ Next y z ∧ Next z w ∧
    5*t+8*z+15*x=w+20*y

theorem rows_iff (x t : ℕ) :
    Row x t ↔ ∃ n : ℕ, 1 ≤ n ∧ x=term n ∧ t=tr n := by
  constructor
  · rintro ⟨y,z,w,hxy,hyz,hzw,he⟩
    obtain ⟨n,hn,rfl,rfl⟩ := (next_iff _ _).mp hxy
    obtain ⟨k,_,ek,rfl⟩ := (next_iff _ _).mp hyz
    obtain ⟨l,_,el,rfl⟩ := (next_iff _ _).mp hzw
    obtain rfl := increasing.injective ek
    obtain rfl := increasing.injective el
    have hh := recover n
    change 5*t + 8*term (n+2) + 15*term n = term (n+3)+20*term (n+1) at he
    exact ⟨n,hn,rfl,by omega⟩
  · rintro ⟨n,hn,rfl,rfl⟩
    exact ⟨term (n+1),term (n+2),term (n+3),
      (next_iff _ _).mpr ⟨n,hn,rfl,rfl⟩,
      (next_iff _ _).mpr ⟨n+1,by omega,rfl,rfl⟩,
      (next_iff _ _).mpr ⟨n+2,by omega,rfl,rfl⟩,recover n⟩

theorem next_unique {x y z : ℕ} (a : Next x y) (b : Next x z) : y=z := by
  obtain ⟨i,_,rfl,rfl⟩ := (next_iff _ _).mp a
  obtain ⟨j,_,he,rfl⟩ := (next_iff _ _).mp b
  rw [increasing.injective he]

theorem rows_unique {x s t : ℕ} (a : Row x s) (b : Row x t) : s=t := by
  obtain ⟨i,_,rfl,rfl⟩ := (rows_iff _ _).mp a
  obtain ⟨j,_,he,rfl⟩ := (rows_iff _ _).mp b
  rw [increasing.injective he]

end Extensions.Rows
