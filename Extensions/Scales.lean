import Extensions.Counts

/-! Exact integer scales. No asymptotic notation or logarithms occur in
the iteration. Each pair of bad bands reduces an exponent by one. -/
namespace Extensions.Scales
open Extensions.Counts Extensions.Orbit Extensions.Separation Extensions.Quadratic
open Extensions.Shadow FixedQuery.TraceFive Finset
noncomputable section

def W : ℕ → ℕ
  | 0 => 256^4
  | j+1 => W j ^ 2

def radius (M j : ℕ) := 10000*M^2*W j
def width (M j : ℕ) := 10000*M*W j
def steps (M : ℕ) := 8 * radius M 0
def horizon (M : ℕ) := radius M (2*steps M)

theorem base_bound (j : ℕ) : 256^4 ≤ W j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [W]
    exact ih.trans (by nlinarith)

theorem positive (j : ℕ) : 2 ≤ W j := by have := base_bound j; omega

theorem scales {M : ℕ} (hm : 1 ≤ M) (j : ℕ) :
    256*W j ≤ radius M (j+1) ∧ 2*radius M j ≤ radius M (j+1) ∧
    width M j * width M j = 10000*radius M (j+1) ∧ radius M j = M*width M j := by
  have two := positive j
  have h : 256*W j ≤ radius M j := by
    exact Nat.mul_le_mul_right _ (by nlinarith)
  have he : radius M (j+1) = radius M j * W j := by
    unfold radius
    rw [W]
    ring
  have h₂ : 2*radius M j ≤ radius M (j+1) := by rw [he]; nlinarith
  refine ⟨by omega,h₂,?_,?_⟩
  · unfold width radius
    rw [W]
    ring
  · unfold width radius
    ring

private theorem reduce_exp {v w r z s : ℕ} (large : 256^4 ≤ w)
    (rsize : 256*w ≤ r) (hs : 5 ≤ s) (h : v^4 ≤ w^s)
    (bound : z*r ≤ 128*(v^4+v^3*r)) :
    z^4 ≤ (w^4)^(s-1) := by
  have wp : 0 < w := by omega
  by_cases hh : v^3*r ≤ v^4
  · have hz : z*r ≤ 256*v^4 := by omega
    have hu : z*w ≤ w^s := by nlinarith
    have he : z ≤ w^(s-1) := by
      apply Nat.le_of_mul_le_mul_right _ wp
      rwa [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ s)]
    rw [← pow_mul,Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left he _
  · have hz : z*r ≤ 256*v^3*r := by nlinarith
    have hu : z ≤ 256*v^3 := Nat.le_of_mul_le_mul_right hz (by omega)
    calc
      _ ≤ (256*v^3)^4 := Nat.pow_le_pow_left hu _
      _ = 256^4*(v^4)^3 := by ring
      _ ≤ w*(w^s)^3 := Nat.mul_le_mul large (Nat.pow_le_pow_left h _)
      _ = w^(s*3+1) := by rw [pow_succ' w (s*3),pow_mul]
      _ ≤ (w^4)^(s-1) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right wp (by omega)

theorem bottom (a b M : ℕ) :
    V a b (radius M 0) ^ 4 ≤ W 0 ^ (steps M + 4) := by
  let t := radius M 0
  have ht : V a b t ≤ 2^t * 2^t := by
    have h := Finset.card_le_univ (cells a b t)
    simpa only [V,Label,Fintype.card_prod,Fintype.card_fin] using h
  calc
    _ ≤ (2^t*2^t)^4 := Nat.pow_le_pow_left ht _
    _ = 2^(8*t) := by rw [Nat.mul_comm 8 t,pow_mul];ring
    _ ≤ W 0 ^ (8*t) := Nat.pow_le_pow_left (positive 0) _
    _ ≤ _ := Nat.pow_le_pow_right (by have := positive 0;omega)
      (by unfold steps t;omega)

variable {a b M : ℕ}

/-- Only the bounds used in the observed range are needed. -/
def AllBad (a b M : ℕ) := ∀ j < 2*steps M, Bad a b (radius M (j+1)) (radius M j)

theorem descent (hm : 1 ≤ M) (bad : AllBad a b M)
    (i : ℕ) (hi : i ≤ steps M) :
    V a b (radius M (2*i)) ^ 4 ≤ W (2*i) ^ (steps M + 4 - i) := by
  induction i with
  | zero => simpa using bottom a b M
  | succ i ih =>
    have h := reduce_exp (base_bound (2*i)) (scales hm (2*i)).1
      (show 5 ≤ steps M+4-i by omega) (ih (by omega))
      (recurrence (bad (2*i+1) (by omega)) (bad (2*i) (by omega)))
    have eq : W (2*i+1+1) = W (2*i)^4 := by rw [W,W];ring
    rw [show 2*(i+1)=2*i+1+1 by omega,eq,show steps M+4-(i+1)=steps M+4-i-1 by omega]
    exact h


private theorem coord_m {c : ℝ} (hc : Root c) (i : ℕ) :
    |coord c (m i)| ≤ 10*(4:ℝ)^i := by
  have p := projected hc 0 i
  rw [Nat.zero_add] at p
  have e : coord c (point 0) = beta + (c-5)*1 := by simp [coord,point,v]
  have z : |coord c (point 0)| ≤ 5 := by
    rw [e,abs_le]
    constructor <;> linarith [major.low,major.high,hc.low,hc.high]
  have hp : |coord c (point i)| ≤ (4:ℝ)^i * 5 := by
    rw [p, abs_mul,abs_of_nonneg (pow_nonneg (by linarith [hc.low] : 0 ≤ c) i)]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith [hc.low]) hc.high _) z
      (abs_nonneg _) (by positivity)
  have he := frac_bound hc i
  rw [abs_le] at he hp ⊢
  have h : (1:ℝ) ≤ 4^i := one_le_pow₀ (by norm_num)
  constructor <;> linarith

private theorem index {i j : ℕ} (e : m i = m j) : i=j := by
  have inc : StrictMono (fun k : ℕ => ⌊beta^k⌋) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rw [Int.lt_floor_iff]
    have hβ : 3 ≤ beta := by
      have := split
      linarith [minor.low]
    have h : (1:ℝ) ≤ beta^k := one_le_pow₀ (by linarith)
    rw [pow_succ]
    nlinarith [Int.floor_le (beta^k)]
  have he := congrArg Prod.fst e
  simp only [m,point,Prod.smul_fst,v,smul_eq_mul,mul_one,Int.cast_inj] at he
  exact inc.injective he

/-- At the final scale one more failed band would identify equal terminal
labels with the same integer point. There are more positions than labels. -/
theorem initial {T t : ℕ} (hp : 1 ≤ T) (h : Bad T (258*T) t T) :
    T+1 ≤ V T (258*T) T := by
  obtain ⟨K,S,hk,bd,hs,rel⟩ := h.window
  have inj : Set.InjOn (label T) ↑(sites T (258*T) T) := by
    intro i hi j hj he
    rw [mem_coe,mem_sites] at hi hj
    have hu := h.smaller
    have small : m i-m j=0 := by
      apply separator hk hs (rel i j (by omega) (by omega) (by omega) (by omega) he)
        (64*T) (by omega)
      intro c hc
      have bound (n : ℕ) (hn : n ≤ 2*T) :
          |coord c (m n)| ≤ 10*(4:ℝ)^(2*T) :=
        (coord_m hc n).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) hn) (by norm_num))
      have h64 : 1600 < c^64 := by
        have h48 := Root_power hc (t:=1) (h:=64) le_rfl (by omega)
        norm_num at h48
        linarith
      have grow : (1600:ℝ)^T < c^(64*T) := by
        rw [pow_mul]
        exact pow_lt_pow_left₀ h64 (by norm_num) (by omega)
      have cap : 100*(4:ℝ)^(2*T) ≤ 1600^T := by
        rw [show (1600:ℝ) = 100*4^2 by norm_num,mul_pow,← pow_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 100) hp) (by positivity)
      rw [coord_sub]
      linarith [abs_sub (coord c (m i)) (coord c (m j)),bound i (by omega),bound j (by omega)]
    exact index (sub_eq_zero.mp small)
  unfold V cells
  rw [card_image_iff.mpr inj]
  have incl : Icc T (2*T) ⊆ sites T (258*T) T := by
    intro i hi
    rw [mem_Icc] at hi
    rw [mem_sites]
    omega
  have hcard := card_le_card incl
  rw [Nat.card_Icc] at hcard
  omega

theorem obstruction (M : ℕ) (hm : 1 ≤ M)
    (all : ∀ j ≤ 2*steps M, Bad (horizon M) (258*horizon M) (radius M (j+1)) (radius M j)) :
    False := by
  have hd := descent hm (a:=horizon M) (b:=258*horizon M)
    (fun j hj => all j hj.le) (steps M) le_rfl
  rw [show steps M+4-steps M=4 by omega] at hd
  let T := horizon M
  have pos := positive (2*steps M)
  have hT : W (2*steps M) ≤ T := by
    unfold T horizon radius
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have hi := initial (T:=T) (by omega) (all (2*steps M) le_rfl)
  have lt : W (2*steps M) < V T (258*T) T := by omega
  exact (not_lt_of_ge hd) (Nat.pow_lt_pow_left lt (by decide))

end
end Extensions.Scales
