import Extensions.Quadratic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Amplification in Period §5. A single orbit separated modulo D gives
distinct words modulo D^n. Packing these words in the plane supplies
the small nonzero lift. -/

namespace Extensions.Amplify
open Extensions.Lattice Extensions.Quadratic Polynomial
noncomputable section

def D (q : ℕ) : Module.End ℝ Plane := A^q - 1

theorem D_eval (q n : ℕ) : aeval A (gap q ^ n) = D q ^ n := by
  simp only [map_pow, gap, map_sub, aeval_X, map_one, D]

theorem D_stable (q : ℕ) (v : Plane) (hv : v ∈ grid) :
    D q v ∈ grid := by
  have h := stable A grid integral (gap q) v hv
  simpa only [gap, map_sub, map_pow, aeval_X, map_one, D] using h

theorem D_inj (q : ℕ) (hq : 0 < q) : Function.Injective (D q) := by
  simpa only [gap,map_sub,map_pow,aeval_X,map_one,D] using nonsingular q hq

theorem D_stable_pow (q n : ℕ) (v : Plane) (hv : v ∈ grid) :
    (D q ^ n) v ∈ grid := by
  rw [← D_eval]
  exact stable A grid integral _ v hv

def word (q : ℕ) (M : Plane) : (n : ℕ) → (Fin n → Fin q) → Plane
  | 0, _ => 0
  | n+1, f => (A^(f 0).val) M + D q (word q M n (Fin.tail f))

theorem word_integral {q : ℕ} (M : Plane) (hM : M ∈ grid)
    (n : ℕ) (f : Fin n → Fin q) : word q M n f ∈ grid := by
  induction n with
  | zero => exact grid.zero_mem
  | succ n ih =>
    rw [word]
    apply grid.add_mem _ (D_stable _ _ (ih _))
    simpa only [map_pow,aeval_X] using
      stable A grid integral (X^(f 0).val) M hM

/-- An orbit of length q modulo (A^q-I) applied to the integer lattice. -/
def distinct (q : ℕ) (M : Plane) : Prop :=
  ∀ (i j : Fin q) (b : Plane), b ∈ grid →
    (A^i.val) M - (A^j.val) M = D q b → i=j

theorem unique_word {q : ℕ} (hq : 0 < q) (M : Plane) (hM : M ∈ grid)
    (sep : distinct q M) (n : ℕ) (f g : Fin n → Fin q)
    (v : Plane) (hv : v ∈ grid)
    (eq : word q M n f - word q M n g = (D q ^ n) v) : f=g := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [word, word, pow_succ', Module.End.mul_apply] at eq
    let x := word q M n (Fin.tail f)
    let y := word q M n (Fin.tail g)
    have hfg : f 0 = g 0 := by
      apply sep _ _ ((D q ^ n) v - (x-y))
        (grid.sub_mem (D_stable_pow q n _ hv)
          (grid.sub_mem (word_integral M hM n _) (word_integral M hM n _)))
      rw [map_sub,map_sub,← eq]
      dsimp [x,y]
      abel
    rw [hfg,add_sub_add_left_eq_sub, ← map_sub] at eq
    have tails := ih (Fin.tail f) (Fin.tail g) (D_inj q hq eq)
    funext j
    cases j using Fin.cases with
    | zero => exact hfg
    | succ k => exact congrFun tails k

def bin (k : ℕ) (hk : 0 < k) (x : ℝ) : Fin k :=
  ⟨⌊Int.fract x * k⌋₊, (Nat.floor_lt (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg k))).mpr
    (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one x) (show 0 < (k : ℝ) by exact_mod_cast hk))⟩

private theorem close {k : ℕ} {hk : 0 < k} {x y : ℝ}
    (h : bin k hk x = bin k hk y) : |Int.fract x - Int.fract y| * k < 1 := by
  have he : ⌊Int.fract x * k⌋₊ = ⌊Int.fract y * k⌋₊ := congrArg Fin.val h
  have hx := Nat.floor_le (mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg k))
  have hy := Nat.floor_le (mul_nonneg (Int.fract_nonneg y) (Nat.cast_nonneg k))
  have ax := Nat.lt_floor_add_one (Int.fract x * k)
  have ay := Nat.lt_floor_add_one (Int.fract y * k)
  rw [he] at hx ax
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k), ← abs_mul, abs_lt,sub_mul]
  constructor <;> linarith


private theorem pack {I : Type} [Fintype I] (x : I → Plane) (k : ℕ) (hk : 0 < k)
    (many : k*k < Fintype.card I) :
    ∃ i j : I, i ≠ j ∧ ∃ w ∈ grid, ‖x i - x j - w‖ * (k : ℝ) < 1 := by
  let f : I → Fin k × Fin k := fun i =>
    (bin k hk (x i).1,bin k hk (x i).2)
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa only [Fintype.card_prod,Fintype.card_fin] using many)
  let a := ⌊(x i).1⌋ - ⌊(x j).1⌋
  let b := ⌊(x i).2⌋ - ⌊(x j).2⌋
  refine ⟨i,j,hij,((a : ℝ),(b : ℝ)),⟨a,b,rfl⟩,?_⟩
  have eq (x y : ℝ) : x - y - ((⌊x⌋-⌊y⌋ : ℤ) : ℝ) = Int.fract x - Int.fract y := by
    rw [Int.cast_sub]
    linarith [Int.fract_add_floor x,Int.fract_add_floor y]
  rw [Prod.norm_def,Real.norm_eq_abs, Real.norm_eq_abs,
      max_mul_of_nonneg _ _ (Nat.cast_nonneg k),max_lt_iff]
  dsimp only [a,b,Prod.fst_sub,Prod.snd_sub]
  rw [eq,eq]
  exact ⟨close (hk := hk) (congrArg Prod.fst he),close (hk := hk) (congrArg Prod.snd he)⟩

/-- A nonzero torus difference of two words. The box count
is (q^11−1)^2, strictly less than the number q^22 of words. -/
theorem amplify (q : ℕ) (hq : 2 ≤ q) (M : Plane) (hM : M ∈ grid)
    (sep : distinct q M) :
    ∃ f g : Fin 22 → Fin q, f ≠ g ∧ ∃ z : Plane,
      Lift q (word q M 22 f - word q M 22 g) z ∧ ‖z‖ * (q : ℝ)^11 < 2 := by
  have hi := D_inj q (by omega)
  have sur : Function.Surjective ⇑(D q ^ 22) := by
    apply LinearMap.surjective_of_injective
    rw [show ⇑(D q ^ 22) = (⇑(D q))^[22] from funext (Module.End.pow_apply _ _)]
    exact hi.iterate 22
  choose x hx using fun f : Fin 22 → Fin q => sur (word q M 22 f)
  let k := q^11-1
  have hh : 1 < q^11 := one_lt_pow₀ (by omega) (by decide)
  have hk : 0 < k := by dsimp [k]; omega
  have many : k*k < Fintype.card (Fin 22 → Fin q) := by
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,
        show 22 = 11 + 11 by rfl, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (by dsimp [k]; omega) (by dsimp [k]; omega)
  obtain ⟨f,g,hfg,w,hw,small⟩ := pack x k hk many
  let z := x f - x g - w
  have lift : aeval A (gap q ^ 22) (z+w) = word q M 22 f - word q M 22 g := by
    rw [D_eval]
    dsimp [z]
    rw [sub_add_cancel, map_sub, hx, hx]
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_add,D_eval] at lift
    exact hfg (unique_word (by omega) M hM sep 22 f g w hw lift.symm)
  have hstrong : ‖z‖*(q:ℝ)^11 < 2 := by
    have hu : (q : ℝ)^11 ≤ 2*(k : ℝ) := by
      exact_mod_cast (show q^11 ≤ 2*k by dsimp [k];omega)
    change ‖z‖*(k:ℝ)<1 at small
    nlinarith [mul_le_mul_of_nonneg_left hu (norm_nonneg z)]
  refine ⟨f,g,hfg,z,⟨hn,?_,w,hw,lift⟩,hstrong⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (show (1:ℝ) ≤ q by exact_mod_cast (show 1 ≤ q by omega))
      (show 8 ≤ 11 by decide)) (norm_nonneg z)) hstrong

end
end Extensions.Amplify
