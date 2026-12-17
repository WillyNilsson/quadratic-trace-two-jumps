import Extensions.Guarded

/-! A table has one initial digit and a pair per address in each of two
copies. The negative copy precedes the positive copy. -/
namespace Extensions.Layouts
open Extensions.Markers Extensions.Tables Extensions.Guarded
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Finset
noncomputable section
abbrev Cell (n : ℕ) := Fin (2*n+1)
abbrev Col (n : ℕ) := Bool × Cell n
def g (n : ℕ) := gap (Col n)

def layout (n : ℕ) : Layout (Col n) where
  rank i := if i.1 then 2*n+1+i.2.val else i.2.val
  inj := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    cases x <;> cases y <;> simp at h ⊢ <;> first | exact Fin.ext h | omega
  first := (false,0)
  low := by intro i; simp
  sign i := if i.1 then 1 else -1
  unit := by rintro ⟨b,i⟩; cases b <;> norm_num

variable {n : ℕ}
def L (i : Fin n) : Col n := (false,⟨2*i.val+1,by omega⟩)
def U (i : Fin n) : Col n := (false,⟨2*i.val+2,by omega⟩)
def data (k : Col n → ℕ) (i : Fin n) := k (U i) - k (L i) - g n

theorem gap_eq {k : Col n → ℕ} (h : Sorted (layout n) k) (i : Fin n) :
    k (U i) = k (L i) + g n + data k i := by
  have he := h (L i) (U i) (by simp [layout,L,U])
  unfold data g
  omega

def digit (v : Fin n → ℕ) (R j : ℕ) :=
  if j=0 then 0 else
    ((j-1)/2+1)*(4*R) +
    if j%2=0 then g n + (if h : (j-1)/2<n then v ⟨_,h⟩ else 0) else 0

def stride (n R : ℕ) := (n+1)*(4*R)
def place (v : Fin n → ℕ) (R a b : ℕ) (i : Col n) :=
  (if i.1 then b else a) + digit v R i.2.val

theorem extract (v : Fin n → ℕ) (R a b : ℕ) : data (place v R a b) = v := by
  funext i
  have h₁ : (2*i.val+1-1)/2=i.val := by omega
  have h₂ : (2*i.val+2-1)/2=i.val := by omega
  simp only [data,place,L,U,digit,Bool.false_eq_true,↓reduceIte,Nat.succ_ne_zero,
    h₁,h₂,show (2*i.val+1)%2 ≠ 0 by omega,show (2*i.val+2)%2=0 by omega,
    dif_pos i.isLt,Fin.eta]
  omega

theorem first_pos (v : Fin n → ℕ) (R a b : ℕ) :
    place v R a b (layout n).first = a := by simp [place,layout,digit]

private theorem bounds {v : Fin n → ℕ} {R : ℕ} (hg : g n ≤ R)
    (hv : ∀ i, v i ≤ R) {j : ℕ} (hj : j ≤ 2*n) :
    digit v R j + g n ≤ stride n R := by
  have h₁ := Nat.mul_le_mul_right (4*R) (show (j-1)/2+1 ≤ n+1 by omega)
  have h₂ : j ≠ 0 → ((j-1)/2+1)*(4*R) ≤ n*(4*R) :=
    fun h => Nat.mul_le_mul_right _ (by omega)
  unfold digit stride
  rw [Nat.add_mul n 1,one_mul]
  split
  · omega
  · have := h₂ (by assumption)
    split
    · split
      · rename_i h; have := hv ⟨_,h⟩;omega
      · omega
    · omega

private theorem ordered {v : Fin n → ℕ} {R : ℕ} (hg : g n ≤ R)
    (hv : ∀ i, v i ≤ R) {i j : ℕ} (hi : i < j) :
    digit v R i + g n ≤ digit v R j := by
  by_cases hz : i=0
  · have hc := Nat.mul_le_mul_right (4*R) (show 1 ≤ (j-1)/2+1 by omega)
    rw [one_mul] at hc
    simp only [digit,hz,show j≠0 by omega,↓reduceIte]
    omega
  have hj : j ≠ 0 := by omega
  simp only [digit,hz,hj,↓reduceIte]
  by_cases he : (i-1)/2=(j-1)/2
  · rw [if_neg (by omega : i%2 ≠ 0),if_pos (by omega : j%2=0),he]
    omega
  have hc := Nat.mul_le_mul_right (4*R) (show (i-1)/2+1+1 ≤ (j-1)/2+1 by omega)
  rw [Nat.add_mul,one_mul] at hc
  by_cases he' : i%2=0
  · rw [if_pos he']
    split
    · rename_i h;have := hv ⟨_,h⟩;omega
    · omega
  · rw [if_neg he']; omega

theorem sorted {v : Fin n → ℕ} {R a b : ℕ} (hg : g n ≤ R)
    (hv : ∀ i, v i ≤ R) (hab : a+stride n R ≤ b) :
    Sorted (layout n) (place v R a b) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  change _ + g n ≤ _
  cases x <;> cases y <;> simp [layout,place] at h ⊢
  · have := ordered hg hv h;omega
  · have := bounds hg hv (j:=i.val) (by omega);omega
  · omega
  · have := ordered hg hv h;omega

theorem upper {v : Fin n → ℕ} {R a b : ℕ} (hg : g n ≤ R)
    (hv : ∀ i, v i ≤ R) (hab : a+stride n R ≤ b) (hi : b+stride n R ≤ 2*a) :
    ∀ j, place v R a b j ≤ 2*a := by
  rintro ⟨c,j⟩
  have := bounds hg hv (j:=j.val) (by omega)
  cases c <;> simp [place] <;> omega

def pile (v : Fin n → ℕ) (R a : ℕ) : ℝ := ∑ i : Cell n, beta^(a+digit v R i.val)

theorem mass_place (v : Fin n → ℕ) (R a b : ℕ) :
    mass (layout n) beta (place v R a b) = pile v R b - pile v R a := by
  unfold mass
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [layout,place,pile,sub_eq_add_neg]

end
end Extensions.Layouts
