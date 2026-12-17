import Mathlib.NumberTheory.Real.Irrational
import Extensions.Frames

namespace Extensions.Conjugates
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section

def Pair (x y : ℝ) := ∃ i j : ℤ, x = i+j*beta ∧ y = i+j*gamma

variable {x y u v : ℝ}

theorem Pair.scale (h : Pair x y) (k : ℤ) : Pair (k*x) (k*y) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  exact ⟨k*i,k*j,by push_cast;ring,by push_cast;ring⟩

theorem Pair.add (h : Pair x y) (g : Pair u v) : Pair (x+u) (y+v) := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  obtain ⟨l,k,rfl,rfl⟩ := g
  exact ⟨i+l,j+k,by push_cast;ring,by push_cast;ring⟩

theorem powers (n : ℕ) : Pair (beta^n) (gamma^n) := by
  induction n with
  | zero => exact ⟨1,0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨i,j,h,g⟩ := ih
    refine ⟨-5*j,i+5*j,?_,?_⟩
    · rw [pow_succ,h];push_cast;linear_combination (j:ℝ) * major.eq
    · rw [pow_succ,g];push_cast;linear_combination (j:ℝ) * minor.eq

theorem Pair.lower (h : Pair x y) (nz : x ≠ 0) : 1 ≤ |x| *|y| := by
  obtain ⟨i,j,rfl,rfl⟩ := h
  have ny : (i:ℝ)+j*gamma ≠ 0 := by
    intro hy
    by_cases hj : j=0
    · subst j; simp at nz hy; exact nz hy
    have irr : Irrational (Real.sqrt 5) := by
      simpa using (show Nat.Prime 5 by decide).irrational_sqrt
    apply irr.ne_rational (2*i+5*j) j
    rw [eq_div_iff (by exact_mod_cast hj : (j:ℝ) ≠ 0)]
    unfold gamma at hy
    push_cast;linarith
  have he : ((i:ℝ)+j*beta)*(i+j*gamma) = ((i^2+5*i*j+5*j^2:ℤ):ℝ) := by
    push_cast
    rw [show gamma=5-beta by unfold gamma beta;ring]
    linear_combination -(j:ℝ)^2 * major.eq
  have hi := mul_ne_zero nz ny
  rw [he] at hi
  rw [← abs_mul,he]
  exact_mod_cast Int.one_le_abs (by exact_mod_cast hi : i^2+5*i*j+5*j^2 ≠ (0:ℤ))

theorem move (M : ℕ) (w : ℤ) (lo : -(M:ℤ) ≤ w) :
    beta^M * beta^w = beta^((M:ℤ)+w).toNat := by
  rw [← zpow_natCast,← zpow_natCast,← zpow_add₀ beta0.ne',Int.toNat_of_nonneg (by omega)]

def Good (a R M c : ℕ) (x u : ℝ) :=
  (∃ y, Pair (beta^M*x) y ∧ |y| ≤ beta^(3*M+c)) ∧
  |u/beta^a-x| *beta^(2*R) ≤ beta^(3*M+c)

variable {a R M c d : ℕ}
theorem Good.neg (h : Good a R M c x u) : Good a R M c (-x) (-u) := by
  obtain ⟨⟨y,hp,hy⟩,he⟩ := h
  refine ⟨⟨-y,by simpa using hp.scale (-1),by rwa [abs_neg]⟩,?_⟩
  rwa [neg_div,neg_sub_neg,abs_sub_comm]

theorem Good.add (h : Good a R M c x u) (g : Good a R M d y v) :
    Good a R M (c+d+1) (x+y) (u+v) := by
  have hb : beta^(3*M+c)+beta^(3*M+d) ≤ beta^(3*M+(c+d+1)) := by
    rw [← Nat.add_assoc (3*M) (c+d),pow_succ]
    have h₁ := pow_le_pow_right₀ beta1.le (show 3*M+c ≤ 3*M+(c+d) by omega)
    have h₂ := pow_le_pow_right₀ beta1.le (show 3*M+d ≤ 3*M+(c+d) by omega)
    nlinarith [beta3,pow_pos beta0 (3*M+(c+d))]
  obtain ⟨⟨z,hz,h₁⟩,he⟩ := h
  obtain ⟨⟨w,hw,h₂⟩,hf⟩ := g
  rw [Good,mul_add,add_div,add_sub_add_comm]
  exact ⟨⟨_,hz.add hw,(abs_add_le z w).trans ((add_le_add h₁ h₂).trans hb)⟩,
    (mul_le_mul_of_nonneg_right (abs_add_le _ _) (pow_pos beta0 _).le).trans
      (by rw [add_mul]; exact (add_le_add he hf).trans hb)⟩

theorem Good.compare (h : Good a R M c x u) (hm : 4*M+c+2 ≤ R) (ha : R ≤ a) :
    (tr (a-R):ℝ) < u ↔ 0 < x := by
  obtain ⟨⟨y,hp,hy⟩,he⟩ := h
  have pa := pow_pos beta0 a
  have pr := pow_pos beta0 R
  have hb : |u/beta^a-x| *beta^R ≤ 1 := by
    apply le_of_mul_le_mul_right _ pr
    rw [mul_assoc,← pow_add,← two_mul,one_mul]
    exact he.trans (pow_le_pow_right₀ beta1.le (by omega))
  rw [← abs_of_pos pr,← abs_mul,abs_le] at hb
  obtain ⟨h₁,h₂⟩ := trace_back a R ha
  rw [← div_lt_div_iff_of_pos_right pa,← mul_lt_mul_iff_left₀ pr]
  constructor
  · intro l
    apply pos_of_mul_pos_left _ pr.le
    linarith
  · intro l
    have he' := (hp.lower (mul_ne_zero (pow_pos beta0 _).ne' l.ne')).trans (mul_le_mul_of_nonneg_left hy (abs_nonneg _))
    rw [abs_mul,abs_of_pos (pow_pos beta0 _),abs_of_pos l,mul_comm _ x,mul_assoc,
        ← pow_add] at he'
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ beta1.le
      (show M+(3*M+c)+2 ≤ R by omega)) l.le
    rw [pow_add _ _ 2, ← mul_assoc] at hh
    have hc : 4 ≤ x*beta^R := by
      refine le_trans ?_ hh
      nlinarith [beta3, mul_le_mul_of_nonneg_right he' (sq_nonneg beta)]
    linarith

end
end Extensions.Conjugates
