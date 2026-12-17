import Extensions.Orbit

/-! A future repetition gives a bounded polynomial multiplier.
Clearing two such multipliers allows comparisons across unrelated sites. -/
namespace Extensions.Pins
open Extensions.Separation Extensions.Quadratic Extensions.Orbit
open Polynomial
noncomputable section

def Fixes (K : ℕ) (S : Finset ℕ) (t n c : ℕ) (x : Plane) : Prop :=
  ∃ (P : ℤ[X]) (z : Plane), Rel K S z ∧ ∀ b : ℝ, Root b →
    |ev b P| ≤ b^n ∧ |ev b P * coord b x - coord b z| * (c * (2:ℝ)^t) < |ev b P|

variable {K t i j : ℕ} {S : Finset ℕ}

theorem difference (a : Fixes K S t (240*t) 12 (point i))
    (a' : Fixes K S t (240*t) 12 (point j)) :
    Fixes K S t (480*t) 6 (point i - point j) := by
  obtain ⟨P,z,hz,h⟩ := a
  obtain ⟨Q,w,hw,h'⟩ := a'
  refine ⟨P*Q,aeval A Q z - aeval A P w,(hz.act Q).sub (hw.act P),?_⟩
  intro b hb
  obtain ⟨hp,he⟩ := h b hb
  obtain ⟨hq,hf⟩ := h' b hb
  rw [map_mul,abs_mul,coord_sub,coord_sub,act hb,act hb]
  constructor
  · rw [show 480*t=240*t+240*t by omega,pow_add]
    exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)
  · have h₁ := mul_lt_mul_of_pos_left he (show 0 < |ev b Q| from
      lt_of_le_of_lt (by positivity) hf)
    have h₂ := mul_lt_mul_of_pos_left hf (show 0 < |ev b P| from
      lt_of_le_of_lt (by positivity) he)
    have e : ev b P * ev b Q * (coord b (point i) - coord b (point j)) -
        (ev b Q * coord b z - ev b P * coord b w) =
        ev b Q*(ev b P * coord b (point i)-coord b z) -
        ev b P*(ev b Q * coord b (point j)-coord b w) := by ring
    rw [e]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity))
    rw [abs_mul,abs_mul]
    norm_num at h₁ h₂ ⊢
    nlinarith only [h₁,h₂]

theorem resolves (ht : 1 ≤ t) (hk : 10 ≤ K) (hS : Missing K S)
    (budget : 1800*t ≤ K*K) (r : Rel K S (m i-m j))
    (tag : shade t i = shade t j)
    (a : Fixes K S t (480*t) 6 (point i-point j)) :
    label t i=label t j := by
  obtain ⟨P,z,hz,h⟩ := a
  let v := point i - point j
  let u := m i - m j
  have fv : v-u = frac i-frac j := by unfold v u frac; abel
  have same : aeval A P u - z = 0 := by
    apply separator hk hS ((r.act P).sub hz) (600*t) (by omega)
    intro b hb
    have hl : 1 ≤ b := by linarith [hb.low]
    obtain ⟨hp,he⟩ := h b hb
    have hsmall : |ev b P * coord b v - coord b z| ≤ |ev b P| :=
      (le_mul_of_one_le_right (abs_nonneg _)
        (show 1 ≤ (↑(6 : ℕ) : ℝ) * 2^t by
          have h1 : (1:ℝ) ≤ 2^t := one_le_pow₀ (by norm_num)
          norm_num; linarith)).trans he.le
    have hnorm : ‖v-u‖ ≤ 2 := by
      rw [fv]
      exact (norm_sub_le _ _).trans (by linarith [frac_norm i,frac_norm j])
    have hf : |coord b v-coord b u| ≤ 10 := by
      rw [← coord_sub]
      exact (coord_bound hb _).trans (by linarith)
    rw [coord_sub,act hb,show ev b P * coord b u - coord b z =
      (ev b P * coord b v - coord b z) - ev b P * (coord b v - coord b u) by ring]
    have bnd := abs_sub (ev b P * coord b v - coord b z)
      (ev b P * (coord b v - coord b u))
    rw [abs_mul] at bnd
    have too := mul_le_mul_of_nonneg_left hf (abs_nonneg (ev b P))
    have hbig := Root_power hb ht (show 48*t ≤ 120*t by omega)
    have hb' : (55:ℝ) < b^(120*t) := by linarith [show (1:ℝ) ≤ 2^t from one_le_pow₀ (by norm_num)]
    have high := mul_lt_mul_of_pos_left hb' (pow_pos (show 0 < b by linarith) (480*t))
    rw [← pow_add,show 480*t + 120*t=600*t by omega] at high
    linarith
  have zdef := sub_eq_zero.mp same
  have small (b : ℝ) (hb : Root b) : |coord b (frac i-frac j)| < 1 / (6*2^t) := by
    have he := (h b hb).2
    rw [← zdef, act hb,← mul_sub,← coord_sub,abs_mul] at he
    rw [← fv,lt_div_iff₀ (by positivity)]
    norm_num at he
    apply lt_of_mul_lt_mul_left _ (abs_nonneg (ev b P))
    rw [← mul_assoc,mul_one]
    exact he
  apply eq_label tag
  have hnorm := coord_inverse _ _ (small _ major) (small _ minor)
  have ht' := mul_lt_mul_of_pos_right hnorm (show (0:ℝ) < 2^t by positivity)
  have e : 5 * (1 / (6 * (2:ℝ)^t)) * 2^t = 5/6 := by field_simp
  linarith

/-- If the two future observations agree modulo the period relation, their
difference immediately supplies the multiplier X^h. -/
theorem ends (ht : 1 ≤ t) {h : ℕ} (lo : 48*t ≤ h) (hi : h ≤ 480*t)
    (r : Rel K S (m (i+h)-m (j+h))) :
    Fixes K S t (480*t) 6 (point i-point j) := by
  refine ⟨X^h,_,r,?_⟩
  intro b hb
  have hl : 1 ≤ b := by linarith [hb.low]
  rw [map_pow,evX,abs_of_nonneg (pow_nonneg (show 0 ≤ b by linarith) _)]
  refine ⟨pow_le_pow_right₀ hl hi,?_⟩
  rw [coord_sub,mul_sub,← projected hb,← projected hb,coord_sub]
  rw [show coord b (point (i+h)) - coord b (point (j+h)) -
      (coord b (m (i+h)) - coord b (m (j+h))) =
      (coord b (point (i+h))-coord b (m (i+h))) -
      (coord b (point (j+h))-coord b (m (j+h))) by ring]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    ((abs_sub _ _).trans (add_le_add (frac_bound hb _) (frac_bound hb _))) (by positivity))
  norm_num
  linarith [Root_power hb ht lo,show (0:ℝ)<2^t by positivity]


private theorem power_gap {b : ℝ} (hb : Root b) {r s : ℕ} (hne : r ≠ s) :
    b^r ≤ 4 * |b^r-b^s| := by
  have hl : 1 ≤ b := by linarith [hb.low]
  have aux (i j : ℕ) (h : i < j) : b^j ≤ 4*(b^j-b^i) := by
    have hu := pow_le_pow_right₀ hl (show i+1 ≤ j from h)
    rw [pow_succ] at hu
    nlinarith [hb.low, show 0 ≤ b^i from pow_nonneg (by linarith) _]
  rcases lt_or_gt_of_ne hne with hh|hh
  · linarith [aux r s hh,neg_le_abs (b^r-b^s),pow_le_pow_right₀ hl hh.le]
  · linarith [aux s r hh,le_abs_self (b^r-b^s)]

/-- At time i+h the same pair of coarse labels occurs as at j, but
at two different lengths s and r. Work with the discrepancy vector of
the two matches rather than forming rational representatives. -/
theorem later (ht : 1 ≤ t) {h s r : ℕ} (lo : 48*t ≤ h) (hi : h ≤ 96*t)
    (hs : s ≤ 96*t) (hr : r ≤ 96*t) (hne : r ≠ s)
    (start : Rel K S (m (i+h)-m j)) (finish : Rel K S (m (j+r)-m (i+h+s))) :
    Fixes K S t (240*t) 12 (point i) := by
  let z := m (j+r)-m (i+h+s) - (A^r) (m j-m (i+h))
  have rev : Rel K S (m j - m (i+h)) := by
    have he := start.act (-1)
    simpa only [map_neg,map_one,LinearMap.neg_apply,Module.End.one_apply,neg_sub] using he
  have rel : Rel K S z := finish.sub (rev.pow r)
  refine ⟨(X^r-X^s)*X^h,z,rel,?_⟩
  intro b hb
  have hl : 1 ≤ b := by linarith [hb.low]
  have hn : 0 < b := by linarith
  have gap := power_gap hb hne
  have gap' : 0 < |b^r-b^s| := by linarith [pow_pos hn r]
  rw [map_mul,map_sub,map_pow,map_pow,map_pow,evX,abs_mul,abs_of_pos (pow_pos hn h)]
  constructor
  · have upper : |b^r-b^s| ≤ b^(96*t) := by
      rw [abs_le]
      constructor <;> linarith [pow_le_pow_right₀ hl hs,pow_le_pow_right₀ hl hr,
        pow_pos hn s,pow_pos hn r]
    have h₁ := mul_le_mul upper (pow_le_pow_right₀ hl hi) (pow_pos hn h).le
      (pow_pos hn _).le
    rw [← pow_add] at h₁
    exact h₁.trans (pow_le_pow_right₀ hl (by omega))
  · have ap : coord b ((A^r) (m j-m (i+h))) =
        b^r*(coord b (m j)-coord b (m (i+h))) := by
      have hh := act hb (X^r) (m j-m (i+h))
      simpa only [map_pow,aeval_X,evX,coord_sub] using hh
    let E := fun k => coord b (point k) - coord b (m k)
    have identity : (b^r-b^s)*b^h*coord b (point i)-coord b z =
        E (j+r)-E (i+h+s) - b^r*(E j - E (i+h)) := by
      unfold z E
      rw [coord_sub,coord_sub,ap,projected hb j r,projected hb (i+h) s,projected hb i h]
      ring
    rw [identity]
    have pair (x y : ℕ) : |E x - E y| ≤ 10 :=
      (abs_sub _ _).trans ((add_le_add (frac_bound hb x) (frac_bound hb y)).trans (by norm_num))
    have error : |E (j+r)-E (i+h+s) - b^r*(E j - E (i+h))| ≤ 20*b^r := by
      apply (abs_sub _ _).trans
      rw [abs_mul,abs_of_pos (pow_pos hn r)]
      nlinarith [pair (j+r) (i+h+s),pair j (i+h),show 1 ≤ b^r from one_le_pow₀ hl]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right error (by positivity)) ?_
    have h1 := mul_le_mul_of_nonneg_right gap (show (0:ℝ) ≤ 2^t by positivity)
    have h2 := mul_lt_mul_of_pos_left (Root_power hb ht lo) gap'
    norm_num
    nlinarith only [h1,h2,mul_pos gap' (show (0:ℝ) < 2^t by positivity)]

end
end Extensions.Pins
