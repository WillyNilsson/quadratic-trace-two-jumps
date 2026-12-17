import Extensions.Flatten

/-! Scalar readouts. Integer pairs are the only rounding witnesses.
The signed shift of the difference expression is w = i - 160 n q. -/
namespace Extensions.Offsets
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Growth
open Extensions.Measure Extensions.Annulus Extensions.Readout Extensions.Flatten
open Extensions.Separation FixedQuery.TraceFive Polynomial
noncomputable section

abbrev Pair := ℤ × ℤ
def lift (a : Pair) : Plane := (a.1,a.2)
def Below (q n : ℕ) (Y high : ℝ) (i : ℤ) :=
  |residual Y (index i q n) q n| < scaleBy (index i q n) q n * high
def Above (q n : ℕ) (Y low : ℝ) (i : ℤ) :=
  scaleBy (index i q n) q n * low < |residual Y (index i q n) q n|

def Box (q n : ℕ) (Y lo hi : ℝ) (a : Pair) :=
  (Above q n Y lo a.1 ∨ Above q n (Y*beta) lo a.2) ∧
  Below q n Y hi a.1 ∧ Below q n (Y*beta) hi a.2

def target (q n : ℕ) (Y : ℝ) := (Y/(beta^q-1)^n) • v - correction q n

theorem box_iff (q n : ℕ) (hq : 1 ≤ q) (Y lo hi : ℝ) (a : Pair) :
    Box q n Y lo hi a ↔
      lo < ‖target q n Y - lift a‖ ∧ ‖target q n Y - lift a‖ < hi := by
  have he : target q n Y - lift a =
      (Y/(beta^q-1)^n - (a.1:ℝ) - offset q n,
       (Y*beta)/(beta^q-1)^n - (a.2:ℝ) - offset q n) := by
    ext <;> simp [target,lift,v,correction] <;> ring
  rw [he,Prod.norm_def]
  simp only [Box,Above,Below,Real.norm_eq_abs,lt_max_iff,max_lt_iff,
    ← Flatten.compare_lower _ _ _ _ _ hq, ← Flatten.compare _ _ _ _ _ hq]

theorem unique {q n : ℕ} (hq : 1 ≤ q) (Y lo hi : ℝ) (hh : hi ≤ 1/2)
    {a b : Pair} (ha : Box q n Y lo hi a) (hb : Box q n Y lo hi b) : a=b := by
  have h₁ := ((box_iff q n hq Y lo hi a).mp ha).2
  have h₂ := ((box_iff q n hq Y lo hi b).mp hb).2
  have h := norm_sub_le (target q n Y - lift b) (target q n Y - lift a)
  rw [sub_sub_sub_cancel_left] at h
  have g (i : Pair) : lift i ∈ grid := ⟨_,_,rfl⟩
  have hd := sub_eq_zero.mp (discrete _ (grid.sub_mem (g a) (g b)) (by linarith))
  simpa only [lift, Prod.mk.injEq,Int.cast_inj, ← Prod.ext_iff] using hd

variable {B p q t l : ℕ} {H : ℝ}

def allowance (B p q t : ℕ) := eps q / beta^(B*(p+q+t))
def outer (l : ℕ) : ℝ := 1/(beta^l)^8

theorem initial (hq : 1 ≤ q) :
    (∃ a : Pair, Box q 0 H (-1) (allowance B p q t) a) ↔
      ∃ M ∈ grid, Tiny B p q t H M := by
  have eq (a : Pair) : Box q 0 H (-1) (allowance B p q t) a ↔
      Tiny B p q t H (lift a) := by
    have e : target q 0 H = H • v := by
      have hz : correction q 0 = 0 := by ext <;> simp [correction,offset]
      simp [target,hz]
    rw [box_iff _ _ hq, e,and_iff_right (by linarith [norm_nonneg (H • v - lift a)]),
        allowance,lt_div_iff₀ (pow_pos beta0 _)]
    rfl
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,⟨a.1,a.2,rfl⟩,(eq a).mp ha⟩
  · rintro ⟨_,⟨i,j,rfl⟩,h⟩
    exact ⟨(i,j),(eq _).mpr h⟩

theorem zero (hq : 1 ≤ q) (P : ℤ[X]) :
    (∃ a : Pair, Box q 24 (ev beta P * H) (-1) (3*eps q) a) ↔ ZeroTest q H P := by
  have eq (a : Pair) : Box q 24 (ev beta P * H) (-1) (3*eps q) a ↔
      ‖Measure.read q 24 H P - lift a - correction q 24‖ < 3*eps q := by
    have e : target q 24 (ev beta P * H) - lift a =
        Measure.read q 24 H P - lift a - correction q 24 := by
      unfold target Measure.read
      abel
    rw [box_iff _ _ hq,e]
    exact and_iff_right (by linarith [norm_nonneg (Measure.read q 24 H P - lift a - correction q 24)])
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,⟨a.1,a.2,rfl⟩,(eq a).mp ha⟩
  · rintro ⟨_,⟨i,j,rfl⟩,h⟩
    exact ⟨(i,j),(eq _).mpr h⟩

theorem annulus (hq : 1 ≤ q) :
    (∃ a : Pair, Box q 22 H (3*eps q) (outer l) a) ↔ ringTest q l H := by
  have eq (a : Pair) : Box q 22 H (3*eps q) (outer l) a ↔
      3 * eps q < ‖Measure.read q 22 H 1 - lift a - correction q 22‖ ∧
      ‖Measure.read q 22 H 1 - lift a - correction q 22‖ * (beta^l)^8 < 1 := by
    have e : target q 22 H - lift a =
        Measure.read q 22 H 1 - lift a - correction q 22 := by
      unfold target Measure.read
      rw [map_one,one_mul]
      abel
    rw [box_iff _ _ hq,e,outer,lt_div_iff₀ (pow_pos (pow_pos beta0 _) _)]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨_,⟨a.1,a.2,rfl⟩,(eq a).mp ha⟩
  · rintro ⟨_,⟨i,j,rfl⟩,h⟩
    exact ⟨(i,j),(eq _).mpr h⟩

abbrev Tuple := Pair × Pair × Pair × Pair × Pair

def Checks (B p q t l : ℕ) (H : ℝ) (a : Tuple) :=
  Box q 0 H (-1) (allowance B p q t) a.1 ∧
  Box q 24 (ev beta (gap p^24)*H) (-1) (3*eps q) a.2.1 ∧
  Box q 24 (ev beta (gap t^24)*H) (-1) (3*eps q) a.2.2.1 ∧
  Box q 24 (ev beta (defect coeff 22 p q t)*H) (-1) (3*eps q) a.2.2.2.1 ∧
  Box q 22 H (3*eps q) (outer l) a.2.2.2.2

theorem checks_unique (hq : 1000 ≤ q) (hb : Band q l) {a b : Tuple}
    (ha : Checks B p q t l H a) (hc : Checks B p q t l H b) : a=b := by
  have hp : 1 ≤ q := by omega
  have h1 : 3*eps q ≤ 1/2 := by
    nlinarith [room hp,ep q,show 1 ≤ beta^(80*q) from one_le_pow₀ beta1.le]
  have h2 : allowance B p q t ≤ 1/2 :=
    (div_le_self (ep q).le (one_le_pow₀ beta1.le)).trans (eps_lt hp).le
  have h3 : outer l ≤ 1/2 := by
    have h : (2:ℝ) ≤ beta^l := (show (2:ℝ) ≤ q by exact_mod_cast
      (show 2 ≤ q by omega)).trans hb.1
    exact one_div_le_one_div_of_le (by norm_num)
      (h.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ beta^l) (show 1 ≤ 8 by decide)))
  exact Prod.ext (unique hp _ _ _ h2 ha.1 hc.1)
    (Prod.ext (unique hp _ _ _ h1 ha.2.1 hc.2.1)
    (Prod.ext (unique hp _ _ _ h1 ha.2.2.1 hc.2.2.1)
    (Prod.ext (unique hp _ _ _ h1 ha.2.2.2.1 hc.2.2.2.1)
      (unique hp _ _ _ h3 ha.2.2.2.2 hc.2.2.2.2))))

end
end Extensions.Offsets
