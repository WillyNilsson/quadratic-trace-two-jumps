import Extensions.Amplify

/-! From a primitive residue to a three-modulus square certificate.
No field assumption on the residue ring. This matters for prime powers. -/
namespace Extensions.Certificate
open Extensions.Lattice Extensions.Quadratic Extensions.Amplify Polynomial
noncomputable section

section
variable {R : Type} [CommRing R]

/-- At the root u corresponding to γ the left functional on the lattice
is y + (u - 5)x. We use floors only to recover integer coordinates. -/
def reduce (u : R) (v : Plane) : R :=
  (⌊v.2⌋ : R) + (u-5)*(⌊v.1⌋ : R)

private theorem pair (u : R) (i j : ℤ) :
    reduce u ((i : ℝ),(j : ℝ)) = (j : R) + (u-5)*(i : R) := by
  simp [reduce]

private theorem reduce_sub (u : R) (v w : Plane) (hv : v ∈ grid) (hw : w ∈ grid) :
    reduce u (v-w) = reduce u v - reduce u w := by
  obtain ⟨i,j,rfl⟩ := hv
  obtain ⟨k,l,rfl⟩ := hw
  have he : ((i : ℝ),(j : ℝ)) - ((k : ℝ),(l : ℝ)) =
      (((i-k : ℤ) : ℝ), ((j-l : ℤ) : ℝ)) := by ext <;> simp
  rw [he, pair, pair, pair, Int.cast_sub, Int.cast_sub]
  ring

private theorem reduce_A (u : R) (root : u^2+5=5*u) (v : Plane) (hv : v ∈ grid) :
    reduce u (A v) = u * reduce u v := by
  obtain ⟨i,j,rfl⟩ := hv
  have he : A ((i : ℝ),(j : ℝ)) = ((j : ℝ), ((-5*i+5*j : ℤ) : ℝ)) := by simp [A]
  rw [he, pair, pair]
  push_cast
  linear_combination -(i : R) * root

private theorem powers (n : ℕ) {v : Plane} (hv : v ∈ grid) :
    (A^n) v ∈ grid := by
  simpa only [map_pow, aeval_X] using stable A grid integral (X^n) v hv

private theorem reduce_pow (u : R) (root : u^2+5=5*u)
    (n : ℕ) {v : Plane} (hv : v ∈ grid) :
    reduce u ((A^n) v) = u^n * reduce u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' A, Module.End.mul_apply, reduce_A u root _ (powers _ hv), ih,
        pow_succ' u, mul_assoc]

/-- A primitive prime-power witness implies the orbit condition used
by the amplification theorem. -/
theorem orbit (q : ℕ) (u : R) (root : u^2+5=5*u) (period : u^q=1)
    (units : ∀ i j : Fin q, i ≠ j → IsUnit (u^i.val-u^j.val))
    (M : Plane) (hM : M ∈ grid) (visible : reduce u M ≠ 0) : distinct q M := by
  intro i j w hw h
  have he := congrArg (reduce u) h
  rw [D, LinearMap.sub_apply, Module.End.one_apply,
    reduce_sub _ _ _ (powers _ hM) (powers _ hM),
    reduce_sub _ _ _ (powers _ hw) hw, reduce_pow u root _ hM, reduce_pow u root _ hM,
    reduce_pow u root _ hw, period, one_mul, sub_self, ← sub_mul] at he
  by_contra hn
  have hunit := units i j hn
  exact visible (hunit.mul_right_inj.mp (he.trans (mul_zero _).symm))

end

/-- Only finite modular and integer-coordinate information about the input.
The arithmetic in the proof never assumes a bound on a torsion order. -/
def Seed (q : ℕ) (M : Plane) : Prop :=
  M ∈ grid ∧ ∃ (R : Type) (_ : CommRing R) (u : R),
    u^2+5=5*u ∧ u^q=1 ∧
    (∀ i j : Fin q, i ≠ j → IsUnit (u^i.val-u^j.val)) ∧ reduce u M ≠ 0

def Big (q : ℕ) : Prop := 2 ≤ q ∧ 544 * (scale : ℝ)^44 < (q : ℝ)^4

/-- This predicate records the *exact lattice* gate, prior to translation
into the unary language. It refers to neither a square nor an order. -/
def Gate (p q t : ℕ) : Prop :=
  Big q ∧ p ≤ 16*q^2 ∧ t ≤ 16*q^2 ∧
  ∃ M z : Plane, M ∈ grid ∧ Lift q M z ∧ tests A grid M coeff 22 p q t

theorem sound {p q t : ℕ} (h : Gate p q t) : p^2=q*t := by
  obtain ⟨⟨hq,hb⟩,hp,ht,M,z,hM,hz,he⟩ := h
  exact one_modulus M z p q t hM (by omega) hp ht hb hz he

/-- Explicit provenance of the amplified witness, with the original q^-11
estimate before relaxing it for the annulus. -/
theorem produce (q x : ℕ) (h : Big q) (M : Plane) (hs : Seed q M) :
    ∃ f g : Fin 22 → Fin q, f ≠ g ∧
    let m := word q M 22 f - word q M 22 g
    ∃ z, m ∈ grid ∧ Lift q m z ∧ ‖z‖ * (q:ℝ)^11 < 2 ∧
      tests A grid m coeff 22 (q*x) q (q*x^2) := by
  obtain ⟨hM,R,inst,u,hr,hu,hunit,hv⟩ := hs
  obtain ⟨f,g,hfg,z,hz,hbound⟩ := amplify q h.1 M hM (orbit q u hr hu hunit M hM hv)
  have hi := grid.sub_mem (word_integral M hM 22 f) (word_integral M hM 22 g)
  exact ⟨f,g,hfg,z,hi,hz,hbound,genuine _ hi q x⟩

theorem complete (q x : ℕ) (h : Big q) (hx : x^2 ≤ q) (M : Plane) (hs : Seed q M) :
    Gate (q*x) q (q*x^2) := by
  obtain ⟨f,g,_,z,hi,hz,_,he⟩ := produce q x h M hs
  have hx' : x ≤ q := by nlinarith
  refine ⟨h,?_,?_,_,z,hi,hz,he⟩
  · nlinarith
  · nlinarith

def triple (x b i j k : ℕ) : Prop :=
  ∃ p y t : ℕ,
    Gate (p+i*x) (y+i) (t+i*b) ∧ Gate (p+j*x) (y+j) (t+j*b) ∧
    Gate (p+k*x) (y+k) (t+k*b)

/-- A finite collection of seeds implies both directions of the exact
three-point square test. The seed restriction is only used for existence. -/
theorem square_iff (x b i j k y₀ : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (supply : ∀ r, r=i ∨ r=j ∨ r=k →
      Big (y₀+r) ∧ x^2 ≤ y₀+r ∧ ∃ M, Seed (y₀+r) M) :
    triple x b i j k ↔ x^2=b := by
  constructor
  · rintro ⟨p,y,t,hi,hj,hk⟩
    have H := Period.interpolate p t y x b i j k
      (by exact_mod_cast hij) (by exact_mod_cast hik) (by exact_mod_cast hjk)
      (by exact_mod_cast sound hi) (by exact_mod_cast sound hj) (by exact_mod_cast sound hk)
    exact_mod_cast H
  · rintro rfl
    have get (r : ℕ) (hr : r=i ∨ r=j ∨ r=k) :
        Gate (y₀*x+r*x) (y₀+r) (y₀*x^2+r*x^2) := by
      obtain ⟨hb,hx,M,hs⟩ := supply r hr
      rw [← add_mul, ← add_mul]
      exact complete _ x hb hx M hs
    exact ⟨y₀*x,y₀,y₀*x^2,get i (by simp),get j (by simp),get k (by simp)⟩

end
end Extensions.Certificate
