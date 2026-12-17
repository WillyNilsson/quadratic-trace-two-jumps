import Extensions.Certificate

/-! Rigidity §§3–5. Uniform denominator clearing in a large ideal.
The finite quotient is never used for division. B σ bounds both each
short power and the corresponding displacement at the embedding σ. -/
namespace Extensions.Representatives

open Finset
noncomputable section

variable {R S : Type} [CommRing R] [Fintype S]

structure Window (R S : Type) [CommRing R] [Fintype S] where
  J : Ideal R
  emb : S → R →+* ℂ
  B : S → ℝ
  ge : ∀ s, 1 ≤ B s
  lower : ∀ x ∈ J, x ≠ 0 → (∏ s, 24 * B s ^ 4) < ∏ s, ‖emb s x‖

variable (W : Window R S)

/-- A pair of endpoint label representatives u,v, a multiplier b and
a displacement c consistent modulo the common bad ideal. -/
structure Move (u v b c : R) : Prop where
  modJ : v - b*u - c ∈ W.J
  mult : ∀ s, ‖W.emb s b‖ ≤ W.B s
  disp : ∀ s, ‖W.emb s c‖ ≤ W.B s

structure Rep (u n d : R) (bound : S → ℝ) : Prop where
  num : ∀ s, ‖W.emb s n‖ ≤ bound s
  den : ∀ s, ‖W.emb s d‖ ≤ 2*W.B s
  nz : ∀ s, W.emb s d ≠ 0
  modJ : n-d*u ∈ W.J

def initial (u n d : R) := Rep W u n d (fun s => 4*W.B s^2)
def shifted (u n d : R) := Rep W u n d (fun s => 6*W.B s^3)

private theorem small {x : R} (h : x ∈ W.J)
    (bound : ∀ s, ‖W.emb s x‖ ≤ 24*W.B s^4) : x=0 := by
  by_contra hn
  exact (not_lt_of_ge (prod_le_prod (fun s _ => norm_nonneg _) (fun s _ => bound s)))
    (W.lower x h hn)

variable {W} {u v b c b' c' n d n' d' : R}

/-- A label pair and length determine the displacement. -/
theorem unique_displacement (a : Move W u v b c) (a' : Move W u v b c') :
    c = c' := by
  apply sub_eq_zero.mp
  apply small W
  · convert W.J.sub_mem a'.modJ a.modJ using 1
    ring
  · intro s
    rw [map_sub]
    apply (norm_sub_le _ _).trans
    have hg := W.ge s
    have hpow := pow_le_pow_right₀ hg (show 1 ≤ 4 by decide)
    rw [pow_one] at hpow
    linarith [a.disp s,a'.disp s]

/-- Produce BOTH presentations using the two actual moves at different
lengths. No hypothesis asserts that the difference of powers is a unit. -/
theorem repeated (a : Move W u v b c) (a' : Move W u v b' c')
    (diff : ∀ s, W.emb s b ≠ W.emb s b') :
    initial W u (c'-c) (b-b') ∧
    initial W v (b*(c'-c)+c*(b-b')) (b-b') := by
  have num (s : S) : ‖W.emb s (c'-c)‖ ≤ 2*W.B s := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith [a.disp s,a'.disp s])
  have den (s : S) : ‖W.emb s (b-b')‖ ≤ 2*W.B s := by
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by linarith [a.mult s,a'.mult s])
  have nz (s : S) : W.emb s (b-b') ≠ 0 := by
    rw [map_sub]
    exact sub_ne_zero.mpr (diff s)
  have he : c'-c-(b-b')*u ∈ W.J := by
    convert W.J.sub_mem a.modJ a'.modJ using 1
    ring
  refine ⟨⟨?_,den,nz,he⟩,⟨?_,den,nz,?_⟩⟩
  · intro s
    nlinarith [num s,W.ge s]
  · intro s
    rw [map_add,map_mul,map_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have h := mul_le_mul (a.mult s) (num s) (norm_nonneg _) (by linarith [W.ge s])
    have h' := mul_le_mul (a.disp s) (den s) (norm_nonneg _) (by linarith [W.ge s])
    nlinarith
  · convert W.J.sub_mem (W.J.mul_mem_left b he) (W.J.mul_mem_left (b-b') a.modJ) using 1
    ring

theorem propagate (r : initial W u n d) (a : Move W u v b c) :
    shifted W v (b*n+c*d) d := by
  refine ⟨?_,r.den,r.nz,?_⟩
  · intro s
    rw [map_add,map_mul,map_mul]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul]
    have hg := W.ge s
    have h := mul_le_mul (a.mult s) (r.num s) (norm_nonneg _) (by linarith)
    have h' := mul_le_mul (a.disp s) (r.den s) (norm_nonneg _) (by linarith)
    have hpow := pow_le_pow_right₀ hg (show 2 ≤ 3 by decide)
    nlinarith
  · convert W.J.sub_mem (W.J.mul_mem_left b r.modJ) (W.J.mul_mem_left d a.modJ) using 1
    ring

theorem include_initial (r : initial W u n d) : shifted W u n d := by
  refine ⟨?_,r.den,r.nz,r.modJ⟩
  intro s
  nlinarith [r.num s,pow_le_pow_right₀ (W.ge s) (show 2 ≤ 3 by decide)]

/-- Independence of a fraction even if two unrelated blocks supplied
different repeated pairs and then moved them by different distances. -/
theorem independent (r : shifted W u n d) (r' : shifted W u n' d') : n*d'=n'*d := by
  apply sub_eq_zero.mp
  apply small W
  · convert W.J.sub_mem (W.J.mul_mem_left d' r.modJ) (W.J.mul_mem_left d r'.modJ) using 1
    ring
  · intro s
    rw [map_sub,map_mul,map_mul]
    apply (norm_sub_le _ _).trans
    rw [norm_mul,norm_mul]
    have h := mul_le_mul (r.num s) (r'.den s) (norm_nonneg _)
      (by have := W.ge s; positivity)
    have h' := mul_le_mul (r'.num s) (r.den s) (norm_nonneg _)
      (by have := W.ge s; positivity)
    nlinarith

theorem transport (r : initial W u n d) (r' : shifted W v n' d')
    (a : Move W u v b c) (s : S) :
    W.emb s n' / W.emb s d' = W.emb s b * (W.emb s n / W.emb s d) + W.emb s c := by
  have h := congrArg (W.emb s) (independent r' (propagate r a))
  simp only [map_mul,map_add] at h
  rw [← mul_div_assoc, div_add' _ _ _ (r.nz s)]
  exact (div_eq_div_iff (r'.nz s) (r.nz s)).mpr h


/-- The nonexceptional rich-site estimate for a single embedding.
The inputs are the two endpoint bounds, the actual residues/rounding
errors at the three sites, and the spectral contraction in one direction.
The endpoint distances need not agree. -/
theorem rich {w a f : R} (left : initial W u n d)
    (right : initial W w n' d') (step : Move W u v b c)
    (whole : Move W u w (a*b) (a*c+f)) (s : S)
    (gj gi gk : ℂ)
    (move₁ : W.emb s c = W.emb s b * gj - gi)
    (move₂ : W.emb s f = W.emb s a * gi - gk)
    (δ F : ℝ) (hd : 0 ≤ δ)
    (side : (‖W.emb s b‖ ≤ δ ∧ ‖W.emb s n / W.emb s d + gj‖ ≤ F) ∨
      (1 ≤ δ * ‖W.emb s a‖ ∧ ‖W.emb s n' / W.emb s d' + gk‖ ≤ F)) :
    ‖W.emb s (b*n+c*d) / W.emb s d + gi‖ ≤ δ*F := by
  have mid := transport left (propagate left step) step s
  rw [mid, move₁]
  have hmid : W.emb s b * (W.emb s n / W.emb s d) + (W.emb s b * gj - gi) + gi =
      W.emb s b * (W.emb s n / W.emb s d + gj) := by ring
  rw [hmid]
  rcases side with ⟨hb,hj⟩|⟨ha,hk⟩
  · rw [norm_mul]
    exact mul_le_mul hb hj (norm_nonneg _) hd
  · have eq := transport left (include_initial right) whole s
    rw [map_mul,map_add,map_mul,move₁,move₂] at eq
    have link : W.emb s a * (W.emb s b * (W.emb s n / W.emb s d + gj)) =
        W.emb s n' / W.emb s d' + gk := by rw [eq]; ring
    calc
      _ = 1 * ‖W.emb s b * (W.emb s n / W.emb s d + gj)‖ := (one_mul _).symm
      _ ≤ δ * ‖W.emb s a‖ * ‖W.emb s b * (W.emb s n / W.emb s d + gj)‖ :=
        mul_le_mul_of_nonneg_right ha (norm_nonneg _)
      _ = δ * ‖W.emb s n' / W.emb s d' + gk‖ := by rw [← link,norm_mul (W.emb s a),mul_assoc]
      _ ≤ δ * F := mul_le_mul_of_nonneg_left hk hd

end
end Extensions.Representatives
