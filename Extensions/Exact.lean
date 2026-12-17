import Extensions.Supply

/-! The exact square test on the actual quadratic orbit, for every
nonnegative input. No missing return or primitive modulus hypothesis. -/
namespace Extensions.Exact
open Extensions.Lattice Extensions.Quadratic Extensions.Counts Extensions.Orbit
open Extensions.Certificate Extensions.Amplify Extensions.Shadow Extensions.Bridge
open Extensions.Scales Extensions.Supply Finset
noncomputable section

def precision (L q : ℕ) : ℝ := 1 / 2^(L*q)

def parameter (L x : ℕ) : ℕ := 1000 + 544*5354228880^44 + x^2 + 2*L

theorem large {L x q : ℕ} (h : parameter L x < q) : Big q ∧ x^2 < q := by
  unfold parameter at h
  have pq : 1 ≤ q := by omega
  have h' : (544:ℕ)*5354228880^44 < q^4 := lt_of_lt_of_le (by omega)
    (show q ≤ q^4 by simpa using Nat.pow_le_pow_right pq (show (1:ℕ) ≤ 4 by decide))
  refine ⟨⟨by omega,?_⟩,by omega⟩
  unfold scale
  exact_mod_cast h'

theorem cost (q : ℕ) (hq : 1 ≤ q) : loss q ≤ 2^(133*q) := by
  have h1 : (1:ℝ) ≤ 10^q := one_le_pow₀ (by norm_num)
  have h2 : (2:ℝ)*factor q ≤ 2^(6*q) := by
    calc
      _ ≤ 4 * (10:ℝ)^q := by unfold factor;linarith
      _ ≤ 4^q * (16:ℝ)^q := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hq
        · exact pow_le_pow_left₀ (by norm_num) (by norm_num) q
      _ = _ := by rw [← mul_pow,pow_mul (2:ℝ) 6]; norm_num
  have h3 := pow_le_pow_left₀ (by unfold factor;positivity) h2 22
  unfold loss
  calc
    2*((2*factor q)^22-1) ≤ (2:ℝ)*(2^(6*q))^22 := by linarith
    _ = 2^((6*q)*22+1) := by rw [pow_succ' (2:ℝ) ((6*q)*22),pow_mul (2:ℝ) (6*q)]
    _ ≤ (2:ℝ)^(133*q) := pow_le_pow_right₀ (by norm_num) (by omega)

theorem precise {L x q K : ℕ} {u : Plane} (hq : 1 ≤ q) (hi : q ≤ 2*K)
    (h : ‖u‖ * (2:ℝ)^(parameter L x * K) < 1) :
    loss q * ‖u‖ < precision L q := by
  have he : 133*q + L*q ≤ parameter L x * K := by
    have hu := Nat.mul_le_mul_left (133+L) hi
    have hv := Nat.mul_le_mul_right K
      (show 2*(133+L) ≤ parameter L x by unfold parameter;omega)
    nlinarith
  unfold precision
  rw [lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 2^(133*q)*‖u‖ * 2^(L*q) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (cost q hq)
        (norm_nonneg _)) (by positivity)
    _ = ‖u‖ * 2^(133*q+L*q) := by rw [pow_add];ring
    _ ≤ ‖u‖ * 2^(parameter L x * K) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) he) (norm_nonneg _)
    _ < _ := h

/-- Bounded version with the offsets needed for the eventual sparse language.
The exact lattice conditions are the ones in Bridge, with lower and upper
cutoffs on the underlying exponents and the tested modulus. -/
def Sample (L T p q t : ℕ) : Prop :=
  Big q ∧ p ≤ 16*q^2 ∧ t ≤ 16*q^2 ∧ L*q ≤ T ∧ q ≤ T ∧
  ∃ (l k : ℕ) (f g : Fin 22 → Fin q) (U z : Plane),
    T ≤ l ∧ l < k ∧ k ≤ 258*T ∧ signal q (base l k) f g ≠ 0 ∧ U ∈ grid ∧
    ‖signal q (base l k) f g • v - U‖ < precision L q ∧
    Lift q U z ∧ ‖z‖ * (q:ℝ)^11 < 2 ∧ tests A grid U coeff 22 p q t

theorem reading {L T p q t : ℕ} (h : Sample L T p q t) :
    Reading (precision L) p q t := by
  obtain ⟨hb,hp,ht,_,_,l,k,f,g,U,z,_,hl,_,rest⟩ := h
  exact ⟨hb,hp,ht,l,k,f,g,U,z,hl,rest⟩

theorem realize {L T x q K : ℕ} (hK : parameter L x ≤ K)
    (hT : parameter L x*K ≤ T) (hk : K < q) (hi : q ≤ 2*K)
    (seed : ∃ l k : ℕ, T ≤ l ∧ l < k ∧ k ≤ 258*T ∧ distinct q (m k-m l) ∧
      ‖base l k • v - (m k-m l)‖ * (2:ℝ)^(parameter L x*K) < 1) :
    Sample L T (q*x) q (q*x^2) := by
  obtain ⟨l,k,hl,hlk,hk',sep,tiny⟩ := seed
  obtain ⟨hb,hx⟩ := large (lt_of_le_of_lt hK hk)
  have hq : 1 ≤ q := by omega
  have hm := grid.sub_mem (integral_m k) (integral_m l)
  obtain ⟨f,g,hfg,z,hz,hbound⟩ := amplify q hb.1 _ hm sep
  have hu := grid.sub_mem (word_integral _ hm 22 f) (word_integral _ hm 22 g)
  have close := lt_of_le_of_lt (error q (base l k) (m k-m l) f g)
    (precise hq hi tiny)
  have hnon : signal q (base l k) f g ≠ 0 := by
    intro he
    rw [he,zero_smul,zero_sub,norm_neg] at close
    have p : precision L q ≤ 1 := one_div_le_one_div_of_le (by norm_num)
      (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
    have hzero := discrete _ hu (close.trans_le p)
    exact hfg (unique_word hq _ hm sep 22 f g 0 grid.zero_mem (by rw [hzero,map_zero]))
  have hroom : 2*K ≤ T :=
    (Nat.mul_le_mul_right K (show 2 ≤ parameter L x by unfold parameter;omega)).trans hT
  have hroom' : L*q ≤ T := calc
    _ ≤ L*(2*K) := Nat.mul_le_mul_left L hi
    _ = (2*L)*K := by ring
    _ ≤ _ := (Nat.mul_le_mul_right K
      (show 2*L ≤ parameter L x by unfold parameter;omega)).trans hT
  have hx' : x ≤ q := by nlinarith
  exact ⟨hb,by nlinarith,by nlinarith,hroom',hi.trans hroom,
    l,k,f,g,_,z,hl,hlk,hk',hnon,hu,close,hz,hbound,genuine _ hu q x⟩

def Bounded (L T x b : ℕ) : Prop :=
  ∃ i j k : ℕ, i < 1000 ∧ j < 1000 ∧ k < 1000 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ p y t : ℕ,
    Sample L T (p+i*x) (y+i) (t+i*b) ∧ Sample L T (p+j*x) (y+j) (t+j*b) ∧
    Sample L T (p+k*x) (y+k) (t+k*b)

theorem forget {L T x b : ℕ} (h : Bounded L T x b) : Accept (precision L) x b := by
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk,p,y,t,a,c,d⟩ := h
  exact ⟨i,j,k,hi,hj,hk,hij,hik,hjk,p,y,t,reading a,reading c,reading d⟩

theorem complete (L x : ℕ) : Bounded L (horizon (parameter L x)) x (x^2) := by
  obtain ⟨K,hK,big,hT,S,many,h⟩ :=
    supply (parameter L x) (by unfold parameter;omega)
  obtain ⟨y,i,j,k,hi,hj,hk,hij,hik,hjk,si,sj,sk⟩ :=
    select_block (2*K) S (by omega) many (fun q hq => (h q hq).2.1)
  have get (r : ℕ) (hr : y+r ∈ S) :
      Sample L (horizon (parameter L x)) (y*x+r*x) (y+r) (y*x^2+r*x^2) := by
    obtain ⟨lo,up,seed⟩ := h _ hr
    rw [← add_mul, ← add_mul]
    exact realize hK hT lo up seed
  exact ⟨i,j,k,hi,hj,hk,hij,hik,hjk,y*x,y,y*x^2,get i si,get j sj,get k sk⟩

theorem bounded_iff (L x b : ℕ) :
    Bounded L (horizon (parameter L x)) x b ↔ x^2=b := by
  exact ⟨fun h => Bridge.sound (forget h),fun he => he ▸ complete L x⟩

/-- No hypothesis on return supply, and no horizon in the test. -/
theorem accept_iff (L x b : ℕ) : Accept (precision L) x b ↔ x^2=b := by
  exact ⟨Bridge.sound,fun he => he ▸ forget (complete L x)⟩

end
end Extensions.Exact
