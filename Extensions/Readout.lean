import Extensions.Annulus

/-! No matrix congruence, ideal or torsion point in the measured test.
Every real vector quantified in it is an integer pair. The sole real
base is the positive dominant root. -/
namespace Extensions.Readout
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Amplify
open Extensions.Bridge Extensions.Supply Extensions.Exact Extensions.Scales
open Extensions.Growth Extensions.Measure Extensions.Annulus FixedQuery.TraceFive
open Polynomial
noncomputable section

def Observed (B T p q t : ℕ) :=
  Certificate.Big q ∧ 1000 ≤ q ∧ q ≤ T ∧
  ∃ l : ℕ, Band q l ∧ (p : ℝ) ≤ (beta^l)^2 ∧ (t : ℝ) ≤ (beta^l)^2 ∧
  ∃ (s k : ℕ) (f g : Fin 22 → Fin q), s<k ∧ k ≤ 258*T ∧
   let H := signal q (base s k) f g
   (∃ M ∈ grid, Tiny B p q t H M) ∧
   ZeroTest q H (gap p^24) ∧ ZeroTest q H (gap t^24) ∧
   ZeroTest q H (defect coeff 22 p q t) ∧ ringTest q l H

def Square (B T x b : ℕ) := ∃ i j k : ℕ,
  i < 1000 ∧ j < 1000 ∧ k < 1000 ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
  ∃ p y t : ℕ,
    Observed B T (p+i*x) (y+i) (t+i*b) ∧
    Observed B T (p+j*x) (y+j) (t+j*b) ∧
    Observed B T (p+k*x) (y+k) (t+k*b)

variable {B T p q t l x b : ℕ} {M : Plane} {H : ℝ}

theorem close (tiny : Tiny B p q t H M) : ‖H • v - M‖ < eps q :=
  lt_of_le_of_lt (le_mul_of_one_le_right (norm_nonneg _)
    (show 1 ≤ beta^(B*(p+q+t)) from one_le_pow₀ beta1.le)) tiny

theorem three (bud : Budget B) (hq : 1000 ≤ q) (hm : M ∈ grid)
    (tiny : Tiny B p q t H M) :
    (ZeroTest q H (gap p^24) ∧ ZeroTest q H (gap t^24) ∧
      ZeroTest q H (defect coeff 22 p q t)) ↔ tests A grid M coeff 22 p q t := by
  have check (P : ℤ[X]) (h : OneOf p q t P) :=
    zero_iff (show 48 ≤ q by omega) H P M hm (perturb tiny (bud p q t (by omega) P h))
  exact and_congr (check _ (Or.inl rfl)) (and_congr (check _ (Or.inr (Or.inl rfl)))
    (check _ (Or.inr (Or.inr rfl))))

theorem sound (bud : Budget B) (h : Observed B T p q t) : p^2=q*t := by
  obtain ⟨hb,hq,_,l,bl,hp,ht,s,k,f,g,_,_,⟨U,hu,tiny⟩,hp',ht',he,hr⟩ := h
  have exactTests := (three bud hq hu tiny).mp ⟨hp',ht',he⟩
  obtain ⟨z,hz⟩ := Annulus.sound hq bl (close tiny) hr
  have lim : (beta^l)^2 ≤ 16*(q : ℝ)^2 := by
    refine le_trans (pow_le_pow_left₀ (pow_pos beta0 l).le bl.2 2) ?_
    apply le_of_eq
    ring
  exact one_modulus U z p q t hu (by omega)
    (by exact_mod_cast hp.trans lim) (by exact_mod_cast ht.trans lim) hb.2 hz exactTests

theorem sound_square (bud : Budget B) (h : Square B T x b) : x^2=b := by
  obtain ⟨i,j,k,_,_,_,hij,hik,hjk,p,y,t,hi,hj,hk⟩ := h
  have E := Period.interpolate p t y x b i j k
    (by exact_mod_cast hij) (by exact_mod_cast hik) (by exact_mod_cast hjk)
    (by exact_mod_cast sound bud hi) (by exact_mod_cast sound bud hj)
    (by exact_mod_cast sound bud hk)
  exact_mod_cast E

def demand (B x : ℕ) := 2*(B*(x+x^2+1)+100)

private theorem convert_precision (near : ‖H • v - M‖ < precision (demand B x) q) :
    Tiny B (q*x) q (q*x^2) H M := by
  unfold Tiny eps
  unfold precision at near
  rw [lt_div_iff₀ (by positivity)] at near
  rw [lt_div_iff₀ (pow_pos beta0 _),mul_assoc, ← pow_add]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left _ (norm_nonneg _)) near
  rw [show demand B x*q=2*(B*(q*x+q+q*x^2)+100*q) by unfold demand;ring,pow_mul (2:ℝ) 2]
  exact pow_le_pow_left₀ beta0.le (by norm_num;exact Separation.major.high) _

theorem realize (bud : Budget B) (hq : 1000 ≤ q) (hx : x^2 ≤ q)
    (data : Sample (demand B x) T (q*x) q (q*x^2)) :
    Observed B T (q*x) q (q*x^2) := by
  obtain ⟨hb,_,_,_,htop,s,k,f,g,U,z,_,hl,hk,_,hu,hnear,hz,hbound,he⟩ := data
  obtain ⟨j,hbnd⟩ := band q (by omega)
  have tiny := convert_precision hnear
  have ze := (three bud hq hu tiny).mpr he
  have hd : (q:ℝ)^2 ≤ (beta^j)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hbnd.1 2
  have hu₁ : q*x ≤ q^2 := by nlinarith
  have hu₂ : q*x^2 ≤ q^2 := by nlinarith
  refine ⟨hb,hq,htop,j,hbnd,le_trans ?_ hd,le_trans ?_ hd,s,k,f,g,hl,hk,
    ⟨U,hu,tiny⟩,ze.1,ze.2.1,ze.2.2,Annulus.complete hq hbnd (close tiny) hu hz hbound⟩
  · exact_mod_cast hu₁
  · exact_mod_cast hu₂

def ceiling (B x : ℕ) := horizon (parameter (demand B x) x)

theorem measured (bud : Budget B) (x : ℕ) : Square B (ceiling B x) x (x^2) := by
  let L := demand B x
  let R := parameter L x
  obtain ⟨K,hK,big,hT,S,many,h⟩ := supply R (by unfold R parameter;omega)
  obtain ⟨y,i,j,k,hi,hj,hk,hij,hik,hjk,si,sj,sk⟩ :=
    select_block (2*K) S (by omega) many (fun q hq => (h q hq).2.1)
  have get (r : ℕ) (hr : y+r ∈ S) :
      Observed B (ceiling B x) (y*x+r*x) (y+r) (y*x^2+r*x^2) := by
    obtain ⟨lo,up,seed⟩ := h _ hr
    rw [← add_mul, ← add_mul]
    exact realize bud (by omega) ((large (lt_of_le_of_lt hK lo)).2.le)
      (Exact.realize hK hT lo up seed)
  exact ⟨i,j,k,hi,hj,hk,hij,hik,hjk,y*x,y,y*x^2,get i si,get j sj,get k sk⟩

theorem measured_iff : ∃ B, ∀ x b : ℕ,
    (∃ T, Square B T x b) ↔ x^2=b := by
  obtain ⟨B,h⟩ := budget
  refine ⟨B,fun x b => ⟨?_,?_⟩⟩
  · rintro ⟨T,ht⟩
    exact sound_square h ht
  · rintro rfl
    exact ⟨_,measured h x⟩

end
end Extensions.Readout
