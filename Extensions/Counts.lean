import Extensions.Pins

/-! One-sided counting on the actual orbit. Only two possible future
offsets are needed. This avoids passing a recurrence assumption about
the exceptional positions to the final iteration. -/
namespace Extensions.Counts
open Extensions.Separation Extensions.Orbit Extensions.Pins
open Finset
noncomputable section

def sites (a b t : ℕ) := (Icc a b).filter (fun i => i + 256*t ≤ b)
def cells (a b t : ℕ) := (sites a b t).image (label t)
def V (a b t : ℕ) := (cells a b t).card

theorem mem_sites {a b t i : ℕ} : i ∈ sites a b t ↔ a ≤ i ∧ i+256*t ≤ b := by
  simp only [sites, mem_filter,mem_Icc]
  omega

/-- A bad band at resolution r forces each r-label to have one residue
class. The relation is closed under both subtraction and the orbit shift. -/
structure Bad (a b t r : ℕ) : Prop where
  pos : 1 ≤ t
  smaller : 2*r ≤ t
  window : ∃ K S, 10 ≤ K ∧ 1800*t ≤ K*K ∧ Missing K S ∧
    ∀ i j, a ≤ i → i ≤ b → a ≤ j → j ≤ b → label r i = label r j →
    Rel K S (m i - m j)

variable {a b t r u i j h : ℕ}

theorem pair (bad : Bad a b t r) (si : i ∈ sites a b t) (sj : j ∈ sites a b t)
    (lo : 48*t ≤ h) (hi : h ≤ 96*t)
    (same : label r i = label r j) (last : label r (i+h) = label r (j+h))
    (tag : shade t i = shade t j) : label t i = label t j := by
  obtain ⟨K,S,hk,bd,hs,rel⟩ := bad.window
  rw [mem_sites] at si sj
  apply resolves bad.pos hk hs bd (rel i j (by omega) (by omega) (by omega) (by omega) same) tag
  exact ends bad.pos lo (by omega)
    (rel (i+h) (j+h) (by omega) (by omega) (by omega) (by omega) last)

/-- An occurrence participates as the start of a repeated pair. -/
def Rich (a b t r i : ℕ) := ∃ j s k : ℕ, a ≤ j ∧ j+k ≤ b ∧ i+s ≤ b ∧
  s ≤ 96*t ∧ k ≤ 96*t ∧ k ≠ s ∧ label r i = label r j ∧ label r (i+s) = label r (j+k)

def Good (a b t r i : ℕ) := ¬Rich a b t r i ∨ Rich a b t r (i+48*t)

def palette (a b t r : ℕ) : Finset (Label t) := by
  classical
  exact ((sites a b t).filter (Good a b t r)).image (label t)

theorem later_pair (bad : Bad a b t r) (si : i ∈ sites a b t) (sj : j ∈ sites a b t)
    (ri : Rich a b t r (i+48*t)) (rj : Rich a b t r (j+48*t))
    (same : label r i = label r j) (tag : shade t i = shade t j) :
    label t i = label t j := by
  obtain ⟨K,S,hk,bd,hs,rel⟩ := bad.window
  have fix (x : ℕ) (sx : x ∈ sites a b t) (rx : Rich a b t r (x+48*t)) :
      Fixes K S t (240*t) 12 (point x) := by
    obtain ⟨y,s,k,hy,hy',hx',h₁,h₂,hn,he,hf⟩ := rx
    rw [mem_sites] at sx
    exact later bad.pos le_rfl (by omega) h₁ h₂ hn
      (rel _ _ (by omega) (by omega) hy (by omega) he)
      (rel _ _ (by omega) hy' (by omega) hx' hf.symm)
  have both := difference (fix i si ri) (fix j sj rj)
  rw [mem_sites] at si sj
  exact resolves bad.pos hk hs bd
    (rel i j (by omega) (by omega) (by omega) (by omega) same) tag both

private theorem reps (t : ℕ) (s : Finset ℕ) :
    ∃ p : Label t → ℕ, ∀ x ∈ s.image (label t), p x ∈ s ∧ label t (p x)=x := by
  classical
  have he (x : Label t) : ∃ i, x ∈ s.image (label t) → i ∈ s ∧ label t i=x := by
    by_cases h : x ∈ s.image (label t)
    · obtain ⟨i,hi,e⟩ := mem_image.mp h
      exact ⟨i,fun _ => ⟨hi,e⟩⟩
    · exact ⟨0,fun hh => (h hh).elim⟩
  choose p hp using he
  exact ⟨p,hp⟩

private theorem inside (bad : Bad a b t r) (si : i ∈ sites a b t)
    (hi : h ≤ 96*t) : label r (i+h) ∈ cells a b r := by
  have := bad.smaller
  rw [mem_sites] at si
  exact mem_image.mpr ⟨_,mem_sites.mpr (by omega),rfl⟩

private theorem here (bad : Bad a b t r) (si : i ∈ sites a b t) :
    label r i ∈ cells a b r := by
  simpa only [Nat.add_zero] using inside bad si (show 0 ≤ 96*t from Nat.zero_le _)

private theorem shades : (univ : Finset Shade).card = 4 := by
  simp [Shade]

theorem crude (bad : Bad a b t r) : V a b t ≤ 4 * V a b r ^ 2 := by
  obtain ⟨p,hp⟩ := reps t (sites a b t)
  let code := fun x => (shade t (p x),label r (p x),label r (p x+48*t))
  have card : (cells a b t).card ≤
      ((univ : Finset Shade) ×ˢ cells a b r ×ˢ cells a b r).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      have h := (hp x hx).1
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨here bad h,
        inside bad h (by omega)⟩⟩
    · intro x hx y hy he
      simp only [code,Prod.mk.injEq] at he
      rw [← (hp x hx).2,← (hp y hy).2]
      exact pair bad (hp x hx).1 (hp y hy).1 le_rfl (by omega) he.2.1 he.2.2 he.1
  simpa only [card_product,shades,V,sq] using card

theorem low (bad : Bad a b t r) :
    (palette a b t r).card * t ≤ 4 * V a b r ^ 2 + 4 * V a b r * t := by
  classical
  let s := (sites a b t).filter (fun x => ¬ Rich a b t r x)
  let f := (sites a b t).filter (fun x => Rich a b t r (x+48*t))
  let H := Ico (48*t) (49*t)
  have hc : H.card=t := by rw [Nat.card_Ico]; omega
  have first : (s.image (label t)).card * t ≤ 4 * V a b r ^ 2 := by
    obtain ⟨p,hp⟩ := reps t s
    let enc := fun z : Label t × ℕ =>
      (shade t (p z.1),label r (p z.1),label r (p z.1 + z.2))
    have c : (s.image (label t) ×ˢ H).card ≤
        ((univ : Finset Shade) ×ˢ cells a b r ×ˢ cells a b r).card := by
      apply card_le_card_of_injOn enc
      · rintro ⟨x,h⟩ hx
        obtain ⟨hx',hh⟩ := mem_product.mp hx
        have si := (mem_filter.mp (hp x hx').1).1
        have hu : h < 49*t := (mem_Ico.mp hh).2
        exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨here bad si,
          inside bad si (by dsimp;omega)⟩⟩
      · rintro ⟨x,h⟩ hx ⟨y,k⟩ hy he
        simp only [mem_coe,mem_product,H,mem_Ico] at hx hy
        simp only [enc,Prod.mk.injEq] at he
        obtain ⟨si,un⟩ := mem_filter.mp (hp x hx.1).1
        have sj := (mem_filter.mp (hp y hy.1).1).1
        have e : k=h := by
          by_contra hn
          apply un
          rw [mem_sites] at si sj
          exact ⟨p y,h,k,by omega,by omega,by omega,by omega,by omega,hn,he.2.1,he.2.2⟩
        subst k
        have hxy := pair bad si sj hx.2.1 (by omega) he.2.1 he.2.2 he.1
        rw [(hp x hx.1).2,(hp y hy.1).2] at hxy
        rw [hxy]
    simpa only [card_product,hc,shades,V,sq] using c
  have second : (f.image (label t)).card ≤ 4 * V a b r := by
    obtain ⟨p,hp⟩ := reps t f
    let enc := fun x => (shade t (p x),label r (p x))
    have c : (f.image (label t)).card ≤ ((univ : Finset Shade) ×ˢ cells a b r).card := by
      apply card_le_card_of_injOn enc
      · intro x hx
        exact mem_product.mpr ⟨mem_univ _,here bad (mem_filter.mp (hp x hx).1).1⟩
      · intro x hx y hy he
        obtain ⟨si,ri⟩ := mem_filter.mp (hp x hx).1
        obtain ⟨sj,rj⟩ := mem_filter.mp (hp y hy).1
        simp only [enc,Prod.mk.injEq] at he
        rw [← (hp x hx).2,← (hp y hy).2]
        exact later_pair bad si sj ri rj he.2 he.1
    simpa only [card_product,shades,V] using c
  have incl : palette a b t r ⊆ s.image (label t) ∪ f.image (label t) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨si,gi⟩ := mem_filter.mp hi
    rcases gi with h|h
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨si,h⟩))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_filter.mpr ⟨si,h⟩))
  have h := Nat.mul_le_mul_right t ((card_le_card incl).trans (card_union_le _ _))
  rw [Nat.add_mul] at h
  exact h.trans (Nat.add_le_add first (Nat.mul_le_mul_right t second))


private theorem choice_end (top : Bad a b t r) (s : i ∈ sites a b t) (u : ℕ) :
    ∃ c : Bool, label r (i + (if c then 48*t else 48*t+48*r)) ∈ palette a b r u := by
  classical
  have sm := top.smaller
  rw [mem_sites] at s
  by_cases h : Rich a b r u (i+48*t+48*r)
  · refine ⟨true,?_⟩
    simp only [if_true]
    exact mem_image.mpr ⟨i+48*t,mem_filter.mpr ⟨mem_sites.mpr (by omega),Or.inr h⟩,rfl⟩
  · refine ⟨false,?_⟩
    simp only [Bool.false_eq_true,if_false,← Nat.add_assoc]
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_sites.mpr (by omega),Or.inl h⟩,rfl⟩

theorem upper (top : Bad a b t r) (u : ℕ) :
    V a b t ≤ 8 * V a b r * (palette a b r u).card := by
  classical
  obtain ⟨p,hp⟩ := reps t (sites a b t)
  let shift := fun c : Bool => if c then 48*t else 48*t+48*r
  have sel (x : Label t) : ∃ c : Bool, x ∈ cells a b t →
      label r (p x + shift c) ∈ palette a b r u := by
    by_cases h : x ∈ cells a b t
    · obtain ⟨c,hc⟩ := choice_end top (hp x h).1 u
      exact ⟨c,fun _ => hc⟩
    · exact ⟨false,fun he => (h he).elim⟩
  choose c hc using sel
  let code := fun x => (c x,shade t (p x),label r (p x),label r (p x + shift (c x)))
  have count : (cells a b t).card ≤ ((univ : Finset Bool) ×ˢ (univ : Finset Shade) ×ˢ
      cells a b r ×ˢ palette a b r u).card := by
    apply card_le_card_of_injOn code
    · intro x hx
      exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,
        mem_product.mpr ⟨here top (hp x hx).1,hc x hx⟩⟩⟩
    · intro x hx y hy he
      simp only [code,Prod.mk.injEq] at he
      have hend := he.2.2.2
      rw [he.1] at hend
      have small := top.smaller
      have low : 48*t ≤ shift (c y) := by unfold shift; split <;> omega
      have high : shift (c y) ≤ 96*t := by unfold shift; split <;> omega
      have e := pair top (hp x hx).1 (hp y hy).1 low high he.2.2.1 hend he.2.1
      rwa [(hp x hx).2,(hp y hy).2] at e
  simp only [card_product,card_univ,Fintype.card_bool] at count
  change V a b t ≤ 2*(4*(V a b r * _)) at count
  linarith

theorem recurrence (top : Bad a b t r) (bottom : Bad a b r u) :
    V a b t * r ≤ 128 * (V a b u ^ 4 + V a b u ^ 3 * r) := by
  calc
    _ ≤ 8 * V a b r * (palette a b r u).card * r :=
      Nat.mul_le_mul_right _ (upper top u)
    _ = 8 * V a b r * ((palette a b r u).card * r) := by ring
    _ ≤ 8 * (4 * V a b u ^ 2) * (4 * V a b u ^ 2 + 4 * V a b u * r) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ (crude bottom)) (low bottom)
    _ = _ := by ring

end
end Extensions.Counts
