import Extensions.Readout

/-! A bounded arithmetic search. The depth and initial shift of the
exponential cap are constants, independent of both query arguments. -/
namespace Extensions.Cap
open Extensions.Readout Extensions.Scales Extensions.Growth Extensions.Exact
open FixedQuery.TraceFive
noncomputable section

def nextSize (i : ℕ) := ⌊beta^i⌋₊

def tower (x : ℕ) : ℕ → ℕ
  | 0 => x
  | h+1 => nextSize (tower x h)

theorem two (i : ℕ) : 2^i ≤ nextSize i := by
  apply Nat.le_floor
  push_cast
  exact pow_le_pow_left₀ (by norm_num) (by linarith [beta3]) i

theorem next_iff (z w : ℕ) :
    nextSize z = w ↔
      (w:ℝ)*beta^w ≤ beta^(w+z) ∧ beta^(w+z) < (w:ℝ)*beta^w + beta^w := by
  have hp := pow_pos beta0 w
  rw [nextSize,Nat.floor_eq_iff (pow_nonneg beta0.le _),pow_add,mul_comm (beta^w),
    show (w:ℝ)*beta^w + beta^w = ((w:ℝ)+1)*beta^w by ring,
    mul_le_mul_iff_left₀ hp,mul_lt_mul_iff_left₀ hp]

private theorem inc (z : ℕ) : z ≤ nextSize z :=
  (Nat.lt_two_pow_self.le).trans (two z)

private theorem add_cap (z : ℕ) : z+z ≤ nextSize z := by
  apply le_trans _ (two z)
  induction z with
  | zero => norm_num
  | succ z ih =>
    rw [pow_succ]
    by_cases h : z=0
    · subst z;norm_num
    · omega

private theorem mul_cap (z : ℕ) : z*z ≤ nextSize (nextSize z) := by
  calc
    _ ≤ 2^z * 2^z := Nat.mul_le_mul Nat.lt_two_pow_self.le Nat.lt_two_pow_self.le
    _ = 2^(z+z) := (pow_add _ _ _).symm
    _ ≤ 2^nextSize z := Nat.pow_le_pow_right (by decide) (add_cap z)
    _ ≤ _ := two _

private theorem both {x y i j : ℕ} (a : x ≤ y) (b : i ≤ j) :
    tower x i ≤ tower y j := by
  have hi : tower x i ≤ tower y i := by
    clear b
    induction i with
    | zero => exact a
    | succ i ih =>
      rw [tower,tower]
      exact Nat.floor_mono (pow_le_pow_right₀ beta1.le ih)
  have he : Monotone (tower y) := monotone_nat_of_le_succ (fun _ => inc _)
  exact hi.trans (he b)

def Covered (f : ℕ → ℕ) := ∃ h c : ℕ, ∀ x : ℕ, f x ≤ tower (x+c) h

variable {f g : ℕ → ℕ}

theorem fixed (c : ℕ) : Covered (fun _ => c) := ⟨0,c,fun _ => Nat.le_add_left _ _⟩
theorem argument : Covered (fun x => x) := ⟨0,0,fun _ => le_rfl⟩

private theorem common (a : Covered f) (b : Covered g) :
    ∃ h c : ℕ, ∀ x, f x ≤ tower (x+c) h ∧ g x ≤ tower (x+c) h := by
  obtain ⟨i,u,hi⟩ := a
  obtain ⟨j,v,hj⟩ := b
  exact ⟨i+j,u+v,fun x => ⟨(hi x).trans (both (by omega) (by omega)),
    (hj x).trans (both (by omega) (by omega))⟩⟩

theorem Covered.add (a : Covered f) (b : Covered g) : Covered (fun x => f x + g x) := by
  obtain ⟨h,c,hc⟩ := common a b
  exact ⟨h+1,c,fun x => (Nat.add_le_add (hc x).1 (hc x).2).trans (add_cap _)⟩

theorem Covered.mul (a : Covered f) (b : Covered g) : Covered (fun x => f x * g x) := by
  obtain ⟨h,c,hc⟩ := common a b
  exact ⟨h+2,c,fun x => (Nat.mul_le_mul (hc x).1 (hc x).2).trans (mul_cap _)⟩

theorem Covered.exp (a : Covered f) : Covered (fun x => 2^(f x)) := by
  obtain ⟨h,c,hc⟩ := a
  exact ⟨h+1,c,fun x => (Nat.pow_le_pow_right (by decide : 0<2) (hc x)).trans (two _)⟩

theorem Covered.sq (a : Covered f) : Covered (fun x => (f x)^2) := by
  simpa only [pow_two] using a.mul a

theorem ClosedW (j : ℕ) : W j = 2^(32*2^j) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [W,ih,← pow_mul,pow_succ (2:ℕ) j,mul_assoc]

theorem height (B : ℕ) : Covered (ceiling B) := by
  let M := fun x => parameter (demand B x) x
  have hm : Covered M :=
    (((fixed (1000+544*5354228880^44)).add argument.sq).add
      ((fixed 2).mul ((fixed 2).mul
        (((fixed B).mul ((argument.add argument.sq).add (fixed 1))).add (fixed 100)))))
  have base := (fixed 10000).mul hm.sq
  have it : Covered (fun x => 2*steps (M x)) :=
    (fixed 2).mul ((fixed 8).mul (base.mul (fixed (W 0))))
  have hw : Covered (fun x => W (2*steps (M x))) := by
    simp only [ClosedW]
    exact ((fixed 32).mul it.exp).exp
  exact base.mul hw

theorem larger {B T U p q t : ℕ} (h : Observed B T p q t) (le : T ≤ U) :
    Observed B U p q t := by
  obtain ⟨big,hq,ht,l,band,hp,ht',s,k,f,g,hs,hk,rest⟩ := h
  exact ⟨big,hq,ht.trans le,l,band,hp,ht',s,k,f,g,hs,
    hk.trans (Nat.mul_le_mul_left _ le),rest⟩

theorem fixed_cap : ∃ B h c : ℕ, ∀ x b : ℕ,
    Square B (tower (x+c) h) x b ↔ x^2=b := by
  obtain ⟨B,hB⟩ := budget
  obtain ⟨h,c,hc⟩ := height B
  refine ⟨B,h,c,fun x b => ⟨sound_square hB,?_⟩⟩
  rintro rfl
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk,p,y,t,a,d,e⟩ := measured hB x
  exact ⟨i,j,k,hi,hj,hk,hij,hik,hjk,p,y,t,
    larger a (hc x),larger d (hc x),larger e (hc x)⟩

end
end Extensions.Cap
