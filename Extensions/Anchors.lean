import Extensions.Layouts

/-! Pigeonhole construction of an anchor and finite padding for each
tuple of offsets. No hypothesis on the fractional distribution of β^n. -/
namespace Extensions.Anchors
open Extensions.Markers Extensions.Tables Extensions.Guarded Extensions.Layouts
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Finset
noncomputable section

private theorem two_close (N : ℕ) (hn : 0 < N) (f : ℕ → ℝ) :
    ∃ i j : ℕ, i < j ∧ j ≤ N ∧
      |Int.fract (f j)-Int.fract (f i)| * N < 1 := by
  let bin := fun i : Fin (N+1) => Extensions.Amplify.bin N hn (f i)
  have he (x y : Fin (N+1)) (h : bin x = bin y) :
      |Int.fract (f x)-Int.fract (f y)| * N < 1 := by
    have e : ⌊Int.fract (f x)*N⌋₊=⌊Int.fract (f y)*N⌋₊ := congrArg Fin.val h
    have hx := Nat.floor_le (mul_nonneg (Int.fract_nonneg (f x)) (Nat.cast_nonneg N))
    have hy := Nat.floor_le (mul_nonneg (Int.fract_nonneg (f y)) (Nat.cast_nonneg N))
    have ax := Nat.lt_floor_add_one (Int.fract (f x) * N)
    have ay := Nat.lt_floor_add_one (Int.fract (f y) * N)
    rw [e] at hx ax
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) N),← abs_mul,abs_lt,sub_mul]
    constructor <;> linarith
  obtain ⟨i,j,hij,h⟩ := Fintype.exists_ne_map_eq_of_card_lt bin (by simp)
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => hij (Fin.ext e)) with l|l
  · exact ⟨i,j,l,by omega,he j i h.symm⟩
  · exact ⟨j,i,l,by omega,he i j h⟩

variable {J : Type} [Fintype J] {D : Layout J} {a R : ℕ} {k : J → ℕ}

def Capped (D : Layout J) (a : ℕ) (k : J → ℕ) (R : ℕ) :=
  Sharp D a k R ∧ (∀ j, k j ≤ 2*k D.first) ∧
    rem D (a+k D.first) k < tr (a+k D.first+10*R)

theorem cap_bounds (h : Capped D a k R) :
    (k D.first:ℝ) < 2*beta^(10*R)+2 ∧
    (a:ℝ) ≤ 4*beta^(2*k D.first) := by
  obtain ⟨hs,hi,hb⟩ := h
  have hc := translate hs (s:=a+k D.first) ⟨le_rfl,by omega⟩
  have hu := error hc (n:=0) hc.2.1
  rw [pow_zero,mul_one,abs_lt] at hu
  push_cast at hu
  have hd := (div_lt_div_of_pos_right hb (pow_pos beta0 _)).trans_le
    (trace_bound _ _).2
  have hh := eta hs
  rw [abs_lt] at hh
  exact ⟨by linarith, (size hs.1).2.2.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ beta1.le (Finset.sup_le (fun i _ => hi i))) (by norm_num))⟩

theorem finite_anchor (D : Layout J) (R : ℕ) :
    {p : ℕ × (J → ℕ) | Capped D p.1 p.2 R}.Finite := by
  classical
  obtain ⟨u,hu⟩ := exists_nat_gt (2*beta^(10*R)+2)
  obtain ⟨v,hv⟩ := exists_nat_gt (4*beta^(2*u))
  let C := (range v) ×ˢ (Fintype.piFinset (fun _ : J => range (2*u+1)))
  apply (Finset.finite_toSet C).subset
  rintro ⟨a,k⟩ (ha : Capped D a k R)
  obtain ⟨h₁,h₂⟩ := cap_bounds ha
  have lt : k D.first < u := by exact_mod_cast h₁.trans hu
  have le : (a:ℝ) < v := lt_of_le_of_lt (h₂.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ beta1.le (show 2*k D.first ≤ 2*u by omega)) (by norm_num))) hv
  exact mem_product.mpr ⟨mem_range.mpr (by exact_mod_cast le : a < v),
    Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (by change k i < 2*u+1;have := ha.2.1 i;omega))⟩

/-- Sufficient inequalities for passing both tests. -/
private theorem passes (so : Sorted D k) (hr : 64 ≤ R) (hf : 10*R ≤ k D.first)
    (hu : ∀ j, k j ≤ 2*k D.first)
    (hb : (k D.first:ℝ)+3 < beta^(10*R))
    (large : 1 ≤ mass D beta k)
    (near : |(a:ℝ)-mass D beta k| * (4*beta^(2*R)) < 1) :
    Capped D a k R := by
  have hk : 64 ≤ k D.first := by omega
  have hsmall : |(a:ℝ)-mass D beta k| < 1 := by
    nlinarith [show 1 ≤ beta^(2*R) from one_le_pow₀ beta1.le,abs_nonneg ((a:ℝ)-mass D beta k)]
  obtain ⟨M,hl,_,h₁,_,hγ⟩ := sizes so
  rw [abs_of_pos (by linarith : 0<mass D beta k)] at h₁
  have ht := huge hk
  have he := pow_le_pow_right₀ beta1.le hl
  have ha : 100*(k D.first+1) ≤ a := by
    have : 100*((k D.first:ℝ)+1) ≤ a := by
      linarith [neg_le_abs ((a:ℝ)-mass D beta k),Nat.cast_nonneg (α:=ℝ) (k D.first)]
    exact_mod_cast this
  have hco := coarse_of so (s:=a) (by omega) hk
    (by linarith [Nat.cast_nonneg (α:=ℝ) (k D.first)])
    (by linarith [neg_le_abs ((a:ℝ)-mass D beta k),Nat.cast_nonneg (α:=ℝ) (k D.first)])
  have hsharp : Sharp D a k R := by
    refine ⟨hco,hr,hf,?_⟩
    have er := error hco (n:=2*R+2) (by omega)
    rw [pow_add beta (2*R)] at er
    have er' : |rem D a k / beta^a - ((a:ℝ)-mass D beta k)| * (4*beta^(2*R)) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (by rw [mul_comm (4:ℝ)]; exact mul_le_mul_of_nonneg_left (by nlinarith [beta3]) (pow_pos beta0 _).le)
        (abs_nonneg _)) er
    have e := abs_add_le (rem D a k / beta^a - ((a:ℝ)-mass D beta k)) ((a:ℝ)-mass D beta k)
    rw [sub_add_cancel] at e
    have hb' := mul_le_mul_of_nonneg_right e (pow_pos beta0 (2*R)).le
    rw [abs_div,abs_of_pos (pow_pos beta0 _)] at hb'
    apply (div_lt_div_iff_of_pos_right (pow_pos beta0 a)).mp
    apply lt_of_mul_lt_mul_right _ (pow_pos beta0 (2*R)).le
    linarith [(trace_back a (2*R) (by omega)).1]
  refine ⟨hsharp,hu,?_⟩
  have hc := translate hsharp (s:=a+k D.first) ⟨le_rfl,by omega⟩
  have er := error hc (n:=0) hc.2.1
  rw [pow_zero,mul_one,abs_lt] at er
  push_cast at er
  apply (div_lt_div_iff_of_pos_right (pow_pos beta0 (a+k D.first))).mp
  apply lt_of_lt_of_le _ (trace_bound _ _).1
  linarith [le_abs_self ((a:ℝ)-mass D beta k)]


private theorem positive {n : ℕ} (v : Fin n → ℕ) {a b : ℕ} (h : a < b) :
    1 ≤ pile v R b - pile v R a := by
  let f (i : Cell n) := beta^(b+digit v R i.val) - beta^(a+digit v R i.val)
  have he (i : Cell n) : 1 ≤ f i := by
    let j := digit v R i.val
    have hh := pow_le_pow_right₀ beta1.le (show a+j+1 ≤ b+j by omega)
    rw [pow_succ] at hh
    change 1 ≤ beta^(b+j)-beta^(a+j)
    nlinarith [show 1 ≤ beta^(a+j) from one_le_pow₀ beta1.le,beta3]
  unfold pile
  rw [← sum_sub_distrib]
  exact (he 0).trans (single_le_sum (f:=f) (fun i _ => by linarith [he i]) (mem_univ 0))

private theorem enough (n R : ℕ) (hr : 64 ≤ R) (hn : n+1 ≤ R) :
    4*beta^(2*R) ≤ ((2^(6*R) : ℕ):ℝ) ∧
    (10*R ≤ 2^(6*R)) ∧
    ((2*((2:ℕ)^(6*R)+1)*stride n R : ℕ):ℝ)+3 < beta^(10*R) := by
  have hb : (2:ℝ) ≤ beta := by linarith [beta3]
  have hfast := (huge hr).trans_le (le_trans (pow_le_pow_left₀ beta0.le major.high R)
    (show (4:ℝ)^R ≤ 2^(6*R) by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (by omega)))
  have hs : (stride n R:ℝ) ≤ beta^(2*R) := by
    have ha : ((n+1:ℕ):ℝ) ≤ beta^R :=
      (show ((n+1:ℕ):ℝ) ≤ R by exact_mod_cast hn).trans (Measure.linear R)
    have h₄ : ((4*R:ℕ):ℝ) ≤ beta^R := by push_cast;linarith [huge hr,Nat.cast_nonneg (α:=ℝ) R]
    rw [stride,Nat.cast_mul,two_mul,pow_add]
    exact mul_le_mul ha h₄ (by positivity) (pow_pos beta0 _).le
  refine ⟨?_,?_,?_⟩
  · push_cast
    calc
      _ ≤ 4 * (4:ℝ)^(2*R) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ beta0.le major.high _) (by norm_num)
      _ = (2:ℝ)^(2*(2*R)+2) := by rw [pow_add,pow_mul (2:ℝ) 2 (2*R),mul_comm];norm_num
      _ ≤ (2:ℝ)^(6*R) := pow_le_pow_right₀ (by norm_num) (by omega)
  · have hh : (10:ℝ)*R ≤ 2^(6*R) := by linarith [Nat.cast_nonneg (α:=ℝ) R]
    exact_mod_cast hh
  · rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    have b6 := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb (6*R)
    have h6 : (1:ℝ) ≤ beta^(6*R) := one_le_pow₀ beta1.le
    have hh : (2:ℝ)*(2^(6*R)+1) ≤ 4*beta^(6*R) := by linarith
    have hu := mul_le_mul hh hs (Nat.cast_nonneg _) (by linarith)
    rw [mul_assoc (4:ℝ), ← pow_add] at hu
    have h4 : 8 ≤ beta^(2*R) := by
      have hh := huge (show 64 ≤ 2*R by omega)
      linarith [Nat.cast_nonneg (α:=ℝ) (2*R)]
    have high := mul_le_mul_of_nonneg_left h4 (pow_pos beta0 (6*R+2*R)).le
    rw [← pow_add,show 6*R+2*R+2*R=10*R by omega] at high
    linarith [show 1 ≤ beta^(6*R+2*R) from one_le_pow₀ beta1.le]

theorem exists_table {n : ℕ} (v : Fin n → ℕ) (hr : 64 ≤ R)
    (hn : n+1 ≤ R) (hg : g n ≤ R) (hv : ∀ i, v i ≤ R) :
    ∃ a k, Capped (layout n) a k R ∧ data k=v := by
  let N : ℕ := 2^(6*R)
  let d := stride n R
  let F (i : ℕ) := (N+1+i)*d
  have hd : 1 ≤ d := by unfold d stride; exact Nat.mul_pos (by omega) (by omega)
  have hN : 0 < N := by unfold N; positivity
  obtain ⟨hs,hsize,hcap⟩ := enough n R hr hn
  obtain ⟨i,j,hij,hj,hclose⟩ := two_close N hN (fun i => pile v R (F i))
  have hgap : F i+d ≤ F j := by
    unfold F
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have high : F j+d ≤ 2*F i := by
    unfold F
    rw [← Nat.succ_mul, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  let k := place v R (F i) (F j)
  have lo : k (layout n).first = F i := first_pos _ _ _ _
  have ge : 10*R ≤ F i := (show 10*R ≤ N from hsize).trans
    ((show N ≤ N+1+i by omega).trans (Nat.le_mul_of_pos_right _ hd))
  have le : F i ≤ 2*(N+1)*d := Nat.mul_le_mul_right _ (by omega)
  have hm : mass (layout n) beta k = pile v R (F j)-pile v R (F i) := mass_place _ _ _ _
  have hp := positive (R:=R) v (show F i < F j by omega)
  let b := ⌊pile v R (F j)⌋ - ⌊pile v R (F i)⌋
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_mono (by linarith))
  refine ⟨b.toNat,k,passes (sorted hg hv hgap) hr (by rw [lo];exact ge) ?_ ?_ (by rw [hm];exact hp) ?_,
    extract _ _ _ _⟩
  · rw [lo];exact upper hg hv hgap high
  · rw [lo]
    exact lt_of_le_of_lt (add_le_add_left (Nat.cast_le.mpr le) _) hcap
  · rw [hm,abs_sub_comm,← Int.cast_natCast,Int.toNat_of_nonneg hb]
    have e : pile v R (F j)-pile v R (F i)-(b:ℝ) =
        Int.fract (pile v R (F j))-Int.fract (pile v R (F i)) := by
      unfold b
      rw [Int.cast_sub]
      linarith [Int.fract_add_floor (pile v R (F j)),Int.fract_add_floor (pile v R (F i))]
    rw [e]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hs (abs_nonneg _)) hclose

end
end Extensions.Anchors
