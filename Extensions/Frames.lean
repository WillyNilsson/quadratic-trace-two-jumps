import Extensions.Paths

/-! A fully observable guard for the precision, width and terminal tests.
The radius is computed by a fixed path through the input displacements. -/
namespace Extensions.Frames
open FixedQuery.TraceFive Extensions.Syntax Extensions.Indexed Extensions.Visible
open Extensions.Guarded Extensions.Anchors Extensions.Markers Extensions.Tables
open Extensions.Layouts Extensions.TableCode Extensions.Paths Finset
noncomputable section

variable {n : ℕ}

def times (p : Path n) : ℕ → Path n
  | 0 => []
  | i+1 => times p i ++ p

theorem times_len (p : Path n) (v : Fin n → ℕ) (i : ℕ) :
    len v (times p i) = i * len v p := by
  induction i with
  | zero => simp [times,len]
  | succ i ih =>
    rw [times,Nat.succ_mul,← ih]
    simp [len]

def Test (a : ℕ) (k : Col n → ℕ) (p : Path n) (w u : ℕ) :=
  Walk a k w a (times p 2) ∧ Walk a k a u (times p 10) ∧
  u ≤ a+k (layout n).first ∧ |rem (layout n) a k| < tr w ∧
  Safe (layout n) a k u ∧ Safe (layout n) a k (a+k (layout n).first) ∧
  (∀ i, a+k i ≤ a+k (layout n).first+k (layout n).first) ∧
  rem (layout n) (a+k (layout n).first) k < tr (u+k (layout n).first)

theorem test_iff (a : ℕ) (k : Col n → ℕ) (p : Path n)
    (low : 64 ≤ len (data k) p) (h : Coarse (layout n) a k) :
    Capped (layout n) a k (len (data k) p) ↔ ∃ w u, Test a k p w u := by
  let R := len (data k) p
  let j := k (layout n).first
  constructor
  · rintro ⟨hs,hk,cap⟩
    have le : 10*R ≤ j := hs.2.2.1
    have mg : 100*(j+1) ≤ a := margin h
    have g₁ : Guard (layout n) a k (a+10*R) := ⟨Nat.add_le_add_left le _,by omega⟩
    have g₂ : Guard (layout n) a k (a+j) := ⟨le_rfl,by omega⟩
    refine ⟨a-2*R,a+10*R,walk_of _ hs ?_ ?_ ?_,walk_of _ hs ?_ ?_ ?_,
      g₁.1,hs.2.2.2,⟨g₁,translate hs g₁⟩,⟨g₂,translate hs g₂⟩,?_,?_⟩
    · change a ≤ a-2*R+j; omega
    · omega
    · rw [times_len];exact (Nat.sub_add_cancel (by omega : 2*R ≤ a)).symm
    · omega
    · exact g₁.1
    · rw [times_len]
    · intro i
      have hh := hk i
      omega
    · rw [show a+10*R+k (layout n).first=a+k (layout n).first+10*R by omega];exact cap
  · rintro ⟨w,u,hw,hu,le,near,_,_,hh,cap⟩
    have ew := hw.1
    have eu := hu.1
    rw [times_len] at ew eu
    refine ⟨⟨h,low,by omega,?_⟩,?_,?_⟩
    · rwa [show a-2*len (data k) p = w by omega]
    · intro i; have := hh i;omega
    · rwa [show a+k (layout n).first+10*len (data k) p=u+k (layout n).first by omega]

variable {X Y : Type} {E : X → ℕ} {F : Y → ℕ} {u : Y → X}
  {A : X → ℕ} {K : X → Col n → ℕ}

theorem tested (b : Base E A K) (p : Path n) {w v : X → ℕ}
    (hw : Index E w) (hv : Index E v) :
    Raw E (fun _ x => Test (A x) (K x) p (w x) (v x)) := by
  let D := layout n
  unfold Test
  refine (walk_raw b hw b.center _).and ((walk_raw b b.center hv _).and
    ((hv.le (b.col D.first)).and (((residual D b.toNamed).abs_lt (nat hw.val)).and ?_)))
  apply safe D b.toNamed b.co hv
  intro Y F f e h₁
  apply safe D (b.lift e).toNamed (b.lift e).co ((b.lift e).col D.first)
  intro Z G j e' h₂
  apply Raw.and
  · apply Raw.all
    intro i
    exact ((b.lift (e.comp e')).col i).le (h₂.col D.first)
  · exact (residual D h₂).lt (nat ((h₁.lift e').col D.first).val)

structure Frame (E A : X → ℕ) (K : X → Col n → ℕ) (p : Path n) : Prop
    extends Base E A K where
  ok : ∀ x, Capped (layout n) (A x) (K x) (len (data (K x)) p)

theorem Frame.lift {p : Path n} (b : Frame E A K p) (e : Ext E F u) :
    Frame F (fun y => A (u y)) (fun y => K (u y)) p :=
  ⟨b.toBase.lift e,fun _ => b.ok _⟩

theorem capped (b : Base E A K) (p : Path n) (low : ∀ v, 64 ≤ len v p) :
    Raw E (fun _ x => Capped (layout n) (A x) (K x) (len (data (K x)) p)) := by
  suffices hh : Raw E (fun _ x => ∃ w u, Test (A x) (K x) p w u) from
    hh.iff (fun _ x => (test_iff _ _ _ (low _) (b.co x)).symm)
  apply bindIndex
  intro Y F u e w hw
  apply bindIndex
  intro Z G j e' v hv
  exact tested (b.lift (e.comp e')) p (hw.lift e') hv

theorem bindFrame (ha : Index E A) (p : Path n) (low : ∀ v, 64 ≤ len v p)
    {r : ℕ → X → (Col n → ℕ) → Prop}
    (body : ∀ ⦃Y : Type⦄ ⦃F : Y → ℕ⦄ ⦃u : Y → X⦄, Ext E F u →
      ∀ k, Frame F (fun y => A (u y)) k p → Raw F (fun z y => r z (u y) (k y))) :
    Raw E (fun z x => ∃ k, Capped (layout n) (A x) k (len (data k) p) ∧ r z x k) := by
  suffices hh : Raw E (fun z x => ∃ k, Coarse (layout n) (A x) k ∧
      (Capped (layout n) (A x) k (len (data k) p) ∧ r z x k)) from
    hh.iff fun z x => exists_congr fun k => and_iff_right_of_imp (fun h => h.1.1.1)
  apply bindTable ha
  intro Y F f e k hk
  apply assuming (coarse (layout n) hk)
  intro Z G g e' hc
  let b : Base G (fun z => A (f (g z))) (fun z => k (g z)) := ⟨hk.lift e',hc⟩
  apply assuming (capped b p low)
  intro W H w e'' hw
  exact body ((e.comp e').comp e'') _ ⟨b.lift e'',hw⟩

end
end Extensions.Frames
