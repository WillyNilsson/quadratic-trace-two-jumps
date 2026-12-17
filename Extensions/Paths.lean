import Extensions.TableCode

/-! Address arithmetic by equality of two physical marker rows. -/
namespace Extensions.Paths
open FixedQuery.TraceFive Extensions.Syntax Extensions.Indexed Extensions.Visible
open Extensions.Guarded Extensions.Anchors Extensions.Markers Extensions.Tables
open Extensions.Layouts Extensions.TableCode Finset
noncomputable section

abbrev Path (n : ℕ) := List (Option (Fin n))
variable {n : ℕ}
def cost (v : Fin n → ℕ) : Option (Fin n) → ℕ
  | none => 1
  | some i => v i

def len (v : Fin n → ℕ) (p : Path n) := (p.map (cost v)).sum

def Walk (a : ℕ) (k : Col n → ℕ) (s t : ℕ) (p : Path n) : Prop :=
  t = s + len (data k) p ∧ (∀ r ∈ p.inits, Safe (layout n) a k (s + len (data k) r))

def leap (a : ℕ) (k : Col n → ℕ) (s t : ℕ) (i : Option (Fin n)) :=
  Safe (layout n) a k s ∧ Safe (layout n) a k t ∧ t=s+cost (data k) i

variable {a R s t : ℕ} {k : Col n → ℕ}

theorem cons (i : Option (Fin n)) (p : Path n) :
    Walk a k s t (i::p) ↔ ∃ j, leap a k s j i ∧ Walk a k j t p := by
  have he (r : Path n) : len (data k) (i::r) = cost (data k) i + len (data k) r := by
    simp [len]
  constructor
  · rintro ⟨eq,h⟩
    rw [he,← Nat.add_assoc] at eq
    refine ⟨_,⟨?_,?_,rfl⟩,eq,?_⟩
    · simpa [len] using h [] (by simp)
    · simpa [len] using h [i] (by simp [List.inits])
    · intro r hr
      have := h (i::r) (by simp [List.inits,hr])
      rwa [he,← Nat.add_assoc] at this
  · rintro ⟨j,⟨hs,_,rfl⟩,eq,h⟩
    refine ⟨by rw [he,← Nat.add_assoc];exact eq,?_⟩
    intro r hr
    rw [List.inits_cons] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simpa [len] using hs
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
      rw [he,← Nat.add_assoc]
      exact h _ hw

theorem init_le (v : Fin n → ℕ) {r p : Path n} (hr : r ∈ p.inits) : len v r ≤ len v p := by
  induction p generalizing r with
  | nil => simp at hr; subst r;exact le_rfl
  | cons i p ih =>
    rw [List.inits_cons] at hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [len]
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hr
    simpa [len] using ih hw

theorem walk_of (p : Path n) (h : Sharp (layout n) a k R)
    (hs : a ≤ s + k (layout n).first) (ht : t ≤ a + k (layout n).first)
    (eq : t = s + len (data k) p) : Walk a k s t p := by
  refine ⟨eq,?_⟩
  intro r hr
  have le : len (data k) r ≤ len (data k) p := init_le _ hr
  have hg : Guard (layout n) a k (s+len (data k) r) := ⟨by omega,by omega⟩
  exact ⟨hg,translate h hg⟩

variable {X Y : Type} {E : X → ℕ} {F : Y → ℕ} {u : Y → X}
  {A S T : X → ℕ} {K : X → Col n → ℕ}

structure Base (E A : X → ℕ) (K : X → Col n → ℕ) : Prop extends Named E A K where
  co : ∀ x, Coarse (layout n) (A x) (K x)

theorem Base.lift (b : Base E A K) (e : Ext E F u) :
    Base F (fun y => A (u y)) (fun y => K (u y)) :=
  ⟨b.toNamed.lift e,fun _ => b.co _⟩

theorem leap_raw (b : Base E A K) (hs : Index E S) (ht : Index E T)
    (i : Option (Fin n)) : Raw E (fun _ x => leap (A x) (K x) (S x) (T x) i) := by
  unfold leap
  apply safe (layout n) b.toNamed b.co hs
  intro Y F u e ms
  apply safe (layout n) (b.lift e).toNamed (b.lift e).co (ht.lift e)
  intro Z G w e' mt
  cases i with
  | none => exact (mt.center.eq (ms.center.lift e').succ)
  | some i =>
    apply (((ms.lift e').col (U i)).eq ((mt.col (L i)).shift (g n))).iff
    intro _ z
    have hh := gap_eq (b.co (u (w z))).1 i
    dsimp only [cost]
    omega

theorem walk_raw (b : Base E A K) (hs : Index E S) (ht : Index E T)
    (p : Path n) : Raw E (fun _ x => Walk (A x) (K x) (S x) (T x) p) := by
  induction p generalizing X with
  | nil =>
    have h := safe (layout n) b.toNamed b.co hs
      (p:=fun _ _ => True) (fun _ F _ _ _ => truth F)
    apply ((ht.eq hs).and h).iff
    intro _ x
    simp [Walk,len]
  | cons i p ih =>
    suffices Raw E (fun _ x => ∃ j, leap (A x) (K x) (S x) j i ∧
        Walk (A x) (K x) j (T x) p) from this.iff (fun _ _ => (cons _ _).symm)
    apply bindIndex
    intro Y F u e j hj
    exact (leap_raw (b.lift e) (hs.lift e) hj i).and (ih (b.lift e) hj (ht.lift e))

end
end Extensions.Paths
