import Extensions.Frames
import Extensions.Program

namespace Extensions.Addresses
open FixedQuery.TraceFive Extensions.Growth Extensions.Separation Extensions.Guarded
open Extensions.Anchors Extensions.Markers Extensions.Tables Extensions.Layouts
open Extensions.Syntax Extensions.Indexed Extensions.Visible Extensions.TableCode
open Extensions.Paths Extensions.Frames
noncomputable section


variable {n : ℕ} {a R : ℕ} {k : Col n → ℕ}
def rowAt (a : ℕ) (w : ℤ) := ((a:ℤ)+w).toNat

theorem limits (h : Sharp (layout n) a k R) :
    10*R ≤ k (layout n).first ∧ 100*(k (layout n).first+1) ≤ a :=
  ⟨h.2.2.1,margin h.1⟩

theorem achieve (h : Sharp (layout n) a k R) (p q : Path n)
    (hp : len (data k) p ≤ R) (hq : len (data k) q ≤ R) (s : ℕ) :
    s = rowAt a ((len (data k) p:ℤ)-len (data k) q) ↔
      ∃ t, Walk a k a t p ∧ Walk a k s t q := by
  obtain ⟨hk,ha⟩ := limits h
  unfold rowAt
  constructor
  · intro hs
    exact ⟨a+len (data k) p,walk_of _ h (by omega) (by omega) rfl,
      walk_of _ h (by omega) (by omega) (by omega)⟩
  · rintro ⟨t,h₁,h₂⟩
    have := h₁.1
    have := h₂.1
    omega

variable {X : Type} {E A S : X → ℕ} {K : X → Col n → ℕ} {r : Path n}

theorem locate (b : Frame E A K r) (p q : Path n)
    (hp : ∀ x, len (data (K x)) p ≤ len (data (K x)) r)
    (hq : ∀ x, len (data (K x)) q ≤ len (data (K x)) r)
    (he : ∀ x, S x = rowAt (A x) ((len (data (K x)) p:ℤ)-len (data (K x)) q)) :
    Index E S := by
  intro Y F f e v hv
  suffices hh : Raw F (fun _ y => ∃ s t, (Walk (A (f y)) (K (f y)) (A (f y)) t p ∧
      Walk (A (f y)) (K (f y)) s t q) ∧ term s=v y) by
    refine hh.iff ?_
    intro z y
    dsimp only
    rw [he]
    constructor
    · rintro ⟨s,t,hw,ht⟩
      rw [← (achieve (b.ok (f y)).1 p q (hp _) (hq _) s).mpr ⟨t,hw⟩]
      exact ht
    · intro hz
      obtain ⟨t,ht⟩ := (achieve (b.ok (f y)).1 p q (hp _) (hq _) _).mp rfl
      exact ⟨_,t,ht,hz⟩
  apply bindIndex
  intro Z G j e' s hs
  apply bindIndex
  intro W H u e'' t ht
  have B := (b.lift ((e.comp e').comp e'')).toBase
  have hs' := hs.lift e''
  exact ((walk_raw B B.center ht p).and (walk_raw B hs' ht q)).and
    (hs'.weight.eq (hv.val.lift (e'.comp e'')))

theorem shifted (b : Frame E A K r) (hs : Index E S)
    (hg : ∀ x, Guard (layout n) (A x) (K x) (S x)) : Named E S K := by
  refine ⟨hs,?_⟩
  intro i Y F u e v hv
  have B := b.lift e
  have h : Raw F (fun _ y => Safe (layout n) (A (u y)) (K (u y)) (S (u y)) ∧
      term (S (u y)+K (u y) i) = v y) := by
    apply safe (layout n) B.toNamed B.co (hs.lift e)
    intro Z G j e' H
    exact (H.col i).weight.eq (hv.val.lift e')
  exact h.iff fun _ _ => and_iff_right ⟨hg _,translate (b.ok _).1 (hg _)⟩

theorem back (b : Frame E A K r) :
    Index E (fun x => A x - len (data (K x)) r) := by
  apply locate b [] r (by simp [len]) (fun _ => le_rfl)
  intro x
  rw [rowAt,show len (data (K x)) [] = 0 by rfl];omega

def width (n : ℕ) : Path n := none :: ((Finset.univ : Finset (Fin n)).toList.map some)
theorem width_one (v : Fin n → ℕ) : 1 ≤ len v (width n) := by
  simp [len,width,cost]

theorem width_index (v : Fin n → ℕ) (i : Fin n) : v i ≤ len v (width n) := by
  unfold len
  apply List.single_le_sum (by simp)
  exact List.mem_map.mpr ⟨some i,by simp [width],rfl⟩

theorem bound (p : Path n) (v : Fin n → ℕ) :
    len v p ≤ p.length * len v (width n) := by
  induction p with
  | nil => simp [len]
  | cons i p ih =>
    have hi : cost v i ≤ len v (width n) := by
      cases i with
      | none => exact width_one v
      | some j => exact width_index v j
    rw [List.length_cons,Nat.succ_mul,show len v (i::p)=cost v i+len v p by simp [len]]
    omega

end
end Extensions.Addresses
