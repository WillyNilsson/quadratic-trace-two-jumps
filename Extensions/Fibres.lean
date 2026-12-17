import Extensions.Offsets

/-! A finite-fibre square gate expressed with signed offsets, powers and
weighted powers. This file does not yet produce a FixedQuery syntax tree. -/
namespace Extensions.Fibres
open Extensions.Lattice Extensions.Quadratic Extensions.Shadow Extensions.Growth
open Extensions.Measure Extensions.Annulus Extensions.Readout Extensions.Offsets
open Extensions.Separation Extensions.Bridge FixedQuery.TraceFive Polynomial
noncomputable section

abbrev Choice (T q : ℕ) := Fin (4*T+1) × Fin (258*T+1) × Fin (258*T+1) ×
  (Fin 22 → Fin q) × (Fin 22 → Fin q)

def Valid (B T p q t : ℕ) (u : Choice T q × Tuple) : Prop :=
  let l := u.1.1.val
  let s := u.1.2.1.val
  let k := u.1.2.2.1.val
  let H := signal q (base s k) u.1.2.2.2.1 u.1.2.2.2.2
  Certificate.Big q ∧ 1000 ≤ q ∧ q ≤ T ∧ Band q l ∧
  (p : ℝ) ≤ (beta^l)^2 ∧ (t : ℝ) ≤ (beta^l)^2 ∧ s < k ∧ Checks B p q t l H u.2

abbrev Record (B T p q t : ℕ) := {u // Valid B T p q t u}

variable {B T p q t : ℕ}

theorem finite_record (B T p q t : ℕ) : Finite (Record B T p q t) := by
  apply Finite.of_injective (fun z : Record B T p q t => z.val.1)
  rintro ⟨⟨c,x⟩,hx⟩ ⟨⟨d,y⟩,hy⟩ e
  change c = d at e
  subst d
  obtain ⟨_,hq,_,hb,_,_,_,ha⟩ := hx
  obtain ⟨_,_,_,_,_,_,_,hc⟩ := hy
  have he : x=y := checks_unique hq hb ha hc
  subst y
  rfl

theorem records :
    Nonempty (Record B T p q t) ↔ Observed B T p q t := by
  constructor
  · rintro ⟨⟨⟨⟨l,s,k,f,g⟩,a⟩,h⟩⟩
    obtain ⟨big,hq,ht,hb,hp,ht',hs,hm,h₁,h₂,h₃,h₄⟩ := h
    have hu : 1 ≤ q := by omega
    exact ⟨big,hq,ht,l,hb,hp,ht',s,k,f,g,hs,by omega,
      (Offsets.initial hu).mp ⟨_,hm⟩,(Offsets.zero hu _).mp ⟨_,h₁⟩,
      (Offsets.zero hu _).mp ⟨_,h₂⟩,(Offsets.zero hu _).mp ⟨_,h₃⟩,
      (Offsets.annulus hu).mp ⟨_,h₄⟩⟩
  · rintro ⟨big,hq,ht,l,hb,hp,ht',s,k,f,g,hs,hk,hm,h₁,h₂,h₃,h₄⟩
    have hu : 1 ≤ q := by omega
    obtain ⟨a,ha⟩ := (Offsets.initial hu).mpr hm
    obtain ⟨b,hb'⟩ := (Offsets.zero hu _).mpr h₁
    obtain ⟨c,hc⟩ := (Offsets.zero hu _).mpr h₂
    obtain ⟨d,hd⟩ := (Offsets.zero hu _).mpr h₃
    obtain ⟨e,he⟩ := (Offsets.annulus hu).mpr h₄
    have hl : l ≤ 4*q := by exact_mod_cast (linear l).trans hb.2
    exact ⟨⟨((⟨l,by omega⟩,⟨s,by omega⟩,⟨k,by omega⟩,f,g),a,b,c,d,e),
      big,hq,ht,hb,hp,ht',hs,ha,hb',hc,hd,he⟩⟩

abbrev Index (T : ℕ) :=
  Fin 1000 × Fin 1000 × Fin 1000 × Fin (16*T^2+1) × Fin (T+1) × Fin (16*T^2+1)

def At (B T x b : ℕ) (u : Index T) (r : Fin 1000) :=
  Record B T (u.2.2.2.1.val+r.val*x) (u.2.2.2.2.1.val+r.val)
    (u.2.2.2.2.2.val+r.val*b)

abbrev Three (B T x b : ℕ) (u : Index T) :=
  At B T x b u u.1 × At B T x b u u.2.1 × At B T x b u u.2.2.1

abbrev Witness (B T x b : ℕ) :=
  Σ u : Index T, { _d : Three B T x b u //
    u.1.val ≠ u.2.1.val ∧ u.1.val ≠ u.2.2.1.val ∧ u.2.1.val ≠ u.2.2.1.val }

theorem finite_witness (B T x b : ℕ) : Finite (Witness B T x b) := by
  have inst (u : Index T) (r : Fin 1000) : Finite (At B T x b u r) :=
    finite_record _ _ _ _ _
  unfold Witness Three
  infer_instance

private theorem bounds (h : Observed B T p q t) :
    p ≤ 16*T^2 ∧ q ≤ T ∧ t ≤ 16*T^2 := by
  obtain ⟨_,_,hq,l,hb,hp,ht,_⟩ := h
  have he : (beta^l)^2 ≤ 16*(T:ℝ)^2 := by
    have hh : beta^l ≤ 4*T := hb.2.trans (by gcongr)
    exact (pow_le_pow_left₀ (pow_pos beta0 l).le hh 2).trans (by apply le_of_eq;ring)
  exact ⟨by exact_mod_cast hp.trans he,hq,by exact_mod_cast ht.trans he⟩

theorem witness_iff (B T x b : ℕ) : Nonempty (Witness B T x b) ↔ Square B T x b := by
  constructor
  · rintro ⟨⟨⟨i,j,k,p,y,t⟩,⟨⟨a,c,d⟩,hij,hik,hjk⟩⟩⟩
    exact ⟨i,j,k,i.isLt,j.isLt,k.isLt,hij,hik,hjk,p,y,t,
      records.mp ⟨a⟩,records.mp ⟨c⟩,records.mp ⟨d⟩⟩
  · rintro ⟨i,j,k,hi,hj,hk,hij,hik,hjk,p,y,t,hu,hv,hw⟩
    obtain ⟨h₁,h₂,h₃⟩ := bounds hu
    obtain ⟨a⟩ := records.mpr hu
    obtain ⟨c⟩ := records.mpr hv
    obtain ⟨d⟩ := records.mpr hw
    exact ⟨⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩,⟨p,by omega⟩,⟨y,by omega⟩,⟨t,by omega⟩),
      ⟨(a,c,d),hij,hik,hjk⟩⟩⟩

/-- All offset witnesses, including the ten signed rounding integers at
each modulus, are accounted for. The tower depth and initial shift are
fixed once and for all, independently of the input and proposed output. -/
theorem finite_square : ∃ B h c : ℕ, ∀ x b : ℕ,
    Finite (Witness B (Cap.tower (x+c) h) x b) ∧
    (Nonempty (Witness B (Cap.tower (x+c) h) x b) ↔ x^2=b) := by
  obtain ⟨B,h,c,hc⟩ := Cap.fixed_cap
  exact ⟨B,h,c,fun x b => ⟨finite_witness _ _ _ _,(witness_iff _ _ _ _).trans (hc x b)⟩⟩

end
end Extensions.Fibres
