import Extensions.Bridge

/-! Quadratic period supply: an elementary common-multiple argument.
All arithmetic takes place in ℤ[X] acting on the two-dimensional lattice.
No factorization of algebraic integers or prime ideal estimate is used. -/
namespace Extensions.Common
open Extensions.Lattice Extensions.Quadratic Extensions.Amplify Polynomial Finset
noncomputable section

/-- Product of the consecutive differences X^(a+1)-1,...,X^(a+n)-1. -/
def run (a : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n+1 => gap (a+(n+1)) * run a n

theorem snoc (a n : ℕ) : run a (n+1) = gap (a+(n+1)) * run a n := by rw [run]

theorem front (a n : ℕ) : run a (n+1) = gap (a+1)*run (a+1) n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [snoc a (n+1), ih, snoc (a+1) n,
        show a+(n+1+1) = a+1+(n+1) by omega, mul_left_comm]

theorem divides {a n q : ℕ} (h : a < q) (hu : q ≤ a+n) :
    gap q ∣ run a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [run]
    by_cases he : q = a+(n+1)
    · rw [he]; exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih (by omega)) _

abbrev ker (M : Plane) (B : ℤ[X]) := kernel A grid integral M B

theorem join {M : Plane} {F P B : ℤ[X]} (h : P ∈ ker M B) :
    F * P ∈ ker M (F*B) := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,by rw [map_mul,map_mul,Module.End.mul_apply,Module.End.mul_apply,he]⟩

/-- A common multiple of a run of n+1 period differences, times the
first n differences, is divisible by the entire product. -/
theorem combine (M : Plane) (P : ℤ[X]) (a n : ℕ)
    (h : ∀ q, a < q → q ≤ a+(n+1) → P ∈ ker M (gap q)) :
    run 0 n * P ∈ ker M (run a (n+1)) := by
  induction n generalizing a with
  | zero =>
    simpa [run] using h (a+1) (by omega) (by omega)
  | succ n ih =>
    have hl := ih a (fun q lo hi => h q lo (by omega))
    have hr := ih (a+1) (fun q lo hi => h q (by omega) (by omega))
    let J := ker M (run a (n+1+1))
    have u : gap (a+(n+1+1)) * (run 0 n * P) ∈ J := by
      unfold J
      rw [snoc a (n+1)]
      exact join hl
    have v : gap (a+1) * (run 0 n * P) ∈ J := by
      unfold J
      rw [front a (n+1)]
      exact join hr
    have identity : run 0 (n+1) * P =
        gap (a+(n+1+1)) * (run 0 n * P) -
          X^(n+1) * (gap (a+1) * (run 0 n * P)) := by
      rw [snoc 0 n,zero_add,show a+(n+1+1)=a+1+(n+1) by omega]
      unfold gap
      rw [pow_add X (a+1)]
      ring
    rw [identity]
    exact J.sub_mem u (J.mul_mem_left _ v)

/-- Opposite orientations of the failed orbit test give complementary
periods. One is at most half the modulus. -/
theorem short_period (M : Plane) (hm : M ∈ grid) (q : ℕ)
    (h : ¬distinct q M) :
    ∃ r : ℕ, 0 < r ∧ 2*r ≤ q ∧ gap r ∈ ker M (gap q) := by
  unfold distinct at h
  push Not at h
  obtain ⟨i,j,w,hw,eq,ne⟩ := h
  let J := ker M (gap q)
  have period : gap q ∈ J := ⟨M,hm,rfl⟩
  have diff : X^i.val-X^j.val ∈ J := by
    refine ⟨w,hw,?_⟩
    rw [map_sub,map_pow,map_pow,aeval_X,LinearMap.sub_apply,gap,map_sub,map_pow,
        aeval_X,map_one]
    exact eq
  have cut (i j : ℕ) (hi : i < q) (hj : j < q) (lt : i < j)
      (rel : X^i-X^j ∈ J) : ∃ r : ℕ, 0 < r ∧ 2*r ≤ q ∧ gap r ∈ J := by
    by_cases small : 2*(j-i) ≤ q
    · refine ⟨j-i,by omega,small,?_⟩
      have e : gap (j-i) = -(X^(q-i) * (X^i-X^j)) - gap (j-i)*gap q := by
        rw [mul_sub, ← pow_add, ← pow_add,show q-i+i=q by omega,
            show q-i+j=q+(j-i) by omega,pow_add]
        unfold gap
        ring
      rw [e]
      exact J.sub_mem (J.neg_mem (J.mul_mem_left _ rel)) (J.mul_mem_left _ period)
    · refine ⟨q-j+i,by omega,by omega,?_⟩
      have e : gap (q-j+i) = X^(q-j)*(X^i-X^j)+gap q := by
        rw [mul_sub,← pow_add,← pow_add, show q-j+j=q by omega]
        unfold gap
        ring
      rw [e]
      exact J.add_mem (J.mul_mem_left _ rel) period
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he => ne (Fin.ext he)) with hl|hl
  · exact cut _ _ i.isLt j.isLt hl diff
  · exact cut _ _ j.isLt i.isLt hl (by simpa using J.neg_mem diff)

/-- A single common certificate applicable to every difference of equal
labels, including when different differences have different short periods. -/
def mask (K : ℕ) (S : Finset ℕ) : ℤ[X] := run 0 K * ∏ j ∈ S, gap j

theorem failed (M : Plane) (hm : M ∈ grid) (K q : ℕ) (S : Finset ℕ)
    (bound : q ≤ 2*K) (bad : q ∉ S → ¬distinct q M) :
    mask K S ∈ ker M (gap q) := by
  by_cases hq : q ∈ S
  · have h : gap q ∣ mask K S :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem gap hq) _
    obtain ⟨P,hP⟩ := h
    rw [hP]
    exact (ker M _).mul_mem_right _ (show gap q ∈ ker M (gap q) from ⟨M,hm,rfl⟩)
  · obtain ⟨r,hp,hs,hr⟩ := short_period M hm q (bad hq)
    obtain ⟨T,ht⟩ := divides (a:=0) (n:=K) hp (show r ≤ 0+K by omega)
    rw [mask,ht]
    exact (ker M _).mul_mem_right _ ((ker M _).mul_mem_right _ hr)

end
end Extensions.Common
