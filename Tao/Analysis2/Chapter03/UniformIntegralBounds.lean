import Tao.Analysis2.Chapter03.StepArea

/-! The boundedness needed to form the two Darboux integrals in Theorem 3.6.1
(PDF 67). One approximant suffices, with no common bound assumed. -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Set

variable {I : Set ℝ} {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}

abbrev UniformOnSet (I : Set ℝ) (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ) :=
  UniformLimitIn RealDistance (fun n (x : I) => F n x) (fun x => f x)

theorem uniformLimitBoundedOn
    (bounded : ∀ n, 0 < n → ∃ M : ℝ, ∀ x ∈ I, |F n x| ≤ M) (ht : UniformOnSet I F f) :
    ∃ B : ℝ, ∀ x ∈ I, |f x| ≤ B := by
  obtain ⟨N, _, close⟩ := ht 1 zero_lt_one
  obtain ⟨M, bound⟩ := bounded (N+1) (Nat.succ_pos N)
  refine ⟨M+1, fun x hx => ?_⟩
  have near : |F (N+1) x - f x| < 1 := close (N+1) (Nat.lt_succ_self N) ⟨x,hx⟩
  calc
    |f x| = |F (N+1) x - (F (N+1) x - f x)| := by rw [sub_sub_cancel]
    _ ≤ |F (N+1) x| + |F (N+1) x - f x| := abs_sub _ _
    _ ≤ M+1 := add_le_add (bound x hx) near.le

theorem p067_l19 {a b : ℝ}
    (h : ∀ n, 0 < n → RiemannArea (F n) a b (s n))
    (ht : UniformOnSet (Icc a b) F f) :
    ∃ B : ℝ, ∀ x ∈ Icc a b, |f x| ≤ B :=
  uniformLimitBoundedOn (fun n hn => (h n hn).bounded) ht

abbrev UniformRiemannLimitBounded := @p067_l19

end

end Tao.Analysis2.Chapter03
