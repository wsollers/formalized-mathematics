import Tao.Analysis2.Chapter06.MixedEstimate

/-! Theorem 6.5.4, PDF 145–146. Repeat the rectangular estimate
with the indices reversed. The same four values occur, so the
two second partials are within twice every positive tolerance. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m}
variable {D : Fin n → RowVector n → RowVector m}
variable {H : Fin n → Fin n → RowVector n → RowVector m}
variable {x : RowVector n} {ε : ℝ}

theorem p146_l25 (h : SecondPartialData E f D H) (hx : x ∈ E) (i j : Fin n) (k : Fin m)
    (hε : 0 < ε) : |H i j x k - H j i x k| ≤ 2 * ε := by
  obtain ⟨δ,hδ,hs,hu,hv⟩ := p145_l37 h hx i j hε
  have ha := p146_l20 h hδ hs i j k hu
  have hb := p146_l20 h hδ hs j i k hv
  rw [p146_l22 f x j i] at hb
  have ht := abs_sub_le (δ^2 * H i j x k) (rectangularDifference f x i j δ k) (δ^2 * H j i x k)
  rw [abs_sub_comm (δ^2 * H i j x k) (rectangularDifference f x i j δ k)] at ht
  have he := ht.trans (add_le_add ha hb)
  rw [← mul_sub,abs_mul,abs_of_pos (sq_pos_of_pos hδ),← two_mul,← mul_assoc,mul_comm (2*ε)] at he
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hδ)).mp he

abbrev MixedPartialDifferenceBound := @p146_l25

theorem theorem_6_5_4 (h : SecondPartialData E f D H) (hx : x ∈ E) (i j : Fin n) :
    H i j x = H j i x := by
  by_cases he : i = j
  · rw [he]
  ext k
  by_contra hn
  have hp := abs_pos.mpr (sub_ne_zero.mpr hn)
  linarith [p146_l25 h hx i j k (show 0 < |H i j x k - H j i x k|/4 by positivity)]

abbrev ClairautTheorem := @theorem_6_5_4

theorem secondDerivativeUnique (h : SecondPartialData E f D H) (hx : x ∈ E) (i j : Fin n)
    {g : RowVector n → RowVector m} {a : RowVector m}
    (hg : ∀ y ∈ E, HasPartial E f y i (g y)) (ha : HasPartial E g x j a) :
    a = H i j x := by
  have he : EqOn g (D i) E := fun y hy =>
    tendsto_nhds_unique (hg y hy).2 (h.first i y hy).2
  have ht : HasPartial E (D i) x j a := by
    refine ⟨ha.1,ha.2.congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (rayStaysInside ha.1 (basisRow j))] with t ht
    rw [rayQuotient,rayQuotient,he ht,he hx]
  exact tendsto_nhds_unique ht.2 (h.second i j x hx).2

theorem p146_l29 (h : TwiceContinuouslyDifferentiable E f) (hx : x ∈ E) (i j : Fin n)
    {g g' : RowVector n → RowVector m} {a b : RowVector m}
    (hg : ∀ y ∈ E, HasPartial E f y i (g y)) (hg' : ∀ y ∈ E, HasPartial E f y j (g' y))
    (ha : HasPartial E g x j a) (hb : HasPartial E g' x i b) : a = b := by
  obtain ⟨D,H,hD⟩ := h
  rw [secondDerivativeUnique hD hx i j hg ha,secondDerivativeUnique hD hx j i hg' hb,
    theorem_6_5_4 hD hx i j]

abbrev MixedPartialEquality := @p146_l29

end

end Tao.Analysis2.Chapter06
