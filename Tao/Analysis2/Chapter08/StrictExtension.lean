import Tao.Analysis2.Chapter08.RiemannComparison
import Tao.Analysis2.Chapter07.RiemannLimits
import Tao.Analysis2.Chapter07.CompositionFailure

/-! The comparisons on PDFs 158–159 and 198. Finite rational hits
increase to the rational indicator under a constant integrable bound.
This shows exactly how the Riemann analogues of the limit principles
can fail at the integrability of the limit itself. -/

namespace Tao.Analysis2.Chapter08

noncomputable section
open Set Chapter07 Analysis1.Chapter09 Analysis1.Chapter11 Filter Topology
open scoped Classical ENNReal

theorem p198_l27 :
    ¬ RiemannIntegrable (Icc 0 1) RationalIndicator ∧
    RealIntegrable (onLine (Icc 0 1)) (fun x => RationalIndicator (x 0)) ∧
    realIntegral (onLine (Icc 0 1)) (fun x => RationalIndicator (x 0)) = 0 := by
  let Ω := onLine (Icc 0 1)
  let f (x : Coordinates 1) := RationalIndicator (x 0)
  have hΩ : Lebesgue Ω := (p197_l39 boxCC).1
  have hs : {x ∈ Ω | ¬ ((0:ℝ) = f x)} ⊆ onLine rationalPoints := by
    intro x hx
    by_contra h
    exact hx.2 (if_neg (show x 0 ∉ Qset from h)).symm
  have h : AlmostEvery Ω (fun x => (0:ℝ) = f x) :=
    le_antisymm ((lemma_7_2_5_vii hs).trans_eq example_7_2_9) bot_le
  obtain ⟨hi,he⟩ := p196_l20 (integrableZero hΩ) h
  exact ⟨proposition_11_7_1.2.2.2,hi,he.trans (realIntegralZero hΩ)⟩

abbrev RationalIndicatorComparison := p198_l27

theorem p158_l31 :
    (∀ (I : Set ℝ) (f : ℝ → ℝ), RiemannIntegrable I f →
      RealIntegrable (onLine I) (fun x => f (x 0))) ∧
    ∃ f : ℝ → ℝ, RealIntegrable (onLine (Icc 0 1)) (fun x => f (x 0)) ∧
      ¬ RiemannIntegrable (Icc 0 1) f :=
  ⟨fun _ _ => p198_l23,_,p198_l27.2.1,p198_l27.1⟩

abbrev StrictLebesgueExtension := p158_l31

theorem p159_l04 :
    ∃ f : Coordinates 1 → ℝ, (∀ x, f x = 0 ∨ f x = 1) ∧ ¬ RealIntegrable univ f := by
  obtain ⟨E,hE⟩ := remark_7_4_6
  refine ⟨characteristic E,?_,fun h => indicatorFailure hE (realMeasurable h)⟩
  intro x
  by_cases hx : x ∈ E <;> simp [characteristic,hx]

abbrev NonintegrableIndicator := p159_l04

theorem p198_l35 :
    ∃ u : ℕ → ℝ → ℝ, (∀ k, RiemannIntegrable (Icc 0 1) (u k)) ∧
      (∀ x, Monotone fun k => u k x) ∧ (∀ k x, 0 ≤ u k x ∧ u k x ≤ 1) ∧
      RI (Icc 0 1) (fun _ => 1) 1 ∧
      (∀ x, Tendsto (fun k => u k x) atTop (𝓝 (RationalIndicator x))) ∧
      ¬ RiemannIntegrable (Icc 0 1) RationalIndicator := by
  obtain ⟨q,hq⟩ := exists_surjective_nat ℚ
  refine ⟨finiteHits q,fun k => p158_l20 (finiteHitsStep q k),?_,?_,?_,
    p158_l24 q hq,p198_l27.1⟩
  · intro x
    exact monotone_nat_of_le_succ fun k => le_max_left _ _
  · intro k x
    rw [finiteHitsValue]
    split <;> norm_num
  · have h := Has.const (positiveId _) (boxCC (a := 0) (b := 1))
      (f := fun _ => 1) (t := 1) (fun _ _ => rfl)
    simpa [(edgeCC zero_le_one).value] using h

abbrev BoundedMonotoneRiemannLimitFailure := p198_l35

end

end Tao.Analysis2.Chapter08
