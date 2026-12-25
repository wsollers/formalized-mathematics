import Tao.Analysis2.Chapter04.PowerSeriesDerivative
import Tao.Analysis2.Chapter04.ReciprocalExpansion
import Tao.Analysis1.Chapter07.Boundary

/-! Local differentiability, Remark 4.2.13 and Exercise 4.2.2
(PDF 82, 84–85). -/

namespace Tao.Analysis2.Chapter04

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter07
open scoped ENNReal

variable {a x r : ℝ} {c : ℕ → ℝ} {E : Set ℝ} {f : ℝ → ℝ}

theorem Expansion.derivative (h : Expansion E f a r c) (hx : x ∈ centered a r) :
    HasDerivAt f (PowerSeriesSum a (derivativeCoefficients c) x) x := by
  apply (theorem_4_1_6_d (h.inside hx)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
  exact (sumOfConvergentTerms (h.2.2.2 y hy)).symm

theorem p082_l26 (h : RealAnalyticAt E f a) :
    ∃ r > 0, centered a r ⊆ E ∧ ContinuousOn f (centered a r) ∧
      DifferentiableOn ℝ f (centered a r) := by
  obtain ⟨r,c,h⟩ := h
  have hd : DifferentiableOn ℝ f (centered a r) :=
    fun _ hx => (h.derivative hx).differentiableAt.differentiableWithinAt
  exact ⟨r,h.1,h.2.1,hd.continuousOn,hd⟩

abbrev LocalContinuityAndDifferentiability := @p082_l26

theorem exercise_4_2_2 : RealAnalyticOn ({1}ᶜ) reciprocal :=
  ⟨isClosed_singleton.isOpen_compl,fun _ ha => ⟨_,_,reciprocalExpansion ha⟩⟩

abbrev ReciprocalAnalyticOffPole := exercise_4_2_2

theorem remark_4_2_13 :
    Expansion ({1}ᶜ) reciprocal 0 1 (fun _ => 1) ∧
    Expansion ({1}ᶜ) reciprocal (1/2) (1/2) (fun n => 2^(n+1)) ∧
    Radius (fun n => 2^(n+1)) = 1/2 := by
  refine ⟨example_4_2_2.1,?_,?_⟩
  · have he : reciprocalCoefficients (1/2) = fun n => 2^(n+1) := by
      funext n
      norm_num [reciprocalCoefficients]
    rw [← he]
    have h := reciprocalExpansion (a := 1/2) (by norm_num)
    norm_num at h
    exact h
  · have hr : Tao.Analysis1.Chapter06.Approaches (ratios (fun n => (2:ℝ)^(n+1))) 2 := by
      apply tendsto_const_nhds.congr
      intro i
      rw [ratios,pow_succ _ (i+1)]
      field_simp
    have ht := p197_l25 0 (fun _ => by positivity) hr
    have growth := ((Tao.Analysis1.Chapter06.EqualEnvelopes ..).mp ht).1
    apply (congrArg (fun L : EReal => L.toENNReal⁻¹) growth).trans
    norm_num [one_div]

abbrev ReciprocalAtDistinctCenters := remark_4_2_13

end

end Tao.Analysis2.Chapter04
