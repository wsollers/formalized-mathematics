import Tao.Analysis2.Chapter03.ConvolutionArea
import Tao.Analysis2.Chapter03.IncrementAreas

/-! Proposition 3.8.11(a) and Exercises 3.8.3–4 (PDF 73–74, 78).
An enlarged support interval gives uniform continuity on the line. -/

namespace Tao.Analysis2.Chapter03

open Chapter01 Chapter02 Set

variable {a b c d : ℝ} {f g : ℝ → ℝ}

theorem exercise_3_8_3 (hf : Continuous f) (hs : CompactlySupported f) :
    (∃ M > 0, ∀ x, |f x| ≤ M) ∧ UniformIn RealDistance RealDistance f := by
  obtain ⟨a,b,h⟩ := hs
  let E := Icc (a-1) (b+1)
  have hE : CompactIn (dist : E → E → ℝ) := (compactBridge _).mpr isCompact_Icc
  have hc : ContinuousIn dist RealDistance (fun x : E => f x) :=
    continuousBridge.mpr (hf.comp continuous_subtype_val)
  obtain ⟨M,hM,hb⟩ := (proposition_2_3_2 (distLaws _) hE hc).1
  have hu := (theorem_2_3_5 (distLaws _) example_1_1_4 hE _).mp hc
  have hin : Icc a b ⊆ E := Icc_subset_Icc (by linarith) (by linarith)
  constructor
  · refine ⟨M,hM,fun x => ?_⟩
    by_cases hx : x ∈ Icc a b
    · exact hb ⟨x,hin hx⟩
    · rw [h x hx,abs_zero]
      exact hM.le
  · intro ε hε
    obtain ⟨δ,hδ,ht⟩ := hu ε hε
    refine ⟨min δ 1,lt_min hδ zero_lt_one,fun x y hxy => ?_⟩
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hxy
    have hh := abs_lt.mp (show |x-y| < 1 from h₂)
    by_cases hx : x ∈ Icc a b
    · exact ht ⟨x,hin hx⟩ ⟨y,by constructor <;> linarith [hx.1,hx.2]⟩ h₁
    by_cases hy : y ∈ Icc a b
    · exact ht ⟨x,by constructor <;> linarith [hy.1,hy.2]⟩ ⟨y,hin hy⟩ h₁
    · rw [h x hx,h y hy,example_1_1_4.self]
      exact hε

abbrev CompactSupportBoundAndUniformContinuity := @exercise_3_8_3

theorem enlargeToProperInterval (hs : CompactlySupported f) :
    ∃ a b, a < b ∧ SupportedOn a b f := by
  obtain ⟨a,b,h⟩ := hs
  exact ⟨a,max a b + 1,by linarith [le_max_left a b],
    supportEnlargement h (Icc_subset_Icc le_rfl (by linarith [le_max_right a b]))⟩

/-- Translation preserves distances. Bound the first factor and use uniform
continuity of the second for all translates at once. -/
lemma continuousFromIntegralBound {F : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g)
    (estimate : ∀ (a b : ℝ), a < b → SupportedOn a b f → ∀ x y K,
      (∀ z, |integrand f g y z - integrand f g x z| ≤ K) →
        |F y - F x| ≤ K*(b-a)) : Continuous F := by
  obtain ⟨M,hM,hm⟩ := (exercise_3_8_3 hf hs).1
  have hu := (exercise_3_8_3 hg ht).2
  obtain ⟨a,b,hab,hs⟩ := enlargeToProperInterval hs
  apply continuousBridge.mp
  intro x ε hε
  obtain ⟨η,hη,hsmall⟩ := exists_pos_mul_lt hε (M * (b-a))
  obtain ⟨δ,hδ,hb⟩ := hu _ hη
  refine ⟨δ,hδ,fun y hy => ?_⟩
  have hv (z) : |integrand f g y z - integrand f g x z| ≤ M*η := by
    rw [integrand,integrand,← mul_sub,abs_mul]
    have h₁ : RealDistance (y-z) (x-z) < δ := by
      simpa [RealDistance,p016_l14,Real.dist_eq] using hy
    exact mul_le_mul (hm z) (hb _ _ h₁).le (abs_nonneg _) hM.le
  change |F y - F x| < ε
  exact (estimate a b hab hs x y (M*η) hv).trans_lt (by linarith only [hsmall])

lemma darbouxConvolutionSupport (hf : Continuous f) (hg : Continuous g)
    (hs : SupportedOn a b f) (ht : SupportedOn c d g) :
    SupportedOn (a+c) (b+d) (DarbouxConvolution f g) := by
  intro x outside
  have zero : integrand f g x = fun _ => 0 := by
    funext y
    by_cases first : y ∈ Icc a b
    · have second : x-y ∉ Icc c d := fun h =>
        outside ⟨by linarith [first.1,h.1], by linarith [first.2,h.2]⟩
      rw [integrand, ht (x-y) second, mul_zero]
    · rw [integrand, hs y first, zero_mul]
  have area := convolutionAreaOn hf hg hs x
  rw [zero, ClosedIntervalArea] at area
  split at area
  · rename_i ordered
    exact area.lower.unique (RiemannArea.zero ordered).lower
  · exact area

theorem proposition_3_8_11_a (hf : Continuous f) (hg : Continuous g)
    (hs : CompactlySupported f) (ht : CompactlySupported g) :
    Continuous (DarbouxConvolution f g) ∧ CompactlySupported (DarbouxConvolution f g) := by
  constructor
  · apply continuousFromIntegralBound hf hg hs ht
    intro a b proper supported x y K bound
    have first := convolutionAreaOn hf hg supported y
    have second := convolutionAreaOn hf hg supported x
    simp only [ClosedIntervalArea, if_pos proper.le] at first second
    have above := compareAreas first second (δ := K) fun z _ => (abs_le.mp (bound z)).2
    have below := compareAreas second first (δ := K) fun z _ =>
      by linarith only [(abs_le.mp (bound z)).1]
    exact abs_le.mpr ⟨by linarith only [below], above⟩
  · obtain ⟨a,b,first⟩ := hs
    obtain ⟨c,d,second⟩ := ht
    exact ⟨a+c, b+d, darbouxConvolutionSupport hf hg first second⟩

abbrev ContinuousCompactConvolution := @proposition_3_8_11_a
abbrev exercise_3_8_4_a := @proposition_3_8_11_a
abbrev VerifyConvolutionContinuity := @exercise_3_8_4_a

end Tao.Analysis2.Chapter03
