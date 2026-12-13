import Bruckner.ElementaryRealAnalysis.Chapter07.DerivativeDarbouxProducts
import Bruckner.ElementaryRealAnalysis.Chapter07.DiscontinuousDerivative
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-! §7.9, Exercises 1(a–c), 2 and 7. The reciprocal cosine in Note 203
is prescribed off zero; its primitive has derivative zero at zero. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Set Filter Real
open scoped Topology

theorem p467_l14 : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧ ¬ ContinuousAt (deriv f) 0 :=
  ⟨QuadraticSineWave, example_7_17.1, fun h => (example_7_17.2 0).mp h rfl⟩

abbrev IntermediateValueDerivativeNeedNotBeContinuous := p467_l14

theorem exercise_7_9_1_a : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
    deriv f '' Icc 0 1 = Icc 0 2 := by
  refine ⟨fun x => x ^ 2, fun x => (example_7_2 x).2.differentiableAt, ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [(example_7_2 x).2.deriv]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · intro hy
    refine ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [(example_7_2 _).2.deriv]
    ring

abbrev ClosedDerivativeIntervalOnCompactDomain := exercise_7_9_1_a

theorem note_203 : ∃ f : ℝ → ℝ, f 0 = 0 ∧ HasDerivAt f 0 0 ∧
    ∀ x : ℝ, x ≠ 0 → HasDerivAt f (cos (1 / x)) x := by
  let u := fun x : ℝ => 2 * (x * sin (1 / x))
  have hu : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_const.mul Chapter05.exercise_5_4_25_application.2
    have hi : ContinuousAt (fun t : ℝ => 1 / t) x := continuousAt_const.div continuousAt_id hx
    exact continuousAt_const.mul (continuousAt_id.mul (Real.continuous_sin.continuousAt.comp hi))
  let P := fun y => ∫ x in (0 : ℝ)..y, u x
  have hp (y : ℝ) : HasDerivAt P (u y) y :=
    intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable _ _)
      hu.aestronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt
  refine ⟨P - QuadraticSineWave, ?_, ?_, ?_⟩
  · simp [P, p443_l24.1]
  · exact ((hp 0).sub p443_l24.2.2).congr_deriv (by simp [u])
  · intro x hx
    exact ((hp x).sub (p443_l32 hx)).congr_deriv (by unfold u; ring)

abbrev PrimitiveOfReciprocalCosineFromQuadraticSine := note_203

private theorem cosineLevel {d b : ℝ} (hd : d ∈ Icc (-1 : ℝ) 1) (hb : 0 < b) :
    ∃ x ∈ Ioo 0 b, cos (1 / x) = d := by
  rw [← Real.range_cos] at hd
  obtain ⟨u, hu⟩ := hd
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / b - u) / (2 * π))
  let t := u + n * (2 * π)
  have ht : 1 / b < t := by
    unfold t
    linarith [(div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn]
  have hp := (one_div_pos.mpr hb).trans ht
  refine ⟨1 / t, ⟨one_div_pos.mpr hp, (one_div_lt hp hb).mpr ht⟩, ?_⟩
  rw [one_div_one_div]
  exact (cos_add_nat_mul_two_pi u n).trans hu

private theorem cosinePrimitiveDifferentiable {f : ℝ → ℝ} (h₀ : HasDerivAt f 0 0)
    (h : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (cos (1 / x)) x) : Differentiable ℝ f := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact h₀.differentiableAt
  exact (h x hx).differentiableAt

theorem exercise_7_9_1_b : ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
    deriv g '' Icc 0 1 = Ioo (-1) 1 := by
  obtain ⟨f, _, h₀, h⟩ := note_203
  have hlin : Differentiable ℝ (fun x : ℝ => 1 - x) :=
    fun x => ((hasDerivAt_id' x).const_sub 1).differentiableAt
  have hcont : Continuous (deriv (fun x : ℝ => 1 - x)) := by
    rw [deriv_const_sub_id']
    exact continuous_const
  obtain ⟨g, hg⟩ := exercise_7_9_4 hlin hcont (cosinePrimitiveDifferentiable h₀ h)
  have hd : Differentiable ℝ g := fun x => (hg x).differentiableAt
  have hs : (deriv g '' Icc 0 1).OrdConnected := ordConnected_Icc.image_deriv (fun x _ => hd x)
  refine ⟨g, hd, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [(hg x).deriv]
    rcases eq_or_ne x 0 with rfl | hn
    · norm_num [h₀.deriv]
    dsimp only
    rw [(h x hn).deriv]
    have hpos := hx.1.lt_of_ne hn.symm
    have hlt : |(1 - x) * cos (1 / x)| < 1 := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2)]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr hx.2) (abs_cos_le_one _)).trans_lt
        (sub_lt_self _ hpos)
    exact abs_lt.mp hlt
  · intro y hy
    obtain ⟨x, hx, hx'⟩ := cosineLevel (d := -1) (by norm_num)
      (lt_min zero_lt_one (show 0 < 1 + y by linarith [hy.1]))
    obtain ⟨z, hz, hz'⟩ := cosineLevel (d := 1) (by norm_num)
      (lt_min zero_lt_one (sub_pos.mpr hy.2))
    have hx1 := lt_min_iff.mp hx.2
    have hz1 := lt_min_iff.mp hz.2
    refine hs.out (mem_image_of_mem (deriv g) (show x ∈ Icc 0 1 from ⟨hx.1.le, hx1.1.le⟩))
      (mem_image_of_mem (deriv g) (show z ∈ Icc 0 1 from ⟨hz.1.le, hz1.1.le⟩)) ?_
    rw [mem_Icc, (hg x).deriv, (hg z).deriv]
    dsimp only
    rw [(h x hx.1.ne').deriv, (h z hz.1.ne').deriv,
      hx', hz']
    constructor <;> linarith [hx1.2, hz1.2]

abbrev OpenDerivativeIntervalOnCompactDomain := exercise_7_9_1_b

theorem exercise_7_9_1_c : ∃ g : ℝ → ℝ, Differentiable ℝ g ∧
    deriv g '' Icc 0 (1 / π) = Ico (-1 - 3 * (1 / π) ^ 2) 1 := by
  obtain ⟨f, _, h₀, h⟩ := note_203
  let b := 1 / π
  have hb : 0 < b := one_div_pos.mpr pi_pos
  let g := fun x : ℝ => f x - x ^ 3
  have hf := cosinePrimitiveDifferentiable h₀ h
  have hg (x : ℝ) : HasDerivAt g (deriv f x - 3 * x ^ 2) x := by
    exact ((hf x).hasDerivAt.sub (hasDerivAt_pow 3 x)).congr_deriv (by norm_num)
  have hd : Differentiable ℝ g := fun x => (hg x).differentiableAt
  have hs : (deriv g '' Icc 0 b).OrdConnected := ordConnected_Icc.image_deriv (fun x _ => hd x)
  have hl : -1 - 3 * b ^ 2 ∈ deriv g '' Icc 0 b := by
    refine ⟨b, right_mem_Icc.mpr hb.le, ?_⟩
    rw [(hg b).deriv, (h b hb.ne').deriv]
    simp [b, one_div_one_div]
  refine ⟨g, hd, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    change x ∈ Icc 0 b at hx
    change deriv g x ∈ Ico (-1 - 3 * b ^ 2) 1
    rw [(hg x).deriv]
    rcases eq_or_ne x 0 with rfl | hn
    · rw [h₀.deriv]
      constructor <;> nlinarith [sq_nonneg b]
    rw [(h x hn).deriv]
    have hx2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hx.1 hx.2 2
    exact ⟨by linarith [neg_one_le_cos (1 / x)], by linarith [cos_le_one (1 / x), sq_pos_of_ne_zero hn]⟩
  · intro y hy
    have hδ : 0 < min b (min 1 ((1 - y) / 3)) :=
      lt_min hb (lt_min zero_lt_one (by linarith [hy.2]))
    obtain ⟨x, hx, he⟩ := cosineLevel (d := 1) (by norm_num) hδ
    obtain ⟨hxb, hx'⟩ := lt_min_iff.mp hx.2
    obtain ⟨hx1, hxy⟩ := lt_min_iff.mp hx'
    refine hs.out hl (mem_image_of_mem (deriv g) (show x ∈ Icc 0 b from ⟨hx.1.le, hxb.le⟩))
      ⟨hy.1, ?_⟩
    rw [(hg x).deriv, (h x hx.1.ne').deriv, he]
    nlinarith [mul_nonneg hx.1.le (sub_nonneg.mpr hx1.le)]

abbrev HalfOpenDerivativeIntervalByCubicPerturbation := exercise_7_9_1_c

/-- The displayed inequality is failure to tend to the point value, not two unequal
finite values: in this example the punctured limit does not exist at all. -/
theorem exercise_7_9_2_a : ∃ f : ℝ → ℝ, Differentiable ℝ f ∧
    ¬ ∃ L : ℝ, Tendsto (deriv f) (𝓝[≠] 0) (𝓝 L) :=
  ⟨QuadraticSineWave, example_7_17.1, exercise_7_4_1.2⟩

abbrev DifferentiableFunctionWithoutDerivativeLimit := exercise_7_9_2_a

theorem exercise_7_9_2_b {f : ℝ → ℝ} {z L : ℝ} (hc : ContinuousAt f z)
    (hd : ∀ᶠ x in 𝓝[≠] z, DifferentiableAt ℝ f x)
    (ht : Tendsto (deriv f) (𝓝[≠] z) (𝓝 L)) :
    HasDerivAt f L z ∧ ContinuousAt (deriv f) z := by
  let S := {x | DifferentiableAt ℝ f x}
  have hs : S ∈ 𝓝[≠] z := hd
  have hf : DifferentiableOn ℝ f S := fun x hx =>
    (show DifferentiableAt ℝ f x from hx).differentiableWithinAt
  have hl := hasDerivWithinAt_Iic_of_tendsto_deriv hf hc.continuousWithinAt
    (nhdsLT_le_nhdsNE z hs) (ht.mono_left (nhdsLT_le_nhdsNE z))
  have hr := hasDerivWithinAt_Ici_of_tendsto_deriv hf hc.continuousWithinAt
    (nhdsGT_le_nhdsNE z hs) (ht.mono_left (nhdsGT_le_nhdsNE z))
  have h := hl.union hr
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h
  exact ⟨h, continuousAt_iff_punctured_nhds.mpr (by rw [h.deriv]; exact ht)⟩

abbrev FinitePuncturedDerivativeLimitGivesContinuousDerivative := @exercise_7_9_2_b

theorem exercise_7_9_2_unique {f : ℝ → ℝ} {z L : ℝ} (hf : Differentiable ℝ f)
    (ht : Tendsto (deriv f) (𝓝[≠] z) (𝓝 L)) : deriv f z = L :=
  (exercise_7_9_2_b (hf z).continuousAt (Eventually.of_forall hf) ht).1.deriv

abbrev ExistingFiniteDerivativeLimitCannotDiffer := @exercise_7_9_2_unique

theorem exercise_7_9_7 : ∃ g : ℝ → ℝ, Differentiable ℝ g ∧ StrictMono g ∧
    ¬ ContinuousAt (deriv g) 0 := by
  obtain ⟨f, _, h₀, h⟩ := note_203
  have hf := cosinePrimitiveDifferentiable h₀ h
  let g := fun x : ℝ => 2 * x + f x
  have hg (x : ℝ) : HasDerivAt g (2 + deriv f x) x :=
    (((hasDerivAt_id' x).const_mul 2).add (hf x).hasDerivAt).congr_deriv (by ring)
  refine ⟨g, fun x => (hg x).differentiableAt, strictMono_of_deriv_pos ?_, ?_⟩
  · intro x
    rw [(hg x).deriv]
    rcases eq_or_ne x 0 with rfl | hx
    · norm_num [h₀.deriv]
    rw [(h x hx).deriv]
    linarith [neg_one_le_cos (1 / x)]
  · intro hc
    obtain ⟨δ, hδ, hs⟩ := Metric.continuousAt_iff.mp hc 1 zero_lt_one
    obtain ⟨x, hx, he⟩ := cosineLevel (d := 1) (by norm_num) hδ
    have hdist : dist x 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]
      exact hx.2
    have hu := hs hdist
    rw [Real.dist_eq, (hg x).deriv, (hg 0).deriv, (h x hx.1.ne').deriv, he, h₀.deriv] at hu
    norm_num at hu

abbrev IncreasingDifferentiableMapWithDiscontinuousDerivative := exercise_7_9_7

end Bruckner.ElementaryRealAnalysis.Chapter07
