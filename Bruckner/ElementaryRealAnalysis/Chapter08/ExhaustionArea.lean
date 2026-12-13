import Bruckner.ElementaryRealAnalysis.Chapter08.Exhaustion
import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.Real

/-! §8.1. Identity of the tagged limit with the integral, and Figures 8.1–8.2.
The figures use closed regions; touching sides of rectangles contribute no area. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

variable {n : ℕ}

theorem p507_l11 (f : ℝ → ℝ) :
    (∀ x, HasDerivAt f (x ^ 3) x) ↔ ∃ c : ℝ, f = fun x => x ^ 4 / 4 + c := by
  have hp (x : ℝ) : HasDerivAt (fun y : ℝ => y ^ 4 / 4) (x ^ 3) x := by
    have hd := (hasDerivAt_pow 4 x).div_const 4
    have he : ((4 : ℕ) : ℝ) * x ^ (4 - 1 : ℕ) / 4 = x ^ 3 := by norm_num <;> ring
    rwa [he] at hd
  constructor
  · intro hf
    have h (x : ℝ) : HasDerivAt (fun y => f y - y ^ 4 / 4) 0 x := by
      have hd := (hf x).sub (hp x)
      rw [sub_self] at hd
      exact hd
    refine ⟨f 0, funext fun x => ?_⟩
    have he := is_const_of_deriv_eq_zero (fun y => (h y).differentiableAt)
      (fun y => (h y).deriv) x 0
    change f x - x ^ 4 / 4 = f 0 - 0 ^ 4 / 4 at he
    linarith
  · rintro ⟨c, rfl⟩ x
    exact (hp x).add_const c

abbrev AllAntiderivativesOfTheCube := p507_l11

/-- Arbitrary fine tagged partitions, not just the equal meshes in the picture. -/
theorem p509_l28 {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) (hf : ContinuousOn f (Icc a b)) :
    ∃ I, HasCauchyIntegral f a b I ∧
      ∀ (m : ℕ → ℕ) (x t : ℕ → ℕ → ℝ),
        (∀ᶠ k in atTop, OrderedPartition a b (m k) (x k) ∧ TagsOn (m k) (x k) (t k)) →
        (∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, MeshBelow (m k) (x k) δ) →
        Tendsto (fun k => TaggedSum f (m k) (x k) (t k)) atTop (𝓝 I) := by
  obtain ⟨I, hI⟩ := theorem_8_1 hab hf
  refine ⟨I, ⟨hf, hI⟩, ?_⟩
  intro m x t ht hm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hI.2 ε hε
  filter_upwards [ht, hm δ hδ] with k hk hk'
  rw [Real.dist_eq]
  exact h _ _ _ hk.1 hk' hk.2

abbrev ContinuousFunctionsHaveCommonTaggedLimit := @p509_l28

theorem p511_l11 : HasCauchyIntegral (fun x => x ^ 3) 1 2 (15 / 4) := by
  obtain ⟨I, hI, h⟩ := p509_l28 (by norm_num : (1 : ℝ) < 2) p509_l18.1.continuousOn
  have ht : ∀ᶠ n in atTop, OrderedPartition 1 2 n (CubicGrid n) ∧
      TagsOn n (CubicGrid n) (fun i => CubicGrid n (i + 1)) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact ⟨(p508_l21 hn).1, rightTags (p508_l21 hn).1⟩
  have hm (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, MeshBelow n (CubicGrid n) δ := by
    filter_upwards [eventually_gt_atTop (0 : ℕ),
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ)] with n hn he
    intro i _
    exact ((p508_l21 hn).2 i).trans_lt he
  have hu : Tendsto CubicUpperArea atTop (𝓝 I) := by
    refine (h id CubicGrid (fun n i => CubicGrid n (i + 1)) ht hm).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(p508_l21 hn).2 i, mul_comm]
  rwa [tendsto_nhds_unique hu exercise_8_2_1] at hI

abbrev CubicIntegralFromExhaustion := p511_l11

theorem p507_l14 :
    (∫ x in (1 : ℝ)..2, x ^ 3) = 2 ^ 4 / 4 - 1 ^ 4 / 4 ∧
    (∫ x in (1 : ℝ)..2, x ^ 3) = 15 / 4 := by
  have h := ((definition_8_2_iff p511_l11.2.1 p511_l11.1).mp p511_l11).symm
  exact ⟨h.trans (by norm_num), h⟩

abbrev DefiniteIntegralOfTheCube := p507_l14

private theorem areaFromCauchy {a b I : ℝ} {f : ℝ → ℝ}
    (hi : HasCauchyIntegral f a b I) (hn : ∀ x ∈ Icc a b, 0 ≤ f x) :
    (volume.prod volume) (regionBetween (fun _ => 0) f (Icc a b)) = ENNReal.ofReal I := by
  have he := ((definition_8_2_iff hi.2.1 hi.1).mp hi).symm
  rw [intervalIntegral.integral_of_le hi.2.1.le, ← integral_Icc_eq_integral_Ioc] at he
  have h₀ : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hv := volume_regionBetween_eq_integral (μ := volume) (s := Icc a b)
    h₀.integrableOn_Icc hi.1.integrableOn_Icc measurableSet_Icc hn
  simpa only [Pi.sub_apply, sub_zero, he] using hv

theorem p508_l05 {a b : ℝ} {f g : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hg : ContinuousOn g (Icc a b)) (hd : ∀ x ∈ Ioo a b, HasDerivAt g (f x) x) :
    HasCauchyIntegral f a b (g b - g a) ∧
    (volume.prod volume) (regionBetween (fun _ => 0) f (Icc a b)) = ENNReal.ofReal (g b - g a) := by
  have h := continuous_hasRiemannIntegral hab hf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hg hd
    (ContinuousOn.intervalIntegrable_of_Icc hab.le hf)] at h
  exact ⟨⟨hf, h⟩, areaFromCauchy ⟨hf, h⟩ hn⟩

abbrev AreaByAntiderivative := @p508_l05

abbrev p508_l19 : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Icc 1 2 ∧ p.2 ∈ Icc 0 (p.1 ^ 3)}

abbrev CubicRegion := p508_l19

theorem figure_8_1 :
    Prod.fst '' CubicRegion = Icc 1 2 ∧
    (∀ x ∈ Icc (1 : ℝ) 2, IsLeast {y | (x, y) ∈ CubicRegion} 0 ∧
      IsGreatest {y | (x, y) ∈ CubicRegion} (x ^ 3)) ∧
    IsGreatest (Prod.snd '' CubicRegion) 8 := by
  have h (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) : 0 ≤ x ^ 3 :=
    pow_nonneg (zero_le_one.trans hx.1) _
  refine ⟨Subset.antisymm ?_ ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  · intro x hx
    exact ⟨(x, 0), ⟨hx, le_rfl, h x hx⟩, rfl⟩
  · intro x hx
    exact ⟨⟨⟨hx, le_rfl, h x hx⟩, fun _ hy => hy.2.1⟩,
      ⟨⟨hx, h x hx, le_rfl⟩, fun _ hy => hy.2.2⟩⟩
  · refine ⟨⟨(2, 8), by norm_num [CubicRegion, p508_l19, mem_Icc], rfl⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hp.2.2.trans ((p509_l18.2.monotone hp.1.2).trans_eq (by norm_num))

abbrev BoundariesOfTheCubicRegion := figure_8_1

theorem p508_l15 :
    (volume.prod volume).real CubicRegion = (∫ x in (1 : ℝ)..2, x ^ 3) ∧
    (volume.prod volume).real CubicRegion = 15 / 4 := by
  have h₀ : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hc := p509_l18.1
  have hcc : MeasurableSet CubicRegion :=
    measurableSet_region_between_cc h₀.measurable hc.measurable measurableSet_Icc
  have he : (volume.prod volume) CubicRegion =
      (volume.prod volume) (regionBetween (fun _ => 0) (fun x => x ^ 3) (Icc (1 : ℝ) 2)) := by
    rw [Measure.prod_apply hcc, Measure.prod_apply
      (measurableSet_regionBetween h₀.measurable hc.measurable measurableSet_Icc)]
    apply lintegral_congr
    intro x
    change volume {y : ℝ | x ∈ Icc 1 2 ∧ y ∈ Icc 0 (x ^ 3)} =
      volume {y : ℝ | x ∈ Icc 1 2 ∧ y ∈ Ioo 0 (x ^ 3)}
    by_cases hx : x ∈ Icc (1 : ℝ) 2
    · simp only [hx, true_and, setOf_mem_eq, Real.volume_Icc, Real.volume_Ioo]
    · simp only [hx, false_and]
  have hv := areaFromCauchy p511_l11
    (fun x hx => pow_nonneg (zero_le_one.trans hx.1) 3)
  have ha : (volume.prod volume).real CubicRegion = 15 / 4 := by
    rw [measureReal_def, he, hv, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 15 / 4)]
  exact ⟨ha.trans p507_l14.2.symm, ha⟩

abbrev AreaUnderTheCube := p508_l15

abbrev p508_l24 (n : ℕ) (t : ℕ → ℝ) : Set (ℝ × ℝ) :=
  ⋃ i ∈ Finset.range n, Icc (CubicGrid n i) (CubicGrid n (i + 1)) ×ˢ Icc 0 (t i ^ 3)

abbrev CubicRectangles := p508_l24

theorem p508_l24_area {t : ℕ → ℝ} (hn : 0 < n) (ht : TagsOn n (CubicGrid n) t) :
    (volume.prod volume).real (CubicRectangles n t) =
      ∑ i ∈ Finset.range n, t i ^ 3 * (1 / (n : ℝ)) := by
  have hp := (p508_l21 hn).1
  let R := fun i => Icc (CubicGrid n i) (CubicGrid n (i + 1)) ×ˢ Icc 0 (t i ^ 3)
  have hc (i : ℕ) : IsCompact (R i) := isCompact_Icc.prod isCompact_Icc
  have hd (i j : ℕ) (hij : i < j) (hj : j < n) :
      AEDisjoint (volume.prod volume) (R i) (R j) := by
    have h := ((Chapter04.p268_l06 hp).2 i j hij hj).set_prod_left
      (Icc 0 (t i ^ 3)) (Icc 0 (t j ^ 3))
    exact h.aedisjoint.congr (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm EventuallyEq.rfl)
      (Measure.set_prod_ae_eq Ioo_ae_eq_Icc.symm EventuallyEq.rfl)
  calc
    _ = ∑ i ∈ Finset.range n, (volume.prod volume).real (R i) := by
      refine measureReal_biUnion_finset₀ (s := Finset.range n) (f := R) ?_
        (fun i _ => (hc i).measurableSet.nullMeasurableSet) (fun i _ => (hc i).measure_ne_top)
      intro i hi j hj hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hd i j h (Finset.mem_range.mp hj)
      · exact (hd j i h (Finset.mem_range.mp hi)).symm
    _ = _ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have h₀ := zero_le_one.trans (cellSubset hp hi' (ht i hi')).1
      dsimp only [R]
      rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (hp.2.2.2 i hi').le,
        Real.volume_real_Icc_of_le (pow_nonneg h₀ 3), sub_zero, (p508_l21 hn).2 i, mul_comm]

abbrev AreaOfTaggedCubicRectangles := @p508_l24_area

theorem p508_l25 (hn : 0 < n) :
    CubicRegion ⊆ CubicRectangles n (fun i => CubicGrid n (i + 1)) ∧
    (volume.prod volume).real (CubicRectangles n (fun i => CubicGrid n (i + 1))) =
      CubicUpperArea n ∧ (volume.prod volume).real CubicRegion < CubicUpperArea n := by
  have hp := (p508_l21 hn).1
  refine ⟨?_, p508_l24_area hn (rightTags hp), ?_⟩
  · intro p hp'
    have hx := hp'.1
    rw [(Chapter04.p268_l06 hp).1] at hx
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp hx
    unfold CubicRectangles p508_l24
    exact mem_iUnion₂.mpr
      ⟨i, Finset.mem_range.mpr hi, h, hp'.2.1, hp'.2.2.trans (p509_l18.2.monotone h.2)⟩
  · rw [p508_l15.2, exercise_8_2_1_finite hn]
    have h : 0 < 1 / (n : ℝ) := by positivity
    nlinarith

abbrev OuterRectanglesStrictlyOverestimate := @p508_l25

theorem p508_l30 (hn : 0 < n) :
    CubicRectangles n (CubicGrid n) ⊆ CubicRegion ∧
    (volume.prod volume).real (CubicRectangles n (CubicGrid n)) = CubicLowerArea n ∧
    CubicLowerArea n < (volume.prod volume).real CubicRegion := by
  have hp := (p508_l21 hn).1
  refine ⟨?_, p508_l24_area hn (leftTags hp), ?_⟩
  · intro p hp'
    unfold CubicRectangles p508_l24 at hp'
    obtain ⟨i, hi, hx, hy⟩ := mem_iUnion₂.mp hp'
    exact ⟨cellSubset hp (Finset.mem_range.mp hi) hx, hy.1, hy.2.trans (p509_l18.2.monotone hx.1)⟩
  · rw [p508_l15.2, p509_l12_finite hn]
    have h : 0 < 1 / (n : ℝ) := by positivity
    have h' : 1 / (n : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.one_le_cast.mpr hn)
    nlinarith [mul_le_of_le_one_right h.le h']

abbrev InnerRectanglesStrictlyUnderestimate := @p508_l30

theorem figure_8_2 :
    CubicRectangles 4 (CubicGrid 4) ⊆ CubicRegion ∧
    CubicRegion ⊆ CubicRectangles 4 (fun i => CubicGrid 4 (i + 1)) ∧
    CubicGrid 4 1 = 5 / 4 ∧ CubicGrid 4 2 = 3 / 2 ∧ CubicGrid 4 3 = 7 / 4 ∧
    CubicLowerArea 4 = 187 / 64 ∧ CubicUpperArea 4 = 299 / 64 := by
  have h : 0 < (4 : ℕ) := by decide
  refine ⟨(p508_l30 h).1, (p508_l25 h).1, ?_⟩
  rw [p509_l12_finite h, exercise_8_2_1_finite h]
  norm_num [CubicGrid, p508_l22]

abbrev FourCellExhaustionOfTheCubicRegion := figure_8_2

end

end Bruckner.ElementaryRealAnalysis.Chapter08
