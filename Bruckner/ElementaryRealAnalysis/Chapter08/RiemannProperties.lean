import Bruckner.ElementaryRealAnalysis.Chapter08.CauchyPropertiesFTC
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannClasses
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannExamplesIntro
import Bruckner.ElementaryRealAnalysis.Chapter09.PompeiuInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! §8.7, PDF 545–548. Theorem 8.17 supplies both the ordinary
tagged-sum criterion and the identification of its value. Continuity
and differentiation at the endpoints are relative to the closed interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter06 MeasureTheory Set
open scoped Topology

variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem p545_l09 :
    (∀ (f : ℝ → ℝ) (a b I : ℝ), ContinuousOn f (Icc a b) →
      (HasCauchyIntegral f a b I ↔ HasRiemannIntegral f a b I)) ∧
    {g : ℝ → ℝ | ContinuousOn g (Icc 0 1)} ⊂ {g | RiemannIntegrable g 0 1} :=
  ⟨fun _ _ _ _ hc => p532_l26 hc, p534_l16.1⟩

abbrev RiemannProperlyExtendsCauchysFirstIntegral := p545_l09

theorem p545_l35 (hf : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hg : ∃ N : ℝ, ∀ x ∈ Icc b c, |f x| ≤ N) :
    ∃ K : ℝ, ∀ x ∈ Icc a c, |f x| ≤ K := by
  obtain ⟨M, hM⟩ := hf
  obtain ⟨N, hN⟩ := hg
  refine ⟨max M N, fun x hx => ?_⟩
  rcases le_total x b with h | h
  · exact (hM x ⟨hx.1, h⟩).trans (le_max_left _ _)
  · exact (hN x ⟨h, hx.2⟩).trans (le_max_right _ _)

abbrev BoundedOnAdjacentIntervalsGivesACommonBound := @p545_l35

private theorem memOfDiscontinuity {S : Set ℝ} {x : ℝ} (hs : IsClosed S)
    (hd : ¬ ContinuousWithinAt f S x) : x ∈ S := by
  by_contra hx
  exact hd (continuousWithinAt_of_notMem_closure (by rwa [hs.closure_eq]))

/-- With the common value `f b` on both closed intervals, continuity
from both sides already gives continuity at the join. -/
theorem p545_l37 (f : ℝ → ℝ) (hab : a ≤ b) (hbc : b ≤ c) :
    {x ∈ Icc a c | ¬ ContinuousWithinAt f (Icc a c) x} =
      {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x} ∪
      {x ∈ Icc b c | ¬ ContinuousWithinAt f (Icc b c) x} := by
  rw [← Icc_union_Icc_eq_Icc hab hbc]
  ext x
  constructor
  · rintro ⟨_, hd⟩
    rcases not_and_or.mp (mt continuousWithinAt_union.mpr hd) with hl | hr
    · exact Or.inl ⟨memOfDiscontinuity isClosed_Icc hl, hl⟩
    · exact Or.inr ⟨memOfDiscontinuity isClosed_Icc hr, hr⟩
  · rintro (⟨hx, hd⟩ | ⟨hx, hd⟩)
    · exact ⟨Or.inl hx, fun h => hd (h.mono subset_union_left)⟩
    · exact ⟨Or.inr hx, fun h => hd (h.mono subset_union_right)⟩

abbrev DiscontinuitiesOnAdjacentClosedIntervals := @p545_l37

theorem theorem_8_22 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable f b c) :
    RiemannIntegrable f a c ∧
      (∫ x in a..b, f x) + (∫ x in b..c, f x) = ∫ x in a..c, f x := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨J, hJ⟩ := hg
  obtain ⟨hb₁, hn₁⟩ := (theorem_8_17 hI.1).mp ⟨I, hI⟩
  obtain ⟨hb₂, hn₂⟩ := (theorem_8_17 hJ.1).mp ⟨J, hJ⟩
  refine ⟨(theorem_8_17 (hI.1.trans hJ.1)).mpr ⟨p545_l35 hb₁ hb₂, ?_⟩,
    intervalIntegral.integral_add_adjacent_intervals
      (theorem_8_17_value hI).1 (theorem_8_17_value hJ).1⟩
  rw [p545_l37 f hI.1.le hJ.1.le, definition_6_30_iff]
  exact measure_union_null ((definition_6_30_iff _).mp hn₁) ((definition_6_30_iff _).mp hn₂)

abbrev AdditivePropertyOfTheRiemannIntegral := @theorem_8_22

theorem p546_l22 (f g : ℝ → ℝ) (α β : ℝ) (S : Set ℝ) :
    {x ∈ S | ¬ ContinuousWithinAt (fun y => α * f y + β * g y) S x} ⊆
      {x ∈ S | ¬ ContinuousWithinAt f S x} ∪ {x ∈ S | ¬ ContinuousWithinAt g S x} := by
  rintro x ⟨hx, hd⟩
  by_cases hf : ContinuousWithinAt f S x
  · exact Or.inr ⟨hx, fun hg =>
      hd ((continuousWithinAt_const.mul hf).add (continuousWithinAt_const.mul hg))⟩
  exact Or.inl ⟨hx, hf⟩

abbrev LinearCombinationsIntroduceNoNewDiscontinuities := p546_l22

theorem p546_l24 (α β : ℝ) {M N : ℝ} (hf : ∀ x ∈ Icc a b, |f x| ≤ M)
    (hg : ∀ x ∈ Icc a b, |g x| ≤ N) :
    ∀ x ∈ Icc a b, |α * f x + β * g x| ≤ |α| * M + |β| * N := by
  intro x hx
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hf x hx) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _))

abbrev AbsoluteBoundForALinearCombination := @p546_l24

theorem theorem_8_23 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b)
    (α β : ℝ) :
    RiemannIntegrable (fun x => α * f x + β * g x) a b ∧
      (∫ x in a..b, α * f x + β * g x) =
        α * (∫ x in a..b, f x) + β * (∫ x in a..b, g x) := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨J, hJ⟩ := hg
  obtain ⟨⟨M, hM⟩, hnf⟩ := (theorem_8_17 hI.1).mp ⟨I, hI⟩
  obtain ⟨⟨N, hN⟩, hng⟩ := (theorem_8_17 hJ.1).mp ⟨J, hJ⟩
  constructor
  · refine (theorem_8_17 hI.1).mpr ⟨⟨_, p546_l24 α β hM hN⟩, ?_⟩
    exact (definition_6_30_iff _).mpr (measure_mono_null (p546_l22 f g α β _)
      (measure_union_null ((definition_6_30_iff _).mp hnf) ((definition_6_30_iff _).mp hng)))
  · rw [intervalIntegral.integral_add ((theorem_8_17_value hI).1.const_mul α)
      ((theorem_8_17_value hJ).1.const_mul β), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]

abbrev LinearPropertyOfTheRiemannIntegral := @theorem_8_23

theorem theorem_8_24 (hf : RiemannIntegrable f a b) (hg : RiemannIntegrable g a b)
    (hfg : ∀ x ∈ Icc a b, f x ≤ g x) :
    (∫ x in a..b, f x) ≤ ∫ x in a..b, g x := by
  obtain ⟨_, hI⟩ := hf
  obtain ⟨_, hJ⟩ := hg
  exact intervalIntegral.integral_mono_on hI.1.le
    (theorem_8_17_value hI).1 (theorem_8_17_value hJ).1 hfg

abbrev MonotonePropertyOfTheRiemannIntegral := @theorem_8_24

theorem theorem_8_25 (hf : RiemannIntegrable f a b) :
    RiemannIntegrable (fun x => |f x|) a b ∧ |∫ x in a..b, f x| ≤ ∫ x in a..b, |f x| := by
  refine ⟨corollary_8_21 hf, ?_⟩
  obtain ⟨_, hI⟩ := hf
  exact intervalIntegral.abs_integral_le_integral_abs hI.1.le

abbrev AbsolutePropertyOfTheRiemannIntegral := @theorem_8_25

theorem p547_l05 (hf : RiemannIntegrable f a b) :
    -(∫ x in a..b, |f x|) ≤ (∫ x in a..b, f x) ∧
      (∫ x in a..b, f x) ≤ ∫ x in a..b, |f x| :=
  abs_le.mp (theorem_8_25 hf).2

abbrev TwoSidedAbsoluteRiemannIntegralBounds := @p547_l05

theorem p547_l48 (hf : RiemannIntegrable f a b) :
    IndefiniteIntegral f a a = 0 ∧
      ∀ x ∈ Ioc a b, HasRiemannIntegral f a x (IndefiniteIntegral f a x) := by
  obtain ⟨I, hI⟩ := hf
  obtain ⟨⟨M, hM⟩, hn⟩ := (theorem_8_17 hI.1).mp ⟨I, hI⟩
  refine ⟨intervalIntegral.integral_same, ?_⟩
  intro x hx
  have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc le_rfl hx.2
  have hi : RiemannIntegrable f a x := by
    refine (theorem_8_17 hx.1).mpr ⟨⟨M, fun y hy => hM y (hs hy)⟩, ?_⟩
    refine (definition_6_30_iff _).mpr (measure_mono_null ?_ ((definition_6_30_iff _).mp hn))
    exact fun _ hy => ⟨hs hy.1, fun hc => hy.2 (hc.mono hs)⟩
  exact (riemannIntegral_iff hi).mpr rfl

abbrev IndefiniteRiemannIntegralValuesAndInitialZero := @p547_l48

theorem theorem_8_26 (hf : RiemannIntegrable f a b) :
    ContinuousOn (IndefiniteIntegral f a) (Icc a b) ∧
      ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
        HasDerivWithinAt (IndefiniteIntegral f a) (f x) (Icc a b) x := by
  obtain ⟨_, hI⟩ := hf
  have hi := (theorem_8_17_value hI).1
  have hi' : IntegrableOn f (Icc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hI.1.le).mp hi
  refine ⟨(intervalIntegral.continuousOn_primitive_interval' hi
    (show a ∈ uIcc a b from left_mem_uIcc)).mono Icc_subset_uIcc, ?_⟩
  intro x hx hc
  letI : Fact (x ∈ Icc a b) := ⟨hx⟩
  have hax : IntervalIntegrable f volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1).mpr
      (hi'.mono_set (Icc_subset_Icc le_rfl hx.2))
  have hm : StronglyMeasurableAtFilter f (𝓝[Icc a b] x) :=
    ⟨Icc a b, self_mem_nhdsWithin, hi'.integrable.aestronglyMeasurable⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right (s := Icc a b) hax hm hc

abbrev DifferentiationOfTheIndefiniteRiemannIntegral := @theorem_8_26

theorem theorem_8_27 {a b : ℝ} {f F : ℝ → ℝ} (hf : RiemannIntegrable f a b)
    (hF : ∀ x ∈ Icc a b, HasDerivWithinAt F (f x) (Icc a b) x) :
    HasRiemannIntegral f a b (F b - F a) := by
  apply (riemannIntegral_iff hf).mpr
  obtain ⟨_, hI⟩ := hf
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hI.1.le
    (fun x hx => (hF x hx).continuousWithinAt)
    (fun x hx => (hF x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))
    (theorem_8_17_value hI).1).symm

abbrev RiemannIntegralOfADerivative := @theorem_8_27

private theorem denseZerosRiemannValue {I : ℝ} (hI : HasRiemannIntegral f a b I)
    (hz : Icc a b ⊆ closure {x ∈ Icc a b | f x = 0}) : I = 0 := by
  by_contra hne
  obtain ⟨δ, hδ, hclose⟩ := hI.2 |I| (abs_pos.mpr hne)
  obtain ⟨n, p, hp, hm⟩ := Chapter05.p344_l24 hI.1 hδ
  have htag (i : ℕ) (hi : i < n) : ∃ z ∈ Icc (p i) (p (i + 1)), f z = 0 := by
    obtain ⟨x, hl, hr⟩ := exists_between (hp.2.2.2 i hi)
    have hx : x ∈ Ioo (p i) (p (i + 1)) := ⟨hl, hr⟩
    have hd := hz (cellSubset hp hi (Ioo_subset_Icc_self hx))
    obtain ⟨z, hz', _, he⟩ := mem_closure_iff.mp hd _ isOpen_Ioo hx
    exact ⟨z, Ioo_subset_Icc_self hz', he⟩
  obtain ⟨t, ht, he⟩ := p533_l34 (n := n) (x := p) (fun _ z => f z = 0) htag
  have hs : TaggedSum f n p t = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [he i (Finset.mem_range.mp hi), mul_zero]
  have h := hclose n p t hp hm ht
  rw [hs, zero_sub, abs_neg] at h
  exact (lt_irrefl _) h

/-- The warning before 8.26: the inverse in §9.7 increases strictly,
whereas its derivative admits zero-height tags in every cell. -/
theorem p547_l43 :
    ∃ (a b : ℝ) (F : ℝ → ℝ), a < b ∧ DifferentiableOn ℝ F (Icc a b) ∧
      (∃ M : ℝ, 0 < M ∧ ∀ x ∈ Icc a b, |derivWithin F (Icc a b) x| ≤ M) ∧
      ¬ RiemannIntegrable (derivWithin F (Icc a b)) a b := by
  obtain ⟨q, hq⟩ := Chapter09.p606_l19_exists
  obtain ⟨hd, hb, hz, _⟩ := Chapter09.p606_l29 hq
  have hab := (Chapter09.exercise_9_7_6 hq).1
  refine ⟨Chapter09.PompeiuSeries q 0, Chapter09.PompeiuSeries q 1,
    Chapter09.PompeiuInverse q, hab, hd, hb, ?_⟩
  intro hi
  have hI := theorem_8_27 (F := Chapter09.PompeiuInverse q) hi
    (fun x hx => (hd x hx).hasDerivWithinAt)
  have hm := (Chapter09.exercise_9_7_9 hq).2
    (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  exact (sub_pos.mpr hm).ne' (denseZerosRiemannValue hI hz.symm.subset)

abbrev ABoundedDerivativeNeedNotBeRiemannIntegrable := p547_l43

end Bruckner.ElementaryRealAnalysis.Chapter08
