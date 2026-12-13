import Bruckner.ElementaryRealAnalysis.Chapter05.LimitExtremes
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic.Ring

/-! §§7.1–7.2.1. The book allows infinite slopes but reserves
differentiability for finite slopes. Limits on a missing side are not
derivatives. On a subset of the interval the interval remains the domain. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {x : ℝ}

theorem p418_l14 (f : ℝ → ℝ) (x y : ℝ) (hne : y ≠ x) :
    slope f x y = (f y - f x) / (y - x) ∧
      f x + slope f x y * (y - x) = f y := by
  refine ⟨slope_def_field f x y, ?_⟩
  rw [slope_def_field, div_mul_cancel₀ _ (sub_ne_zero.mpr hne), add_comm, sub_add_cancel]

abbrev SecantSlopeAndNetChange := p418_l14

theorem p419_l15 (f : ℝ → ℝ) (x d : ℝ) :
    HasDerivAt f d x ↔ Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) (𝓝 d) := by
  exact Chapter05.p287_l14 f x d

abbrev TangentSlopeAsLimitOfSecants := p419_l15

def definition_7_1 (f : ℝ → ℝ) (d : EReal) (I : Set ℝ) (x : ℝ) : Prop :=
  x ∈ I ∧ (𝓝[I \ {x}] x).NeBot ∧
    Tendsto (fun y => (slope f x y : EReal)) (𝓝[I \ {x}] x) (𝓝 d)

abbrev HasExtendedDerivativeWithin := definition_7_1

theorem definition_7_1_finite (hx : x ∈ I) (ha : x ∈ derivedSet I) (f : ℝ → ℝ) (d : ℝ) :
    HasExtendedDerivativeWithin f d I x ↔ HasDerivWithinAt f d I x := by
  have hn := (Chapter05.p285_l11 I x).mp ha
  simp only [HasExtendedDerivativeWithin, definition_7_1, hx, hn, true_and,
    EReal.tendsto_coe, hasDerivWithinAt_iff_tendsto_slope]

abbrev FiniteExtendedSlopeIffRelativeDerivative := @definition_7_1_finite

theorem p420_l15 (hx : x ∈ I) (ha : x ∈ derivedSet I) (f : ℝ → ℝ) :
    DifferentiableWithinAt ℝ f I x ↔ ∃ d : ℝ, HasExtendedDerivativeWithin f d I x := by
  simp_rw [definition_7_1_finite hx ha]
  exact ⟨fun h => ⟨_, h.hasDerivWithinAt⟩, fun ⟨_, h⟩ => h.differentiableWithinAt⟩

abbrev DifferentiabilityMeansFiniteSlope := @p420_l15

theorem p420_l16 (f : ℝ → ℝ) {E : Set ℝ} (hE : E ⊆ I) (ha : E ⊆ derivedSet I) :
    (∀ x ∈ E, DifferentiableWithinAt ℝ f I x) ↔
      ∀ x ∈ E, ∃ d : ℝ, HasExtendedDerivativeWithin f d I x := by
  exact forall_congr' fun _ => forall_congr' fun hx => p420_l15 (hE hx) (ha hx) f

abbrev DifferentiableOnSubsetWithOriginalDomain := @p420_l16

theorem p420_l18 (hx : x ∈ I) (ha : x ∈ derivedSet I) (f : ℝ → ℝ) :
    (HasExtendedDerivativeWithin f ⊤ I x ↔ Tendsto (slope f x) (𝓝[I \ {x}] x) atTop) ∧
    (HasExtendedDerivativeWithin f ⊥ I x ↔ Tendsto (slope f x) (𝓝[I \ {x}] x) atBot) := by
  have hn := (Chapter05.p285_l11 I x).mp ha
  simp only [HasExtendedDerivativeWithin, definition_7_1, hx, hn, true_and,
    EReal.tendsto_coe_nhds_top_iff, EReal.tendsto_coe_nhds_bot_iff, iff_self, and_self]

abbrev InfiniteSlopesByOrderFilters := @p420_l18

theorem example_7_2 (x : ℝ) :
    (∀ y : ℝ, y ≠ x → (y ^ 2 - x ^ 2) / (y - x) = y + x) ∧
      HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
  have he (y : ℝ) (h : y ≠ x) : (y ^ 2 - x ^ 2) / (y - x) = y + x := by
    apply (div_eq_iff (sub_ne_zero.mpr h)).mpr
    ring
  refine ⟨he, (p419_l15 _ _ _).mpr ?_⟩
  have ht : Tendsto (fun y : ℝ => y + x) (𝓝[≠] x) (𝓝 (2 * x)) := by
    rw [two_mul]
    exact (tendsto_id.mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
  exact ht.congr' (eventually_nhdsWithin_of_forall fun y hy => (he y hy).symm)

abbrev DerivativeOfSquareByCancellation := example_7_2

theorem p420_l39 {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) (d : EReal) :
    (HasExtendedDerivativeWithin f d (Icc a b) a ↔
      Tendsto (fun y => (slope f a y : EReal)) (𝓝[>] a) (𝓝 d)) ∧
    (HasExtendedDerivativeWithin f d (Icc a b) b ↔
      Tendsto (fun y => (slope f b y : EReal)) (𝓝[<] b) (𝓝 d)) := by
  unfold HasExtendedDerivativeWithin definition_7_1
  rw [Icc_sdiff_left, Icc_sdiff_right, nhdsWithin_Ioc_eq_nhdsGT hab, nhdsWithin_Ico_eq_nhdsLT hab]
  exact ⟨⟨fun h => h.2.2, fun h => ⟨left_mem_Icc.mpr hab.le, inferInstance, h⟩⟩,
    ⟨fun h => h.2.2, fun h => ⟨right_mem_Icc.mpr hab.le, inferInstance, h⟩⟩⟩

abbrev ClosedIntervalEndpointSlopesAreOneSided := @p420_l39

def definition_7_3_right (f : ℝ → ℝ) (d : EReal) (I : Set ℝ) (x : ℝ) : Prop :=
  x ∈ I ∧ (𝓝[I ∩ Ioi x] x).NeBot ∧
    Tendsto (fun y => (slope f x y : EReal)) (𝓝[I ∩ Ioi x] x) (𝓝 d)

abbrev HasRightDerivativeOn := definition_7_3_right

def definition_7_3_left (f : ℝ → ℝ) (d : EReal) (I : Set ℝ) (x : ℝ) : Prop :=
  x ∈ I ∧ (𝓝[I ∩ Iio x] x).NeBot ∧
    Tendsto (fun y => (slope f x y : EReal)) (𝓝[I ∩ Iio x] x) (𝓝 d)

abbrev HasLeftDerivativeOn := definition_7_3_left

theorem exercise_7_2_8 (hx : x ∈ interior I) (f : ℝ → ℝ) (d : EReal) :
    HasExtendedDerivativeWithin f d I x ↔
      HasRightDerivativeOn f d I x ∧ HasLeftDerivativeOn f d I x := by
  have hm := mem_interior_iff_mem_nhds.mp hx
  have hr : 𝓝[I ∩ Ioi x] x = 𝓝[>] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)
  have hl : 𝓝[I ∩ Iio x] x = 𝓝[<] x :=
    nhdsWithin_inter_of_mem (mem_nhdsWithin_of_mem_nhds hm)
  unfold HasExtendedDerivativeWithin definition_7_1 HasRightDerivativeOn definition_7_3_right
    HasLeftDerivativeOn definition_7_3_left
  rw [Chapter05.LimitExtremes.split_puncture, hr, hl, tendsto_sup]
  exact ⟨fun h => ⟨⟨h.1, inferInstance, h.2.2.1⟩, ⟨h.1, inferInstance, h.2.2.2⟩⟩,
    fun h => ⟨interior_subset hx, sup_neBot.mpr (Or.inl h.1.2.1), h.1.2.2, h.2.2.2⟩⟩

abbrev ExtendedDerivativeIffMatchingSideSlopes := @exercise_7_2_8

theorem example_7_4 :
    HasRightDerivativeOn abs 1 univ 0 ∧ HasLeftDerivativeOn abs (-1) univ 0 ∧
      ¬ DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
  have hr : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := mem_Ioi.mp hy
    rw [slope_def_field, abs_zero, sub_zero, sub_zero, abs_of_pos h, div_self h.ne']
  have hl : Tendsto (slope (abs : ℝ → ℝ) 0) (𝓝[<] 0) (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have h := mem_Iio.mp hy
    rw [slope_def_field, abs_zero, sub_zero, sub_zero, abs_of_neg h, neg_div, div_self h.ne]
  unfold HasRightDerivativeOn definition_7_3_right HasLeftDerivativeOn definition_7_3_left
  rw [univ_inter, univ_inter]
  refine ⟨⟨mem_univ _, inferInstance, ?_⟩, ⟨mem_univ _, inferInstance, ?_⟩, ?_⟩
  · simpa only [EReal.coe_one] using EReal.tendsto_coe.mpr hr
  · simpa only [EReal.coe_neg, EReal.coe_one] using EReal.tendsto_coe.mpr hl
  · intro hd
    obtain ⟨hL, hR⟩ := hasDerivAt_iff_tendsto_slope_left_right.mp hd.hasDerivAt
    have he := (tendsto_nhds_unique hl hL).trans (tendsto_nhds_unique hR hr)
    norm_num at he

abbrev AbsoluteValueHasOppositeSideSlopes := example_7_4

theorem example_7_5 {f : ℝ → ℝ} (h : ∀ᶠ x in 𝓝 (0 : ℝ), |f x| ≤ x ^ 2) :
    f 0 = 0 ∧ HasDerivAt f 0 0 := by
  have hz : f 0 = 0 := by simpa using h.self_of_nhds
  refine ⟨hz, (p419_l15 _ _ _).mpr ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε)] with y hy hn hb
  have hne : y ≠ 0 := hn
  rw [Real.dist_eq, hz, sub_zero, sub_zero, sub_zero, abs_div]
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hb
  apply lt_of_le_of_lt _ hb
  rw [div_le_iff₀ (abs_pos.mpr hne), ← sq, sq_abs]
  exact hy

abbrev QuadraticTrapGivesZeroDerivative := @example_7_5

theorem p423_l04 (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ)
    (h : DifferentiableOn ℝ (iteratedDerivWithin n f I) I) :
    ∀ x ∈ I, HasDerivWithinAt (iteratedDerivWithin n f I)
      (iteratedDerivWithin (n + 1) f I x) I x := by
  intro x hx
  rw [iteratedDerivWithin_succ]
  exact (h x hx).hasDerivWithinAt

abbrev HigherDerivativesByRelativeDifferentiation := p423_l04

end Bruckner.ElementaryRealAnalysis.Chapter07
