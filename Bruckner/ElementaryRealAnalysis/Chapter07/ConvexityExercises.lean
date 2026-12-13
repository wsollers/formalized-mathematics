import Bruckner.ElementaryRealAnalysis.Chapter05.DarbouxExercises
import Bruckner.ElementaryRealAnalysis.Chapter07.ConvexityCriteria
import Mathlib.Data.Set.Order
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Monotone

/-! §7.10, Exercises 1–6 and Notes 207–208. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter07

open Filter Set
open scoped Topology

variable {I : Set ℝ} {f g : ℝ → ℝ} {a b x : ℝ}

private theorem determinant_sign (f : ℝ → ℝ) {x y z : ℝ} (hxy : x < y) (hyz : y < z) :
    0 ≤ Matrix.det !![1, x, f x; 1, y, f y; 1, z, f z] ↔
      (f y - f x) / (y - x) ≤ (f z - f y) / (z - y) := by
  rw [Matrix.det_fin_three, div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz)]
  change 0 ≤ 1 * y * f z - 1 * f y * z - x * 1 * f z + x * f y * 1 +
    f x * 1 * z - f x * y * 1 ↔ _
  constructor <;> intro h <;> linarith

theorem exercise_7_10_1 (hI : I.OrdConnected) (f : ℝ → ℝ) :
    ConvexOn ℝ I f ↔ ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, x < y → y < z →
      0 ≤ Matrix.det !![1, x, f x; 1, y, f y; 1, z, f z] := by
  constructor
  · intro hf x hx y _ z hz hxy hyz
    exact (determinant_sign f hxy hyz).mpr (hf.slope_mono_adjacent hx hz hxy hyz)
  · intro h
    apply convexOn_of_slope_mono_adjacent hI.convex
    intro x y z hx hz hxy hyz
    exact (determinant_sign f hxy hyz).mp
      (h x hx y (hI.out hx hz ⟨hxy.le, hyz.le⟩) z hz hxy hyz)

abbrev ConvexityByOrderedThreeRowDeterminants := @exercise_7_10_1

theorem exercise_7_10_2 (hf : ConvexOn ℝ I f) (hg : ConvexOn ℝ I g)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    ConvexOn ℝ I (fun x => α * f x + β * g x) :=
  (hf.smul hα).add (hg.smul hβ)

abbrev NonnegativeLinearCombinationsPreserveConvexity := @exercise_7_10_2

theorem note_207 (hf : ConvexOn ℝ I f) (hg : ConvexOn ℝ (f '' I) g)
    (hm : MonotoneOn g (f '' I)) : ConvexOn ℝ I (g ∘ f) :=
  hg.comp hf hm

abbrev ConvexCompositionWithNondecreasingOuterFunction := @note_207

theorem exercise_7_10_3 :
    ∃ f g : ℝ → ℝ, ConvexOn ℝ univ f ∧ ConvexOn ℝ univ g ∧
      ConvexOn ℝ (f '' univ) g ∧ ¬ MonotoneOn g (f '' univ) ∧
        ¬ ConvexOn ℝ univ (g ∘ f) := by
  have hg : ConvexOn ℝ univ (fun x : ℝ => -x) :=
    (concaveOn_id (convex_univ : Convex ℝ (Set.univ : Set ℝ))).neg
  have he : (abs : ℝ → ℝ) '' univ = Ici 0 := by
    ext y
    constructor
    · rintro ⟨x, _, rfl⟩
      exact abs_nonneg x
    · intro hy
      exact ⟨y, mem_univ _, abs_of_nonneg hy⟩
  refine ⟨abs, fun x => -x, p471_l13.1, hg, ?_, ?_, ?_⟩
  · rw [he]
    exact hg.subset (subset_univ _) (convex_Ici _)
  · rw [he]
    intro hm
    have h := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
    norm_num at h
  · intro hc
    have h := (equation_7_13 hc.1.ordConnected _).mp hc (-1) (mem_univ _) 1
      (mem_univ _) (1 / 2) (by constructor <;> norm_num)
    norm_num [Function.comp_def] at h

abbrev NegativeAbsoluteValueRefutesUnrestrictedComposition := exercise_7_10_3

private theorem split_at_minimum (hf : ConvexOn ℝ (Ioo a b) f)
    {c : ℝ} (hc : c ∈ Ioo a b) (hm : IsMinOn f (Ioo a b) c) :
    AntitoneOn f (Ioc a c) ∧ MonotoneOn f (Ico c b) := by
  constructor
  · apply antitoneOn_iff_forall_lt.mpr
    intro x hx y hy hxy
    have hxI : x ∈ Ioo a b := ⟨hx.1, hx.2.trans_lt hc.2⟩
    have hyI : y ∈ Ioo a b := ⟨hy.1, hy.2.trans_lt hc.2⟩
    rcases hy.2.eq_or_lt with rfl | hyc
    · exact hm hxI
    refine hf.le_left_of_right_le hxI hc ?_ (hm hyI)
    rw [openSegment_eq_Ioo (hxy.trans hyc)]
    exact ⟨hxy, hyc⟩
  · apply monotoneOn_iff_forall_lt.mpr
    intro x hx y hy hxy
    have hxI : x ∈ Ioo a b := ⟨hc.1.trans_le hx.1, hx.2⟩
    have hyI : y ∈ Ioo a b := ⟨hc.1.trans_le hy.1, hy.2⟩
    rcases hx.1.eq_or_lt with rfl | hcx
    · exact hm hyI
    refine hf.le_right_of_left_le hc hyI ?_ (hm hxI)
    rw [openSegment_eq_Ioo (hcx.trans hxy)]
    exact ⟨hcx, hxy⟩

theorem exercise_7_10_4 (hf : ConvexOn ℝ (Ioo a b) f) :
    (AntitoneOn f (Ioo a b) ∨ MonotoneOn f (Ioo a b)) ∨
      ∃ c ∈ Ioo a b, AntitoneOn f (Ioc a c) ∧ MonotoneOn f (Ico c b) := by
  by_cases ha : AntitoneOn f (Ioo a b)
  · exact .inl (.inl ha)
  by_cases hm : MonotoneOn f (Ioo a b)
  · exact .inl (.inr hm)
  obtain ⟨u, hu, v, hv, w, hw, huv, hvw, ht⟩ :=
    Set.not_monotoneOn_not_antitoneOn_iff_exists_lt_lt.mp ⟨hm, ha⟩
  rcases ht with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · have hseg : v ∈ openSegment ℝ u w := by
      rw [openSegment_eq_Ioo (huv.trans hvw)]
      exact ⟨huv, hvw⟩
    exact False.elim (hr.not_ge (hf.le_right_of_left_le hu hw hseg hl.le))
  have hs : Icc u w ⊆ Ioo a b := hf.1.ordConnected.out hu hw
  have huw := (huv.trans hvw).le
  obtain ⟨c, hc, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huw)
    ((theorem_7_34_ii isOpen_Ioo hf).mono hs)
  refine .inr ⟨c, hs hc, split_at_minimum hf (hs hc) ?_⟩
  intro t ht
  rcases lt_or_ge t u with htu | hut
  · exact (hmin (left_mem_Icc.mpr huw)).trans
      ((hf.strictAntiOn hv huv hl) ⟨ht, htu.le⟩ ⟨hu, mem_Iic.mpr le_rfl⟩ htu).le
  rcases lt_or_ge w t with hwt | htw
  · exact (hmin (right_mem_Icc.mpr huw)).trans
      ((hf.strictMonoOn hv hvw hr) ⟨hw, mem_Ici.mpr le_rfl⟩ ⟨ht, hwt.le⟩ hwt).le
  exact hmin ⟨hut, htw⟩

abbrev MonotoneOrNonincreasingThenNondecreasing := @exercise_7_10_4

theorem note_208 (ho : IsOpen I) (hf : ConvexOn ℝ I f) (hx : x ∈ I)
    (hc : ContinuousWithinAt (fun t => derivWithin f (Ioi t) t) I x) :
    HasDerivAt f (derivWithin f (Ioi x) x) x := by
  have hi : x ∈ interior I := mem_interior_iff_mem_nhds.mpr (ho.mem_nhds hx)
  have hle : derivWithin f (Ioi x) x ≤ derivWithin f (Iio x) x := by
    have ht := (hc.continuousAt (ho.mem_nhds hx)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio x))
    apply le_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hx)] with t htx htI
    have hti : t ∈ interior I := mem_interior_iff_mem_nhds.mpr (ho.mem_nhds htI)
    exact (hf.rightDeriv_le_slope_of_mem_interior hti hx htx).trans
      (hf.slope_le_leftDeriv_of_mem_interior htI hi htx)
  have hl := (p472_l34 ho hf hx).2
  rw [le_antisymm (equation_7_15 ho hf hx) hle] at hl
  exact hasDerivAt_iff_tendsto_slope_left_right.mpr
    ⟨(hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp hl,
      (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp (p472_l32 ho hf hx).2⟩

abbrev ContinuityOfRightDerivativeClosesTheSlopeGap := @note_208

theorem note_208_countable (ho : IsOpen I) (hf : ConvexOn ℝ I f) :
    {x ∈ I | ¬ ContinuousWithinAt (fun t => derivWithin f (Ioi t) t) I x}.Countable :=
  (p473_l04 ho hf).1.countable_not_continuousWithinAt

abbrev CountablyManyDiscontinuitiesOfTheRightDerivative := @note_208_countable

theorem exercise_7_10_5 (ho : IsOpen I) (hf : ConvexOn ℝ I f) :
    {x ∈ I | ¬ DifferentiableAt ℝ f x}.Countable := by
  apply (note_208_countable ho hf).mono
  intro x hx
  exact ⟨hx.1, fun hc => hx.2 (note_208 ho hf hx.1 hc).differentiableAt⟩

abbrev ConvexNondifferentiabilitySetIsCountable := @exercise_7_10_5

theorem exercise_7_10_6 (ho : IsOpen I) (hf : ConvexOn ℝ I f)
    (hd : DifferentiableOn ℝ f I) : ContinuousOn (deriv f) I :=
  Chapter05.exercise_5_8_1 hf.1.ordConnected ((corollary_7_35_i hf.1.ordConnected ho hd).mp hf)
    (Chapter05.p328_l11 (F := f) (D := deriv f) hf.1.ordConnected fun _ hx =>
      (hd.differentiableAt (ho.mem_nhds hx)).hasDerivAt.hasDerivWithinAt)

abbrev DifferentiableConvexFunctionsHaveContinuousDerivative := @exercise_7_10_6

end Bruckner.ElementaryRealAnalysis.Chapter07
