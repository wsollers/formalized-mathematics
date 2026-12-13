import Bruckner.ElementaryRealAnalysis.Chapter04.LocalBounds
import Bruckner.ElementaryRealAnalysis.Chapter05.ContinuityRelative
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! §5.4.4. A preimage under `A.restrict f` is a set in the subspace `A`.
In particular, its openness does not require that `A` itself be open. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

theorem p338_l12 (x : ℝ) :
    Tendsto (fun y : ℝ => y ^ 2) (𝓝[≠] x) (𝓝 (x ^ 2)) := by
  exact (continuousAt_iff_punctured_nhds.mp
    (show ContinuousAt (fun y : ℝ => y ^ 2) x from (continuousAt_id.pow 2)))

abbrev SquareLimitAtEveryRealPoint := p338_l12

abbrev definition_5_36 (f : ℝ → ℝ) (A : Set ℝ) := ContinuousOn f A

abbrev ContinuityOnASet := definition_5_36

theorem theorem_5_37 (f : ℝ → ℝ) (A : Set ℝ) :
    ContinuousOn f A ↔ ∀ V : Set ℝ, IsOpen V → IsOpen (A.restrict f ⁻¹' V) := by
  constructor
  · intro hf V hV
    apply Metric.isOpen_iff.mpr
    intro x hx
    change f x.val ∈ V at hx
    obtain ⟨α, β, h, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
    obtain ⟨δ, hδ, hd⟩ := (definition_5_32 x.property f).mp (hf x.val x.property)
      (min (β - f x.val) (f x.val - α))
      (lt_min (sub_pos.mpr h.2) (sub_pos.mpr h.1))
    refine ⟨δ, hδ, ?_⟩
    intro y hy
    change dist y.val x.val < δ at hy
    rw [Real.dist_eq] at hy
    obtain ⟨hu, hl⟩ := lt_min_iff.mp (hd y.val y.property hy)
    exact hsub (show f y.val ∈ Ioo α β from
      ⟨by linarith only [(abs_lt.mp hl).1], by linarith only [(abs_lt.mp hu).2]⟩)
  · intro h x hx
    apply (definition_5_32 hx f).mpr
    intro ε hε
    have ho := h (Ioo (f x - ε) (f x + ε)) isOpen_Ioo
    rw [isOpen_induced_iff] at ho
    obtain ⟨U, hU, he⟩ := ho
    have hu : x ∈ U := by
      change (⟨x, hx⟩ : A) ∈ (Subtype.val : A → ℝ) ⁻¹' U
      rw [he]
      exact ⟨sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hU.mem_nhds hu)
    refine ⟨min (x - a) (b - x), lt_min (sub_pos.mpr hab.1) (sub_pos.mpr hab.2), ?_⟩
    intro y hy hd
    obtain ⟨hl, hr⟩ := lt_min_iff.mp hd
    have hyU : (⟨y, hy⟩ : A) ∈ (Subtype.val : A → ℝ) ⁻¹' U :=
      hsub (show y ∈ Ioo a b from
        ⟨by linarith only [(abs_lt.mp hl).1], by linarith only [(abs_lt.mp hr).2]⟩)
    rw [he] at hyU
    change f y ∈ Ioo (f x - ε) (f x + ε) at hyU
    exact abs_lt.mpr ⟨by linarith only [hyU.1], by linarith only [hyU.2]⟩

abbrev ContinuityByRelativelyOpenPreimages := theorem_5_37

theorem corollary_5_38 (f : ℝ → ℝ) (A : Set ℝ) :
    ContinuousOn f A ↔ ∀ α β : ℝ, α < β → IsOpen (A.restrict f ⁻¹' Ioo α β) := by
  rw [theorem_5_37]
  refine ⟨fun h α β _ => h _ isOpen_Ioo, ?_⟩
  intro h V hV
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  change A.restrict f x ∈ V at hx
  obtain ⟨α, β, hmem, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hV.mem_nhds hx)
  exact ⟨A.restrict f ⁻¹' Ioo α β, preimage_mono hsub, h α β (hmem.1.trans hmem.2), hmem⟩

abbrev ContinuityByRelativelyOpenIntervalPreimages := corollary_5_38

/-- The displayed formula in Example 5.39 cannot cover an interval straddling zero. -/
theorem example_5_39_obstruction :
    Ioi (0 : ℝ) ∩ (fun x : ℝ => 1 / x) ⁻¹' Ioo (-1) 1 ≠ Ioo (1 / 1) (1 / (-1)) := by
  intro he
  have ht : (2 : ℝ) ∈ Ioi (0 : ℝ) ∩ (fun x : ℝ => 1 / x) ⁻¹' Ioo (-1) 1 := by
    norm_num [mem_inter_iff, mem_preimage, mem_Ioi, mem_Ioo]
  rw [he] at ht
  norm_num [mem_Ioo] at ht

abbrev ReciprocalPreimageAcrossZeroObstruction := example_5_39_obstruction

theorem example_5_39_corrected (α β : ℝ) :
    Ioi (0 : ℝ) ∩ (fun x : ℝ => 1 / x) ⁻¹' Ioo α β =
      if 0 < β then (if 0 < α then Ioo (1 / β) (1 / α) else Ioi (1 / β)) else ∅ := by
  ext x
  change (0 < x ∧ α < 1 / x ∧ 1 / x < β) ↔ _
  by_cases hβ : 0 < β
  · rw [if_pos hβ]
    have hp := one_div_pos.mpr hβ
    by_cases hα : 0 < α
    · rw [if_pos hα]
      constructor
      · rintro ⟨hx, hl, hu⟩
        exact ⟨(one_div_lt hx hβ).mp hu, (lt_one_div hα hx).mp hl⟩
      · intro h
        have hx := hp.trans h.1
        exact ⟨hx, (lt_one_div hα hx).mpr h.2, (one_div_lt hx hβ).mpr h.1⟩
    · rw [if_neg hα]
      constructor
      · rintro ⟨hx, _, hu⟩
        exact (one_div_lt hx hβ).mp hu
      · intro h
        have hx : 0 < x := hp.trans h
        exact ⟨hx, (le_of_not_gt hα).trans_lt (one_div_pos.mpr hx), (one_div_lt hx hβ).mpr h⟩
  · rw [if_neg hβ]
    exact ⟨fun h => (hβ ((one_div_pos.mpr h.1).trans h.2.2)).elim, fun h => False.elim h⟩

abbrev AllPositiveDomainReciprocalIntervalPreimages := example_5_39_corrected

theorem example_5_39_continuity :
    ContinuousOn (fun x : ℝ => 1 / x) (Ioi 0) := by
  apply (corollary_5_38 _ _).mpr
  intro α β _
  have ho : IsOpen (Ioi (0 : ℝ) ∩ (fun x : ℝ => 1 / x) ⁻¹' Ioo α β) := by
    rw [example_5_39_corrected]
    split
    · split
      · exact isOpen_Ioo
      · exact isOpen_Ioi
    · exact isOpen_empty
  have hr := ho.preimage
    (show Continuous (Subtype.val : Ioi (0 : ℝ) → ℝ) from continuous_subtype_val)
  rw [Subtype.preimage_coe_self_inter] at hr
  exact hr

abbrev PositiveReciprocalContinuousByIntervalPreimages := example_5_39_continuity

theorem exercise_5_4_21 :
    ContinuousOn (fun x : ℝ => x ^ 2) (Set.univ : Set ℝ) := by
  apply (theorem_5_37 _ _).mpr
  intro V hV
  have ho : IsOpen ((fun y : ℝ => y ^ 2) ⁻¹' V) := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV (x ^ 2) hx
    let M := 1 + (|x| + |x|)
    have hM : 0 < M := by unfold M; positivity
    refine ⟨min 1 (ε / M), lt_min one_pos (div_pos hε hM), ?_⟩
    intro y hy
    rw [Metric.mem_ball, Real.dist_eq, lt_min_iff] at hy
    have hs : |y + x| < M := by
      calc
        |y + x| = |(y - x) + (x + x)| := by rw [show y - x + (x + x) = y + x by ring]
        _ ≤ |y - x| + |x + x| := abs_add_le _ _
        _ < M := add_lt_add_of_lt_of_le hy.1 (abs_add_le _ _)
    change y ^ 2 ∈ V
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq, sq_sub_sq, abs_mul]
    exact (mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)).trans_lt ((lt_div_iff₀' hM).mp hy.2)
  exact ho.preimage (continuous_subtype_val (p := (· ∈ (Set.univ : Set ℝ))))

abbrev SquareContinuousByOpenPreimages := exercise_5_4_21

theorem exercise_5_4_22 :
    ContinuousOn (fun x : ℝ => |x|) (Set.univ : Set ℝ) := by
  apply (theorem_5_37 _ _).mpr
  intro V hV
  have ho : IsOpen ((fun y : ℝ => |y|) ⁻¹' V) := by
    apply Metric.isOpen_iff.mpr
    intro x hx
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp hV |x| hx
    refine ⟨ε, hε, ?_⟩
    intro y hy
    change |y| ∈ V
    apply hsub
    rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
    exact (abs_abs_sub_abs_le_abs_sub y x).trans_lt hy
  exact ho.preimage (continuous_subtype_val (p := (· ∈ (Set.univ : Set ℝ))))

abbrev AbsoluteValueContinuousByOpenPreimages := exercise_5_4_22

theorem exercise_5_4_23 (f : ℝ → ℝ) (A : Set ℝ) :
    ContinuousOn f A ↔ ∀ V : Set ℝ, IsOpen V → IsOpen (A.restrict f ⁻¹' V) := by
  constructor
  · intro hf V hV
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    change f x.val ∈ V at hx
    exact (preimage_coe_mem_nhds_subtype (a := x) (t := f ⁻¹' V)).mpr
      ((hf x.val x.property).preimage_mem_nhdsWithin (hV.mem_nhds hx))
  · intro h x hx
    apply (definition_5_34 hx f).mpr
    intro V hV hv
    have hm : f ⁻¹' V ∈ 𝓝[A] x :=
      (preimage_coe_mem_nhds_subtype (a := (⟨x, hx⟩ : A)) (t := f ⁻¹' V)).mp
        ((h V hV).mem_nhds (show (⟨x, hx⟩ : A) ∈ A.restrict f ⁻¹' V from hv))
    obtain ⟨U, hU, hu, hsub⟩ := mem_nhdsWithin.mp hm
    exact ⟨U, hU, hu, image_subset_iff.mpr hsub⟩

abbrev OpenPreimageCriterionByNeighborhoods := exercise_5_4_23

theorem exercise_5_4_24 {f : ℝ → ℝ} {x β : ℝ} {U : Set ℝ}
    (hU : U ∈ 𝓝 x) (hf : ContinuousOn f U) (h : ∀ y ∈ U \ {x}, f y < β) :
    f x ≤ β := by
  have ht := continuousAt_iff_punctured_nhds.mp ((hf x (mem_of_mem_nhds hU)).continuousAt hU)
  apply le_of_tendsto ht
  have hu : ∀ᶠ y in 𝓝[≠] x, y ∈ U := nhdsWithin_le_nhds hU
  exact (hu.and eventually_mem_nhdsWithin).mono fun y hy => (h y ⟨hy.1, hy.2⟩).le

abbrev StrictPuncturedUpperBoundExtendsWeakly := @exercise_5_4_24

theorem exercise_5_4_24_counterexample (x β : ℝ) :
    ∃ (f : ℝ → ℝ) (U : Set ℝ), U ∈ 𝓝 x ∧ ContinuousOn f U ∧
      (∀ y ∈ U \ {x}, f y < β) ∧ ¬ f x < β := by
  refine ⟨fun y => β - |y - x|, (Set.univ : Set ℝ), univ_mem,
    (continuous_const.sub (continuous_id.sub continuous_const).abs).continuousOn, ?_, ?_⟩
  · intro y hy
    exact sub_lt_self _ (abs_pos.mpr (sub_ne_zero.mpr (show y ≠ x from hy.2)))
  · simp

abbrev StrictPuncturedUpperBoundCanBeAttained := exercise_5_4_24_counterexample

theorem exercise_5_4_25 {f g : ℝ → ℝ} (h₀ : f 0 = 0) (hf : ContinuousAt f 0)
    (hg : ∃ U ∈ 𝓝 (0 : ℝ), Chapter04.GloballyBoundedOn g U) :
    ContinuousAt (fun y => f y * g y) 0 := by
  obtain ⟨U, hU, M, hM⟩ := hg
  have ht : Tendsto f (𝓝 0) (𝓝 0) := by simpa only [h₀] using hf.tendsto
  have hb : IsBoundedUnder (· ≤ ·) (𝓝 (0 : ℝ)) (norm ∘ g) := by
    apply isBoundedUnder_of_eventually_le (a := M)
    filter_upwards [hU] with y hy
    simpa only [Function.comp_apply, Real.norm_eq_abs] using hM y hy
  change Tendsto (fun y => f y * g y) (𝓝 0) (𝓝 (f 0 * g 0))
  rw [h₀, zero_mul]
  exact ht.zero_mul_isBoundedUnder_le hb

abbrev VanishingFactorTimesLocallyBoundedFactor := @exercise_5_4_25

theorem exercise_5_4_25_application :
    (fun x : ℝ => x * Real.sin (1 / x)) 0 = 0 ∧
      ContinuousAt (fun x : ℝ => x * Real.sin (1 / x)) 0 := by
  refine ⟨zero_mul _, exercise_5_4_25 (f := id) (g := fun x => Real.sin (1 / x))
    rfl continuousAt_id ?_⟩
  exact ⟨(Set.univ : Set ℝ), univ_mem, 1, fun _ _ => Real.abs_sin_le_one _⟩

abbrev SineReciprocalProductContinuousAtZero := exercise_5_4_25_application

end Bruckner.ElementaryRealAnalysis.Chapter05
