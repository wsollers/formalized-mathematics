import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesUniform
import Mathlib.Topology.Algebra.Order.Floor

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

theorem exercise_4_14 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hm : MapsTo f (Icc 0 1) (Icc 0 1)) : ∃ x ∈ Icc 0 1, f x = x :=
  exists_mem_Icc_isFixedPt_of_mapsTo hf zero_le_one hm
abbrev IntervalFixedPoint := @exercise_4_14

theorem exercise_4_15_open (f : X → Y) :
    IsOpenMap f ↔ ∀ s, IsOpen s → IsOpen (f '' s) := Iff.rfl
abbrev OpenMappingCriterion := @exercise_4_15_open

theorem helper_open_peak {f : ℝ → ℝ} (hf : Continuous f) (ho : IsOpenMap f)
    {a b : ℝ} (hab : a < b) (he : f a = f b) :
    ∀ x ∈ Ioo a b, f x < f a := by
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le) hf.continuousOn
  have h : ∀ z ∈ Ioo a b, f z < f m := by
    intro z hz
    have hu := (ho _ isOpen_Ioo).mem_nhds (mem_image_of_mem f hz)
    obtain ⟨y, hy, hy'⟩ := ((eventually_mem_nhdsWithin (s := Ioi (f z)) (a := f z)).and
      (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hu))).exists
    obtain ⟨w,hw,rfl⟩ := hy'
    exact lt_of_lt_of_le hy (hmax (Ioo_subset_Icc_self hw))
  rcases hm.1.eq_or_lt with rfl | h₁
  · exact h
  rcases hm.2.eq_or_lt with rfl | h₂
  · rwa [he]
  exact (lt_irrefl _ (h m ⟨h₁,h₂⟩)).elim
abbrev EqualEndpointOpenMapForcesStrictInteriorBound := @helper_open_peak

theorem exercise_4_15 {f : ℝ → ℝ} (hf : Continuous f) (ho : IsOpenMap f) :
    StrictMono f ∨ StrictAnti f := by
  have h : ∀ a b, a < b → f a ≠ f b := by
    intro a b hab he
    obtain ⟨x,hx⟩ := nonempty_Ioo.mpr hab
    have h₁ := helper_open_peak hf ho hab he x hx
    have h₂ := helper_open_peak hf.neg (Homeomorph.neg ℝ |>.isOpenMap.comp ho) hab
      (congrArg Neg.neg he) x hx
    exact h₁.not_ge (neg_lt_neg_iff.mp h₂).le
  apply hf.strictMono_of_inj
  intro a b he
  exact le_antisymm (not_lt.mp fun k => h _ _ k he.symm) (not_lt.mp fun k => h _ _ k he)
abbrev OpenRealMapsStrictlyMonotone := @exercise_4_15

theorem exercise_4_16 (x : ℝ) :
    x - 1 < ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ x ∧ Int.fract x = x - ⌊x⌋ :=
  ⟨by linarith [Int.lt_floor_add_one x], Int.floor_le x, rfl⟩
abbrev FloorAndFractionalPart := @exercise_4_16

theorem exercise_4_16_away {x : ℝ} (h : x ≠ ⌊x⌋) :
    ContinuousAt (fun t : ℝ => (⌊t⌋ : ℝ)) x ∧ ContinuousAt Int.fract x := by
  have hc := continuousAt_fract h
  have he : (fun t : ℝ => (⌊t⌋ : ℝ)) = id - Int.fract := by
    funext t
    change (⌊t⌋ : ℝ) = t - (t - (⌊t⌋ : ℝ))
    ring
  rw [he]
  exact ⟨continuousAt_id.sub hc, hc⟩
abbrev FloorAndFractionalPartContinuousOffIntegers := @exercise_4_16_away

theorem helper_distinct_sides {f : ℝ → ℝ} {x a b : ℝ}
    (hl : Tendsto f (𝓝[<] x) (𝓝 a)) (hr : Tendsto f (𝓝[>] x) (𝓝 b)) (hn : a ≠ b) :
    definition_4_26 f x :=
  ⟨fun h => hn ((tendsto_nhds_unique hl (h.tendsto.mono_left nhdsWithin_le_nhds)).trans
    (tendsto_nhds_unique (h.tendsto.mono_left nhdsWithin_le_nhds) hr)), ⟨_, hl⟩, ⟨_, hr⟩⟩
abbrev DistinctSideLimitsGiveJump := @helper_distinct_sides

theorem exercise_4_16_jumps (n : ℤ) :
    definition_4_26 (fun t : ℝ => (⌊t⌋ : ℝ)) n ∧ definition_4_26 Int.fract n ∧
    Tendsto (fun t : ℝ => (⌊t⌋ : ℝ)) (𝓝[<] (n : ℝ)) (𝓝 (n - 1 : ℝ)) ∧
    Tendsto (fun t : ℝ => (⌊t⌋ : ℝ)) (𝓝[>] (n : ℝ)) (𝓝 (n : ℝ)) ∧
    Tendsto Int.fract (𝓝[<] (n : ℝ)) (𝓝 1) ∧ Tendsto Int.fract (𝓝[>] (n : ℝ)) (𝓝 0) := by
  have l := tendsto_floor_left' (α := ℝ) n
  have r := (tendsto_floor_right' (α := ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have u := tendsto_fract_left' (α := ℝ) n
  have v := (tendsto_fract_right' (α := ℝ) n).mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  exact ⟨helper_distinct_sides l r (by linarith), helper_distinct_sides u v one_ne_zero, l,r,u,v⟩
abbrev OppositeUnitJumpsAtEveryInteger := @exercise_4_16_jumps

theorem helper_one_sided_exception (f : ℝ → ℝ) :
    {x | ∃ l < f x, Tendsto f (𝓝[<] x) (𝓝 l) ∨ Tendsto f (𝓝[>] x) (𝓝 l)}.Countable := by
  let s := fun q : ℚ => {x | (q : ℝ) < f x}
  apply (Set.countable_iUnion (fun q : ℚ =>
    (countable_setOf_isolated_left_within (s := s q)).union
      (countable_setOf_isolated_right_within (s := s q)))).mono
  rintro x ⟨l, hl, h⟩
  obtain ⟨q,hq,hx⟩ := exists_rat_btwn hl
  have H (t : Set ℝ) (ht : Tendsto f (𝓝[t] x) (𝓝 l)) : 𝓝[s q ∩ t] x = ⊥ := by
    apply empty_mem_iff_bot.mp
    have he := (ht.mono_left (nhdsWithin_mono x (show s q ∩ t ⊆ t from inter_subset_right))).eventually
      (gt_mem_nhds hq)
    filter_upwards [he, self_mem_nhdsWithin] with y hy hy'
    exact (lt_asymm hy hy'.1).elim
  apply mem_iUnion.mpr
  exact ⟨q, h.imp (fun k => ⟨hx, H _ k⟩) (fun k => ⟨hx, H _ k⟩)⟩
abbrev RationalLevelsSeparateOneSidedExceptionalValues := @helper_one_sided_exception

theorem exercise_4_17 (f : ℝ → ℝ) : {x | definition_4_26 f x}.Countable := by
  apply ((helper_one_sided_exception f).union (helper_one_sided_exception (-f))).mono
  rintro x ⟨h, ⟨l,hl⟩, ⟨r,hr⟩⟩
  rcases lt_trichotomy l (f x) with h₁ | h₁ | h₁
  · exact Or.inl ⟨l, h₁, Or.inl hl⟩
  · rcases lt_trichotomy r (f x) with h₂ | h₂ | h₂
    · exact Or.inl ⟨r, h₂, Or.inr hr⟩
    · rw [h₁] at hl
      rw [h₂] at hr
      exact (h (continuousAt_iff_continuous_left'_right'.mpr ⟨hl,hr⟩)).elim
    exact Or.inr ⟨-r, neg_lt_neg h₂, Or.inr hr.neg⟩
  exact Or.inr ⟨-l, neg_lt_neg h₁, Or.inl hl.neg⟩
abbrev CountablyManySimpleDiscontinuities := @exercise_4_17

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
