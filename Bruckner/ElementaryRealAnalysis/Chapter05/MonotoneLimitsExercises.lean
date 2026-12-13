import Bruckner.ElementaryRealAnalysis.Chapter05.MonotoneLimits
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.Rolle

/-! Exercises 5.9.10–12 and 5.9.15–19, including Notes 140–141. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology

variable {f : ℝ → ℝ} {a b : ℝ}

theorem exercise_5_9_10 :
    ∃ g : ℝ → ℝ, HasSignedJump (Set.univ : Set ℝ) g 1 (-5) ∧
      ∀ x ≠ 1, ContinuousAt g x := by
  let g : ℝ → ℝ := fun x => if 1 < x then -5 else 0
  refine ⟨g, ?_, ?_⟩
  · unfold HasSignedJump exercise_5_1_27_jump
    rw [univ_inter, univ_inter]
    refine ⟨inferInstance, inferInstance, -5, 0, ?_, ?_, by norm_num, by norm_num⟩
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy =>
        (if_pos (mem_Ioi.mp hy)).symm)
    · exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy =>
        (if_neg (mem_Iio.mp hy).not_gt).symm)
  · intro x hx
    unfold ContinuousAt
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hx with h | h
    · filter_upwards [gt_mem_nhds h] with y hy
      simp only [g, if_neg h.not_gt, if_neg (mem_Iio.mp hy).not_gt]
    · filter_upwards [lt_mem_nhds h] with y hy
      simp only [g, if_pos h, if_pos (mem_Ioi.mp hy)]

abbrev SingleDownwardJumpOfFive := exercise_5_9_10

theorem exercise_5_9_11 :
    ∃ g : ℝ → ℝ, MonotoneOn g (Icc 0 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, ¬ ContinuousWithinAt g (Icc 0 1) x ↔
        x = 1 / 3 ∨ x = 2 / 3 ∨ x = 3 / 4 := by
  classical
  let P : Finset ℝ := {1 / 3, 2 / 3, 3 / 4}
  obtain ⟨hm, hj, hc⟩ := p320_l27 P
  refine ⟨FiniteStaircase P, hm.monotoneOn _, ?_⟩
  intro x _
  have hP : x ∈ P ↔ x = 1 / 3 ∨ x = 2 / 3 ∨ x = 3 / 4 := by simp [P]
  rw [← hP]
  constructor
  · intro hd
    by_contra h
    exact hd (hc x h).continuousWithinAt
  · intro h hcont
    have hx : x ∈ Ioo (0 : ℝ) 1 := by
      rcases hP.mp h with rfl | rfl | rfl <;> norm_num
    have ha := hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact p353_l28 ⟨mem_univ x, 1, hj x h⟩ ⟨_, ha.tendsto.mono_left nhdsWithin_le_nhds⟩

abbrev StaircaseWithThreeSpecifiedDiscontinuities := exercise_5_9_11

theorem exercise_5_9_12 {I : Set ℝ} {x : ℝ} (hf : StrictMonoOn f I)
    (hx : x ∈ interior I) :
    ∃ L R, Tendsto f (𝓝[<] x) (𝓝 L) ∧ Tendsto f (𝓝[>] x) (𝓝 R) ∧
      L ≤ f x ∧ f x ≤ R := by
  obtain ⟨L, R, hL, hR, hl, hr, _⟩ := p357_l13 hf.monotoneOn hx
  exact ⟨L, R, hL, hR, hl, hr⟩

abbrev IncreasingValueBetweenItsOneSidedLimits := @exercise_5_9_12

theorem note_140 (hf : MonotonicOn f (Icc 0 1)) :
    {x ∈ Icc (0 : ℝ) 1 | ¬ ContinuousWithinAt f (Icc 0 1) x}.Countable ∧
      ∃ x ∈ Ioo (0 : ℝ) 1, Irrational x ∧ ContinuousWithinAt f (Icc 0 1) x := by
  have hc := (theorem_5_61 hf).1
  have hd := (hc.union (countable_range ((↑) : ℚ → ℝ))).dense_compl ℝ
  obtain ⟨x, hx, hn⟩ := hd.inter_open_nonempty (Ioo (0 : ℝ) 1) isOpen_Ioo
    (nonempty_Ioo.mpr zero_lt_one)
  exact ⟨hc, x, hx, fun hq => hn (Or.inr hq),
    not_not.mp fun h => hn (Or.inl ⟨Ioo_subset_Icc_self hx, h⟩)⟩

abbrev CountablyManyDiscontinuitiesLeaveAnIrrationalContinuityPoint := @note_140

theorem exercise_5_9_15 :
    ¬ ∃ g : ℝ → ℝ, MonotonicOn g (Icc 0 1) ∧
      ∀ x ∈ Ioo (0 : ℝ) 1, ¬ ContinuousWithinAt g (Icc 0 1) x ↔ Irrational x := by
  rintro ⟨g, hg, hd⟩
  obtain ⟨x, hx, hi, hc⟩ := (note_140 hg).2
  exact (hd x hx).mpr hi hc

abbrev IrrationalsCannotBeMonotonicDiscontinuitySet := exercise_5_9_15

theorem note_141 (hab : a ≤ b) (hc : ContinuousOn f (Icc a b)) (hf : StrictMonoOn f (Icc a b)) :
    BijOn f (Icc a b) (Icc (f a) (f b)) ∧
    ∃ g : ℝ → ℝ, InvOn g f (Icc a b) (Icc (f a) (f b)) ∧
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧ StrictMonoOn g (Icc (f a) (f b)) := by
  have hb : BijOn f (Icc a b) (Icc (f a) (f b)) :=
    ⟨hf.monotoneOn.mapsTo_Icc, hf.injOn, intermediate_value_Icc hab hc⟩
  let g := Function.invFunOn f (Icc a b)
  have hm : MapsTo g (Icc (f a) (f b)) (Icc a b) := hb.surjOn.mapsTo_invFunOn
  have hi : InvOn g f (Icc a b) (Icc (f a) (f b)) := hb.invOn_invFunOn
  refine ⟨hb, g, hi, hm, ?_⟩
  intro y hy z hz hyz
  apply (hf.lt_iff_lt (hm hy) (hm hz)).mp
  rw [hi.2 hy, hi.2 hz]
  exact hyz

abbrev IncreasingInverseOnTheEndpointImageInterval := @note_141

theorem exercise_5_9_16 (hab : a ≤ b) (hc : ContinuousOn f (Icc a b))
    (hf : StrictMonoOn f (Icc a b)) :
    BijOn f (Icc a b) (Icc (f a) (f b)) ∧
    ∃ g : ℝ → ℝ, InvOn g f (Icc a b) (Icc (f a) (f b)) ∧
      MapsTo g (Icc (f a) (f b)) (Icc a b) ∧ StrictMonoOn g (Icc (f a) (f b)) ∧
      ContinuousOn g (Icc (f a) (f b)) := by
  obtain ⟨hb, g, hi, hm, hg⟩ := note_141 hab hc hf
  refine ⟨hb, g, hi, hm, hg, continuousOn_iff_continuous_restrict.mpr ?_⟩
  let G : Icc (f a) (f b) → Icc a b := fun y => ⟨g y, hm y.property⟩
  have hG : Monotone G := fun y z hyz => hg.monotoneOn y.property z.property hyz
  have hs : Function.Surjective G := by
    intro x
    exact ⟨⟨f x, hb.mapsTo x.property⟩, Subtype.ext (hi.1 x.property)⟩
  exact continuous_subtype_val.comp (hG.continuous_of_surjective hs)

abbrev ContinuousIncreasingInverseOnClosedInterval := @exercise_5_9_16

theorem exercise_5_9_17 (hab : a < b) (hc : ContinuousOn f (Ioo a b))
    (hn : ∀ x ∈ Ioo a b, ¬ IsLocalExtr f x) : MonotonicOn f (Ioo a b) := by
  have hne (x y : ℝ) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (hxy : x < y) :
      f x ≠ f y := by
    intro he
    have hs := Icc_subset_Ioo hx.1 hy.2
    obtain ⟨c, hmem, hext⟩ := exists_isLocalExtr_Ioo hxy (hc.mono hs) he
    exact hn c (hs (Ioo_subset_Icc_self hmem)) hext
  have hi : InjOn f (Ioo a b) := by
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact False.elim (hne x y hx hy h he)
    · exact h
    · exact False.elim (hne y x hy hx h he.symm)
  exact (hc.strictMonoOn_of_injOn_Ioo hab hi).imp
    (fun h => h.monotoneOn) (fun h => h.antitoneOn)

abbrev NoInteriorExtremaForcesMonotonicity := @exercise_5_9_17

theorem exercise_5_9_18
    (hf : ∀ α : ℝ, MonotonicOn (fun x => f x + α * x) (Set.univ : Set ℝ)) :
    ∃ a b : ℝ, ∀ x, f x = a * x + b := by
  refine ⟨f 1 - f 0, f 0, ?_⟩
  intro x
  let l := min x 0
  let r := max x 1
  have hl : l ≤ 0 := min_le_right _ _
  have hr : 1 ≤ r := le_max_right _ _
  have hlr : l < r := hl.trans_lt (zero_lt_one.trans_le hr)
  let α := (f l - f r) / (r - l)
  have he : f l + α * l = f r + α * r := by
    have h : α * (r - l) = f l - f r := div_mul_cancel₀ _ (sub_ne_zero.mpr hlr.ne')
    rw [mul_sub] at h
    linarith only [h]
  have hflat (y : ℝ) (hy : l ≤ y) (hy' : y ≤ r) : f y + α * y = f l + α * l := by
    rcases hf α with h | h
    · exact (monotoneOn_univ.mp h).eq_of_ge_of_le he hy hy'
    · exact (antitoneOn_univ.mp h).eq_of_ge_of_le he hy hy'
  have h₀ := hflat 0 hl (zero_le_one.trans hr)
  have h₁ := hflat 1 (hl.trans zero_le_one) hr
  rw [mul_zero, add_zero] at h₀
  rw [mul_one] at h₁
  rw [show f 1 - f 0 = -α by linarith only [h₀, h₁], neg_mul]
  linarith only [h₀, hflat x (min_le_left _ _) (le_max_left _ _)]

abbrev EveryLinearTiltMonotonicForcesAffine := @exercise_5_9_18

theorem exercise_5_9_19_a {F : ℕ → ℝ → ℝ}
    (hm : ∀ n, MonotonicOn (F n) (Icc 0 1))
    (ht : ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    MonotonicOn f (Icc 0 1) := by
  have h : ∀ᶠ n in atTop, MonotoneOn (F n) (Icc 0 1) ∨ AntitoneOn (F n) (Icc 0 1) :=
    Eventually.of_forall hm
  rcases frequently_or_distrib.mp h.frequently with h' | h'
  · exact Or.inl (monotoneOn_of_frequently_monotoneOn_of_tendsto h' ht)
  · exact Or.inr (antitoneOn_of_frequently_antitoneOn_of_tendsto h' ht)

abbrev MonotonicPointwiseLimitEvenWithChangingDirections := @exercise_5_9_19_a

/-- Term `n` represents the book's term `n + 1`. -/
theorem exercise_5_9_19_b :
    ∃ (F : ℕ → ℝ → ℝ) (g : ℝ → ℝ), (∀ n, ContinuousOn (F n) (Icc 0 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun n => F n x) atTop (𝓝 (g x))) ∧
      ¬ ContinuousOn g (Icc 0 1) := by
  let g : ℝ → ℝ := fun x => if x = 1 then 1 else 0
  refine ⟨fun n x => x ^ (n + 1), g, fun n => continuousOn_pow (n + 1), ?_, ?_⟩
  · intro x hx
    rcases hx.2.eq_or_lt with h | h
    · subst x
      simpa [g] using (tendsto_const_nhds :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
    · rw [show g x = 0 from if_neg h.ne]
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one hx.1 h).comp (tendsto_add_atTop_nat 1)
  · intro hc
    haveI : (𝓝[Ico (0 : ℝ) 1] 1).NeBot := right_nhdsWithin_Ico_neBot zero_lt_one
    have ht : Tendsto g (𝓝[Ico 0 1] 1) (𝓝 0) :=
      tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy => (if_neg hy.2.ne).symm)
    have ha := (hc 1 (right_mem_Icc.mpr zero_le_one)).mono Ico_subset_Icc_self
    have he : g 1 = 0 := tendsto_nhds_unique ha.tendsto ht
    norm_num [g] at he

abbrev ContinuousPowersHaveDiscontinuousPointwiseLimit := exercise_5_9_19_b

end Bruckner.ElementaryRealAnalysis.Chapter05
