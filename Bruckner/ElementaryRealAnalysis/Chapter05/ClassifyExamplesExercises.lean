import Bruckner.ElementaryRealAnalysis.Chapter05.Darboux
import Bruckner.ElementaryRealAnalysis.Chapter05.Discontinuities
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionDirichlet
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionExamples
import Bruckner.ElementaryRealAnalysis.Chapter05.LimitCompositionIndicators
import Bruckner.ElementaryRealAnalysis.Chapter05.OscillatingIVP

/-! §5.9.1. Exercises 5.9.1–4 and 5.9.6–8. The intermediate-value
argument works also at a nonisolated endpoint of the interval. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Set Filter
open scoped Topology
open Chapter04 (RationalPoints)

variable {I S : Set ℝ} {f : ℝ → ℝ} {x : ℝ}

theorem exercise_5_9_1 (hI : I.OrdConnected) (hf : IntermediateValueOn f I) (x : ℝ) :
    ¬ RemovableAt f I x ∧ ¬ JumpAt f I x := by
  refine ⟨?_, fun ⟨hx, d, hj⟩ => p328_l24 hI hf hx d hj⟩
  rintro ⟨hx, ha, L, ht, hne⟩
  have hn := (p285_l11 I x).mp ha
  obtain ⟨d, hd⟩ := nonempty_uIoo.mpr hne.symm
  have hev : {y | d ∈ uIoo (f x) (f y)} ∈ 𝓝[I \ {x}] x := by
    rw [uIoo_eq_union] at hd
    rcases hd with h | h
    · exact (ht.eventually (eventually_gt_nhds h.2)).mono fun _ hy => mem_uIoo_of_lt h.1 hy
    · exact (ht.eventually (eventually_lt_nhds h.1)).mono fun _ hy => mem_uIoo_of_gt hy h.2
  obtain ⟨U, hU, hu⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hev
  obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hm : Ioo a b ∈ 𝓝[I \ {x}] x := mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hab)
  obtain ⟨y, hy, hys⟩ := hn.nonempty_of_mem (inter_mem hm self_mem_nhdsWithin)
  have hdy : d ∈ uIoo (f x) (f y) := hu ⟨hsub hy, hys⟩
  obtain ⟨z, hz, he⟩ := note_5_8_8_a.mp hf x hx y hys.1
    (nonempty_uIoo.mp ⟨d, hdy⟩) d hdy
  have hz' := uIoo_subset_Ioo (Ioo_subset_Icc_self hab) (Ioo_subset_Icc_self hy) hz
  have hzI : z ∈ I := hI.uIcc_subset hx hys.1 (uIoo_subset_uIcc_self hz)
  have hzx : z ≠ x := by rintro rfl; exact left_notMem_uIoo hz
  have hdz : d ∈ uIoo (f x) (f z) := hu ⟨hsub hz', hzI, hzx⟩
  rw [he] at hdz
  exact right_notMem_uIoo hdz

abbrev DarbouxExcludesRemovablePointsAndJumps := @exercise_5_9_1

theorem exercise_5_9_2 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    (ContinuousWithinAt DirichletOnUnitInterval (Icc 0 1) x ↔ Irrational x ∨ x = 0) ∧
    (RemovableAt DirichletOnUnitInterval (Icc 0 1) x ↔ x ∈ RationalPoints ∧ x ≠ 0) := by
  have hc := p320_l04_corrected x hx
  have hd := p353_l06 hx DirichletOnUnitInterval
  rw [hc] at hd
  refine ⟨hc, ?_⟩
  constructor
  · intro hr
    have hn := hd.mpr (.inr hr)
    refine ⟨?_, fun he => hn (.inr he)⟩
    by_contra hi
    exact hn (.inl hi)
  · rintro ⟨hq, hn⟩
    exact (hd.mp (fun h => h.elim (fun hi => hi hq) hn)).resolve_left
      (fun h => h ⟨0, p319_l30 x hx⟩)

abbrev DirichletRemovableExactlyAtNonzeroRationals := exercise_5_9_2

private theorem noCantorInterval {a b : ℝ} (hab : a < b) (hs : Ioo a b ⊆ cantorSet) : False := by
  obtain ⟨z, haz, hzb⟩ := exists_between hab
  have hz : z ∈ Ioo a b := ⟨haz, hzb⟩
  obtain ⟨_, v, hv, _, ht⟩ := (note_112 z).2 (hs hz)
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_Ioo.mem_nhds hz)).exists
  exact (hv n).2.2 (hs hn)

private theorem cantorLimitZero {l : Filter ℝ} {L : ℝ}
    (ht : Tendsto (RealCharacteristic cantorSet) l (𝓝 L)) (hn : cantorSet ∉ l) : L = 0 := by
  by_contra he
  apply hn
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds he)] with y hy
  by_contra h
  exact hy (indicator_of_notMem h _)

theorem exercise_5_9_3 (x : ℝ) :
    (ContinuousAt (RealCharacteristic cantorSet) x ↔ x ∉ cantorSet) ∧
    (EssentialAt (RealCharacteristic cantorSet) (Set.univ : Set ℝ) x ↔ x ∈ cantorSet) := by
  have hc : ContinuousAt (RealCharacteristic cantorSet) x ↔ x ∉ cantorSet := by
    rw [continuousAt_iff_punctured_nhds]
    refine ⟨fun h hx => (p322_l12 x).2 hx ⟨_, h⟩, ?_⟩
    intro hx
    have he : RealCharacteristic cantorSet x = 0 := indicator_of_notMem hx _
    rw [he]
    exact (p322_l12 x).1 hx
  refine ⟨hc, ?_⟩
  constructor
  · intro h
    by_contra hx
    exact p354_l06 h ⟨_, (hc.mpr hx).continuousWithinAt⟩
  · intro hx
    refine ⟨mem_univ _, ?_⟩
    simp only [univ_inter]
    by_cases hr : ∃ R : ℝ, Tendsto (RealCharacteristic cantorSet) (𝓝[>] x) (𝓝 R)
    · right
      rintro ⟨L, hL⟩
      obtain ⟨R, hR⟩ := hr
      have h₁ : R = 0 := by
        apply cantorLimitZero hR
        intro h
        obtain ⟨b, hb, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
        exact noCantorInterval hb hs
      have h₂ : L = 0 := by
        apply cantorLimitZero hL
        intro h
        obtain ⟨a, ha, hs⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp h
        exact noCantorInterval ha hs
      subst R
      subst L
      refine (p322_l12 x).2 hx ⟨0, ?_⟩
      rw [compl_eq_univ_sdiff, LimitSides.split, univ_inter, univ_inter]
      exact ⟨hR, hL⟩
    · exact .inl hr

abbrev CantorCharacteristicEssentialExactlyOnCantorSet := exercise_5_9_3

private theorem rationalImageConstant (hq : ∀ y, f y ∈ RationalPoints)
    (hs : IsPreconnected S) (hc : ContinuousOn f S) {a b : ℝ} (ha : a ∈ S) (hb : b ∈ S) :
    f a = f b := by
  have hn : ∀ u ∈ S, ∀ v ∈ S, ¬ f u < f v := by
    intro u hu v hv h
    obtain ⟨d, hd, hu', hv'⟩ := exists_irrational_btwn h
    obtain ⟨w, _, he⟩ := hs.intermediate_value hu hv hc (show d ∈ Icc (f u) (f v) from
      ⟨hu'.le, hv'.le⟩)
    exact hd (he ▸ hq w)
  exact le_antisymm (le_of_not_gt (hn b hb a ha)) (le_of_not_gt (hn a ha b hb))

theorem exercise_5_9_4 (hq : ∀ y, f y ∈ RationalPoints) (hd : ¬ ContinuousAt f x)
    (hc : ∀ y, y ≠ x → ContinuousAt f y) :
    (f (x - 1) = f (x + 1) ∧ RemovableAt f (Set.univ : Set ℝ) x) ∨
    (f (x - 1) ≠ f (x + 1) ∧ JumpAt f (Set.univ : Set ℝ) x) := by
  have side (S : Set ℝ) (hs : IsPreconnected S) (hx : x ∉ S) (a : ℝ) (ha : a ∈ S) :
      Tendsto f (𝓝[S] x) (𝓝 (f a)) := by
    have hcont : ContinuousOn f S := fun y hy =>
      (hc y (fun he => hx (he ▸ hy))).continuousWithinAt
    exact tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun _ hy =>
      rationalImageConstant hq hs hcont ha hy)
  have hl := side (Iio x) isPreconnected_Iio (by simp) (x - 1) (mem_Iio.mpr (by linarith))
  have hr := side (Ioi x) isPreconnected_Ioi (by simp) (x + 1) (mem_Ioi.mpr (by linarith))
  rcases eq_or_ne (f (x - 1)) (f (x + 1)) with he | he
  · rw [he] at hl
    have hn := (p353_l06 (mem_univ x) f).mp (fun h => hd ((continuousWithinAt_univ f x).mp h))
    refine .inl ⟨he, hn.resolve_left (fun h => h ⟨f (x + 1), ?_⟩)⟩
    rw [LimitSides.split, univ_inter, univ_inter]
    exact ⟨hr, hl⟩
  · exact .inr ⟨he, mem_univ _, _, (p317_l04 hr hl he.symm).1⟩

abbrev SingleRationalValuedDiscontinuityBySideValues := @exercise_5_9_4

theorem exercise_5_9_6 :
    ∃ g : ℝ → ℝ, ContinuousAt g 0 ∧ ∀ y : ℝ, y ≠ 0 → EssentialAt g (Set.univ : Set ℝ) y := by
  refine ⟨fun y => y * RealCharacteristic RationalPoints y, ?_, ?_⟩
  · apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε, hε, ?_⟩
    intro y hy
    by_cases h : y ∈ RationalPoints
    · simpa only [(p318_l33 y).1 h, mul_one, zero_mul] using hy
    · simpa only [(p318_l33 y).2 h, mul_zero, zero_mul, dist_self] using hε
  · intro y hy
    refine ⟨mem_univ _, Or.inl ?_⟩
    rw [univ_inter]
    rintro ⟨L, hL⟩
    have hid : Tendsto (fun t : ℝ => t) (𝓝[>] y) (𝓝 y) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    refine (p319_l06 y).1 ⟨L / y, (hL.div hid hy).congr' ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (compl_singleton_mem_nhds hy)] with t ht
    exact mul_div_cancel_left₀ _ (show t ≠ 0 from ht)

abbrev RationalIndicatorTimesArgumentContinuousOnlyAtZero := exercise_5_9_6

private theorem continuousSignSquare (g : ℝ → ℝ) (hg : ∀ y, g y = 0 ∨ g y = 1) :
    Continuous (fun y => (2 * g y - 1) ^ 2) := by
  have he : (fun y => (2 * g y - 1) ^ 2) = fun _ => (1 : ℝ) := by
    funext y
    rcases hg y with h | h <;> norm_num [h]
  rw [he]
  exact continuous_const

theorem exercise_5_9_7 :
    ∃ g : ℝ → ℝ, JumpAt g (Set.univ : Set ℝ) 0 ∧ Continuous (fun y => g y ^ 2) := by
  obtain ⟨hr, hl, _⟩ := p320_l18
  have hj := (p317_l04 ((hr.const_mul 2).sub_const 1) ((hl.const_mul 2).sub_const 1)
    (by norm_num)).1
  refine ⟨fun y => 2 * RightClosedStep y - 1, ⟨mem_univ _, _, hj⟩,
    continuousSignSquare RightClosedStep ?_⟩
  intro y
  by_cases h : y < 0 <;> simp [RightClosedStep, p320_l13, h]

abbrev SignStepJumpsWithContinuousSquare := exercise_5_9_7

theorem exercise_5_9_8 :
    ∃ g : ℝ → ℝ, (∀ y, EssentialAt g (Set.univ : Set ℝ) y) ∧ Continuous (fun y => g y ^ 2) := by
  refine ⟨fun y => 2 * RealCharacteristic RationalPoints y - 1, ?_,
    continuousSignSquare (RealCharacteristic RationalPoints) ?_⟩
  · intro y
    refine ⟨mem_univ _, Or.inl ?_⟩
    rw [univ_inter]
    rintro ⟨L, hL⟩
    refine (p319_l06 y).1 ⟨(L + 1) / 2, ((hL.add_const 1).div_const 2).congr ?_⟩
    intro t
    ring
  · intro y
    by_cases h : y ∈ RationalPoints
    · exact .inr ((p318_l33 y).1 h)
    · exact .inl ((p318_l33 y).2 h)

abbrev RationalSignEverywhereEssentialWithContinuousSquare := exercise_5_9_8

end Bruckner.ElementaryRealAnalysis.Chapter05
