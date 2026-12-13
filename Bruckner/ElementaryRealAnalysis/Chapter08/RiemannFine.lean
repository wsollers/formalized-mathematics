import Bruckner.ElementaryRealAnalysis.Chapter06.Oscillation
import Bruckner.ElementaryRealAnalysis.Chapter08.DarbouxSums
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Mathlib.Algebra.Order.Group.Pointwise.Bounds
import Mathlib.Data.ENNReal.BigOperators

/-! §8.6.2, PDF 536–537. Suprema of differences need not be attained.
The converse uses the common point of all the Darboux brackets, without
assuming boundedness until one finite oscillation sum has supplied it. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04
open Chapter06 (OscillationOn)
open scoped ENNReal Pointwise

variable {a b ε I : ℝ} {f : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}

abbrev p536_l26 := @Chapter06.exercise_6_7_1
abbrev IntervalOscillationBySupremumAndInfimum := @p536_l26

theorem p536_l30 (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    IsGreatest (f '' Icc a b) (sSup (f '' Icc a b)) ∧
    IsLeast (f '' Icc a b) (sInf (f '' Icc a b)) ∧
    OscillationOn f (Icc a b) = ENNReal.ofReal (sSup (f '' Icc a b) - sInf (f '' Icc a b)) := by
  have hc := isCompact_Icc.image_of_continuousOn hf
  obtain ⟨hmax, hmin, _⟩ :=
    p266_l29 ((nonempty_Icc.mpr hab).image f) hc.isClosed hc.isBounded
  exact ⟨hmax, hmin, Chapter06.exercise_6_7_1 (Chapter05.theorem_5_49 hf)⟩

abbrev ContinuousIntervalOscillationUsesExtrema := @p536_l30

theorem p536_l31 (hf : ContinuousOn f (Icc a b)) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ c d : ℝ, c ≤ d → Icc c d ⊆ Icc a b → d - c < δ →
      OscillationOn f (Icc c d) < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, hu⟩ :=
    (Chapter05.definition_5_46 _ _).mp (Chapter05.theorem_5_48 hf) ε hε
  refine ⟨δ, hδ, fun c d hcd hs hw => ?_⟩
  obtain ⟨hmax, hmin, he⟩ := p536_l30 hcd (hf.mono hs)
  obtain ⟨u, h₁, eu⟩ := hmax.1
  obtain ⟨v, h₂, ev⟩ := hmin.1
  rw [he, ENNReal.ofReal_lt_ofReal_iff hε, ← eu, ← ev]
  apply (le_abs_self _).trans_lt
  apply hu u (hs h₁) v (hs h₂)
  rw [← Real.dist_eq]
  exact (Real.dist_le_of_mem_Icc h₁ h₂).trans_lt hw

abbrev ContinuousOscillationSmallOnShortSubintervals := @p536_l31

private theorem boundedCell (hb : GloballyBoundedOn f (Icc a b))
    (hp : IntervalPartition a b n x) {i : ℕ} (hi : i < n) :
    GloballyBoundedOn f (Icc (x i) (x (i + 1))) := by
  obtain ⟨M, hM⟩ := hb
  exact ⟨M, fun z hz => hM z (cellSubset hp hi hz)⟩

private theorem boundedImage (hb : GloballyBoundedOn f (Icc a b)) :
    Bornology.IsBounded (f '' Icc a b) := by
  obtain ⟨M, hM⟩ := hb
  apply (Metric.isBounded_Icc (-M) M).subset
  rintro _ ⟨z, hz, rfl⟩
  exact abs_le.mp (hM z hz)

theorem bounded_of_oscillationSum_lt_top {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}
    (hp : Chapter04.IntervalPartition a b n x) (h : OscillationSum f n x < ⊤) :
    ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M := by
  rw [OscillationSum, p537_l04, ENNReal.sum_lt_top] at h
  have hb : Bornology.IsBounded (f '' Icc a b) := by
    rw [(p268_l06 hp).1, image_iUnion₂]
    change Bornology.IsBounded (⋃ i ∈ Iio n, f '' Icc (x i) (x (i + 1)))
    apply (Bornology.isBounded_biUnion (Set.finite_Iio n)).mpr
    intro i hi
    have hw := ENNReal.ofReal_pos.mpr (sub_pos.mpr (hp.2.2.2 i hi))
    apply Metric.isBounded_iff_ediam_ne_top.mpr
    intro he
    exact (h i (Finset.mem_range.mpr hi)).ne (ENNReal.mul_eq_top.mpr (.inl ⟨hw.ne', he⟩))
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  refine ⟨M, fun z hz => ?_⟩
  simpa only [Metric.mem_closedBall, Real.dist_eq, sub_zero] using hM (mem_image_of_mem f hz)

abbrev FiniteOscillationSumForcesBoundedness := @bounded_of_oscillationSum_lt_top

private theorem gapAsSum (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    UpperSum f n x - LowerSum f n x = ∑ i ∈ Finset.range n, (x (i + 1) - x i) *
      (sSup (f '' Icc (x i) (x (i + 1))) - sInf (f '' Icc (x i) (x (i + 1)))) := by
  rw [UpperSum, p517_l23, LowerSum, p517_l29, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

theorem oscillationSum_eq_ofReal_sub (hb : GloballyBoundedOn f (Icc a b))
    (hp : IntervalPartition a b n x) :
    OscillationSum f n x = ENNReal.ofReal (UpperSum f n x - LowerSum f n x) := by
  rw [OscillationSum, p537_l04, gapAsSum, ENNReal.ofReal_sum_of_nonneg]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [Chapter06.exercise_6_7_1 (boundedCell hb hp hi'),
      ENNReal.ofReal_mul (sub_nonneg.mpr (hp.2.2.2 i hi').le)]
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    have h := boundedImage (boundedCell hb hp hi')
    exact mul_nonneg (sub_nonneg.mpr (hp.2.2.2 i hi').le) (sub_nonneg.mpr
      (csInf_le_csSup ⟨_, mem_image_of_mem f (leftTags hp i hi')⟩ h.bddBelow h.bddAbove))

abbrev WeightedOscillationEqualsDarbouxGap := @oscillationSum_eq_ofReal_sub

private theorem tagDifferenceAsSum (f : ℝ → ℝ) (n : ℕ) (x t u : ℕ → ℝ) :
    TaggedSum f n x t - TaggedSum f n x u =
      ∑ i ∈ Finset.range n, (x (i + 1) - x i) * (f (t i) - f (u i)) := by
  simp only [TaggedSum, p510_l19, mul_sub, Finset.sum_sub_distrib]

theorem p537_l13 (hI : HasRiemannIntegral f a b I) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x t u : ℕ → ℝ), IntervalPartition a b n x →
      MeshBelow n x δ → TagsOn n x t → TagsOn n x u →
      |TaggedSum f n x t - TaggedSum f n x u| < ε / 2 ∧
      |∑ i ∈ Finset.range n, (x (i + 1) - x i) * (f (t i) - f (u i))| ≤ ε / 2 ∧
      ε / 2 < ε := by
  obtain ⟨δ, hδ, h⟩ := hI.2 (ε / 4) (by linarith)
  refine ⟨δ, hδ, fun n x t u hp hm ht hu => ?_⟩
  have h₁ := h n x t hp hm ht
  have h₂ := h n x u hp hm hu
  rw [abs_sub_comm] at h₂
  have hd : |TaggedSum f n x t - TaggedSum f n x u| < ε / 2 := by
    linarith [abs_sub_le (TaggedSum f n x t) I (TaggedSum f n x u)]
  rw [← tagDifferenceAsSum f n x t u]
  exact ⟨hd, hd.le, half_lt_self hε⟩

abbrev FineTagDifferencesSatisfyInequalityFive := @p537_l13

/-- In the extended formula even an unbounded image is allowed: reversing
the pair turns each absolute difference into a signed difference. -/
theorem oscillationOn_eq_iSup_sub (f : ℝ → ℝ) (S : Set ℝ) :
    OscillationOn f S = ⨆ t ∈ S, ⨆ u ∈ S, ENNReal.ofReal (f t - f u) := by
  rw [Chapter06.definition_6_24_supremum]
  apply le_antisymm
  · refine iSup₂_le fun t ht => iSup₂_le fun u hu => ?_
    rcases le_total (f u) (f t) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_iSup₂_of_le t ht (le_iSup₂_of_le u hu le_rfl)
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_iSup₂_of_le u hu (le_iSup₂_of_le t ht le_rfl)
  · refine iSup₂_le fun t ht => iSup₂_le fun u hu => ?_
    exact le_iSup₂_of_le t ht (le_iSup₂_of_le u hu (ENNReal.ofReal_le_ofReal (le_abs_self _)))

abbrev ExtendedOscillationBySignedDifferences := oscillationOn_eq_iSup_sub

/-- Pointwise set subtraction takes the two samples independently. -/
theorem p537_l55 (hab : a ≤ b) (hb : GloballyBoundedOn f (Icc a b)) :
    IsLUB ((f '' Icc a b) - (f '' Icc a b)) (sSup (f '' Icc a b) - sInf (f '' Icc a b)) ∧
    ENNReal.ofReal (sSup ((f '' Icc a b) - (f '' Icc a b))) = OscillationOn f (Icc a b) := by
  have hne := (nonempty_Icc.mpr hab).image f
  have h := boundedImage hb
  have hsup := (isLUB_csSup hne h.bddAbove).sub (isGLB_csInf hne h.bddBelow)
  exact ⟨hsup, by rw [hsup.csSup_eq (hne.sub hne), Chapter06.exercise_6_7_1 hb]⟩

abbrev SupremumOfSignedCellDifferencesIsOscillation := @p537_l55

/-- To exceed any proposed smaller upper bound, allow the same loss per
unit length on every cell. The total allowed loss is exactly the deficit. -/
theorem p537_l59 (hab : a < b) (hb : GloballyBoundedOn f (Icc a b))
    (hp : IntervalPartition a b n x) :
    IsLUB ((TaggedSum f n x '' {t | TagsOn n x t}) - (TaggedSum f n x '' {u | TagsOn n x u}))
      (UpperSum f n x - LowerSum f n x) := by
  constructor
  · intro r hr
    obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_sub.mp hr
    exact sub_le_sub (exercise_8_2_17_d hb hp ht).2 (exercise_8_2_17_d hb hp hu).1
  intro c hc
  by_contra h
  let d := (UpperSum f n x - LowerSum f n x - c) / (b - a)
  have hd : 0 < d := div_pos (sub_pos.mpr (lt_of_not_ge h)) (sub_pos.mpr hab)
  have approx (i : ℕ) (hi : i < n) :
      ∃ t ∈ Icc (x i) (x (i + 1)), ∃ u ∈ Icc (x i) (x (i + 1)),
        sSup (f '' Icc (x i) (x (i + 1))) - sInf (f '' Icc (x i) (x (i + 1))) - d <
          f t - f u := by
    have hsup := (p537_l55 (hp.2.2.2 i hi).le (boundedCell hb hp hi)).1
    obtain ⟨v, hv, hlt, _⟩ := hsup.exists_between (sub_lt_self _ hd)
    obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_sub.mp hv
    exact ⟨t, ht, u, hu, hlt⟩
  choose! t ht u hu htu using approx
  have hlt : UpperSum f n x - LowerSum f n x - (b - a) * d <
      TaggedSum f n x t - TaggedSum f n x u := by
    rw [gapAsSum, ← sumWidths hp, Finset.sum_mul, ← Finset.sum_sub_distrib, tagDifferenceAsSum]
    refine Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hp.1.ne') fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [← mul_sub]
    exact mul_lt_mul_of_pos_left (htu i hi') (sub_pos.mpr (hp.2.2.2 i hi'))
  have he : (b - a) * d = UpperSum f n x - LowerSum f n x - c :=
    mul_div_cancel₀ _ (sub_pos.mpr hab).ne'
  rw [he, sub_sub_cancel] at hlt
  exact hlt.not_ge (hc (Set.sub_mem_sub ⟨t, ht, rfl⟩ ⟨u, hu, rfl⟩))

abbrev DarbouxGapIsSupremumOfTaggedDifferences := @p537_l59

/-- Completeness supplies a common comparison point even before the
brackets shrink: every lower sum lies below every upper sum by refinement. -/
theorem p537_l61 (hab : a < b)
    (h : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (n : ℕ) (x : ℕ → ℝ),
      IntervalPartition a b n x → MeshBelow n x δ → OscillationSum f n x < ENNReal.ofReal ε) :
    ∃ I : ℝ, HasRiemannIntegral f a b I ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition a b n x → MeshBelow n x δ → TagsOn n x t →
        ∀ (m : ℕ) (y u : ℕ → ℝ), IntervalPartition a b m y → MeshBelow m y δ → TagsOn m y u →
          |TaggedSum f n x t - TaggedSum f m y u| < ε := by
  obtain ⟨δ₀, hδ₀, h₀⟩ := h 1 zero_lt_one
  obtain ⟨k, z, hz, hmz⟩ := Chapter05.p344_l24 hab hδ₀
  have hb := bounded_of_oscillationSum_lt_top hz ((h₀ k z hz hmz).trans ENNReal.ofReal_lt_top)
  let S := {r : ℝ | ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧ LowerSum f n x = r}
  have hne : S.Nonempty := ⟨_, k, z, hz, rfl⟩
  have hupper {n : ℕ} {x : ℕ → ℝ} (hp : IntervalPartition a b n x) :
      UpperSum f n x ∈ upperBounds S := by
    rintro _ ⟨m, y, hq, rfl⟩
    exact exercise_8_2_17_b hb hq hp
  have hI : HasRiemannIntegral f a b (sSup S) := by
    refine ⟨hab, fun ε hε => ?_⟩
    obtain ⟨δ, hδ, hsmall⟩ := h ε hε
    refine ⟨δ, hδ, fun n x t hp hm ht => ?_⟩
    have hgap := hsmall n x hp hm
    rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε] at hgap
    have hs : sSup S ∈ Icc (LowerSum f n x) (UpperSum f n x) :=
      ⟨le_csSup ⟨_, hupper hp⟩ ⟨n, x, hp, rfl⟩, csSup_le hne (fun _ hr => hupper hp hr)⟩
    rw [← Real.dist_eq]
    exact (Real.dist_le_of_mem_Icc (exercise_8_2_17_d hb hp ht) hs).trans_lt hgap
  refine ⟨sSup S, hI, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hclose⟩ := hI.2 _ (half_pos hε)
  refine ⟨δ, hδ, fun n x t hp hm ht m y u hq hm' hu => ?_⟩
  have h₁ := hclose n x t hp hm ht
  have h₂ := hclose m y u hq hm' hu
  rw [abs_sub_comm] at h₂
  exact (abs_sub_le _ (sSup S) _).trans_lt ((add_lt_add h₁ h₂).trans_eq (add_halves ε))

abbrev SmallOscillationBracketsGiveCauchySumsAndIntegral := @p537_l61

theorem theorem_8_15 {a b : ℝ} {f : ℝ → ℝ} (hab : a < b) :
    RiemannIntegrable f a b ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (x : ℕ → ℝ), Chapter04.IntervalPartition a b n x → MeshBelow n x δ →
        OscillationSum f n x < ENNReal.ofReal ε := by
  constructor
  · rintro ⟨I, hI⟩ ε hε
    obtain ⟨δ, hδ, h⟩ := p537_l13 hI hε
    refine ⟨δ, hδ, fun n x hp hm => ?_⟩
    have hb := p534_l04 hI
    rw [oscillationSum_eq_ofReal_sub hb hp, ENNReal.ofReal_lt_ofReal_iff hε]
    refine lt_of_le_of_lt ?_ (half_lt_self hε)
    refine (p537_l59 hab hb hp).2 ?_
    intro r hr
    obtain ⟨_, ⟨t, ht, rfl⟩, _, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_sub.mp hr
    exact (le_abs_self _).trans (h n x t u hp hm ht hu).1.le
  · intro h
    obtain ⟨I, hI, _⟩ := p537_l61 hab h
    exact ⟨I, hI⟩

abbrev RiemannIntegrableIffAllFineOscillationSumsAreSmall := @theorem_8_15

end Bruckner.ElementaryRealAnalysis.Chapter08
