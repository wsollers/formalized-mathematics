import Bruckner.ElementaryRealAnalysis.Chapter06.ContinuitySets
import Mathlib.Tactic.NormNum

/-! §6.7.2, Exercises 6.7.6–7. In the last display on p. 385, the second
distance must also be measured from `α k`; the printed `β k` changes the minimum. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Chapter04
open scoped Classical

noncomputable section

def exercise_6_7_6_sets (q : ℕ ≃ ℚ) : ℕ → Set ℝ :=
  p405_l12 fun i => ({(q i : ℝ)} : Set ℝ)ᶜ

abbrev DeleteRationalPrefixes := exercise_6_7_6_sets

theorem exercise_6_7_6 (q : ℕ ≃ ℚ) :
    let G := exercise_6_7_6_sets q
    G 0 = univ ∧ Antitone G ∧ (∀ n, IsOpen (G n)) ∧ (⋂ n, G n) = RationalPointsᶜ ∧
      {x | ContinuousAt (p405_l22 G ReciprocalLevels MidpointLevels) x} = RationalPointsᶜ := by
  have hq : range (fun i => (q i : ℝ)) = RationalPoints := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨q i, rfl⟩
    · rintro ⟨r, rfl⟩
      exact ⟨q.symm r, by simp⟩
  obtain ⟨he, ho, _⟩ := p394_l33 _ hq
  obtain ⟨h₀, ha, hu, hi⟩ := p405_l18 _ ho
  exact ⟨h₀, ha, hu, hi.trans he, (p405_l33 p405_l20 h₀ ha hu).trans (hi.trans he)⟩

abbrev DeletingRationalsRealizesIrrationalContinuitySet := exercise_6_7_6

theorem exercise_6_7_6_layer (q : ℕ ≃ ℚ) (k : ℕ) :
    exercise_6_7_6_sets q k \ exercise_6_7_6_sets q (k + 1) = {(q k : ℝ)} := by
  unfold exercise_6_7_6_sets p405_l12
  ext x
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨hx, hn⟩
    by_contra hne
    apply hn
    refine mem_iInter₂.mpr fun i hi => ?_
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) with h | rfl
    · exact mem_iInter₂.mp hx i (Finset.mem_range.mpr h)
    · exact hne
  · rintro rfl
    refine ⟨mem_iInter₂.mpr ?_, fun hn => mem_iInter₂.mp hn k
      (Finset.mem_range.mpr (Nat.lt_succ_self k)) (mem_singleton _)⟩
    intro i hi he
    change (q k : ℝ) = (q i : ℝ) at he
    have heq : k = i := q.injective (Rat.cast_injective he)
    exact (Finset.mem_range.mp hi).ne heq.symm

abbrev RationalDeletionLayersAreSingletons := exercise_6_7_6_layer

theorem exercise_6_7_6_spikes (q : ℕ ≃ ℚ) :
    p405_l22 (exercise_6_7_6_sets q) ReciprocalLevels MidpointLevels =
      EnumeratedRationalSpikes q := by
  obtain ⟨_, ha, _, he, _⟩ := exercise_6_7_6 q
  funext x
  by_cases hx : Irrational x
  · have hi : x ∈ ⋂ n, exercise_6_7_6_sets q n := by rw [he]; exact hx
    rw [p405_l27 _ _ hi, example_6_23_irrational q hx]
  obtain ⟨r, rfl⟩ := exists_rat_of_not_irrational hx
  obtain ⟨k, rfl⟩ := q.surjective r
  have hk : (q k : ℝ) ∈ exercise_6_7_6_sets q k \ exercise_6_7_6_sets q (k + 1) := by
    rw [exercise_6_7_6_layer]
    exact mem_singleton _
  rw [p405_l29 _ _ ha hk, if_pos (show (q k : ℝ) ∈ RationalPoints from ⟨q k, rfl⟩),
    example_6_23_rational, ReciprocalLevels]

abbrev LayerConstructionRecoversEnumeratedRationalSpikes := exercise_6_7_6_spikes

/-- `c` is the center used in the second absolute value. -/
def LayerGapCandidates (a b : ℕ → ℝ) (k : ℕ) (c : ℝ) : Set ℝ :=
  {d | ∃ i, i ≠ k ∧ d = min |a i - a k| |b i - c|}

theorem exercise_6_7_7_minimum {a b : ℕ → ℝ} (h : InterlacedLevels a b) (k : ℕ) :
    IsLeast (LayerGapCandidates a b k (a k)) (Metric.infDist (a k) (p406_l18 a b k)) := by
  have hl : ∀ i, i ≠ k → Metric.infDist (a k) (p406_l18 a b k) ≤
      min |a i - a k| |b i - a k| := by
    intro i hi
    rw [← Real.dist_eq, ← Real.dist_eq, dist_comm (a i), dist_comm (b i)]
    exact le_min (Metric.infDist_le_dist_of_mem (Or.inr ⟨i, hi, Or.inl rfl⟩))
      (Metric.infDist_le_dist_of_mem (Or.inr ⟨i, hi, Or.inr rfl⟩))
  refine ⟨?_, ?_⟩
  · obtain ⟨y, hy, he⟩ :=
      (p406_l25 h k).2.exists_infDist_eq_dist ⟨0, Or.inl rfl⟩ (a k)
    have hn : y ≠ 0 := by
      intro hz
      subst y
      have hu := (hl (k + 1) (Nat.succ_ne_self k)).trans (min_le_left _ _)
      rw [he, Real.dist_eq, sub_zero, abs_of_pos ((h.pos k).trans (h.gap k)),
        abs_of_neg (sub_neg.mpr (h.anti (Nat.lt_succ_self k)))] at hu
      linarith only [hu, h.pos (k + 1), h.gap (k + 1)]
    obtain ⟨i, hi, hv⟩ := Or.resolve_left hy hn
    refine ⟨i, hi, le_antisymm (hl i hi) ?_⟩
    rw [he, dist_comm, Real.dist_eq]
    rcases hv with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  · rintro _ ⟨i, hi, rfl⟩
    exact hl i hi

abbrev DistanceToOtherLevelsIsAttainedMinimum := @exercise_6_7_7_minimum

theorem exercise_6_7_7_corrected {a b : ℕ → ℝ} (h : InterlacedLevels a b) (k : ℕ) :
    Metric.infDist (a k) (p406_l18 a b k) / 2 =
      sInf (LayerGapCandidates a b k (a k)) / 2 := by
  rw [(exercise_6_7_7_minimum h k).csInf_eq]

abbrev HalfDistanceWithBothDifferencesCenteredAtAlpha := @exercise_6_7_7_corrected

private theorem firstGap {a b : ℕ → ℝ} (h : InterlacedLevels a b) (c : ℝ) (hc : b 1 < c) :
    IsLeast (LayerGapCandidates a b 0 c) (min |a 1 - a 0| |b 1 - c|) := by
  refine ⟨⟨1, Nat.one_ne_zero, rfl⟩, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  have hi' : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi
  have hb : StrictAnti b := strictAnti_nat_of_succ_lt fun n => (h.gap _).trans (h.step n)
  rw [abs_of_neg (sub_neg.mpr (h.anti Nat.zero_lt_one)), abs_of_neg (sub_neg.mpr hc)]
  refine le_min ((min_le_left _ _).trans ?_) ((min_le_right _ _).trans ?_)
  · linarith only [h.anti.antitone hi', neg_le_abs (a i - a 0)]
  · linarith only [hb.antitone hi', neg_le_abs (b i - c)]

theorem exercise_6_7_7_counterexample :
    let a := ReciprocalLevels
    let b := MidpointLevels
    InterlacedLevels a b ∧ Metric.infDist (a 0) (p406_l18 a b 0) / 2 = 1 / 4 ∧
    sInf (LayerGapCandidates a b 0 (b 0)) / 2 = 1 / 6 ∧
    Metric.infDist (a 0) (p406_l18 a b 0) / 2 ≠ sInf (LayerGapCandidates a b 0 (b 0)) / 2 := by
  have ht := firstGap p405_l20 (ReciprocalLevels 0) (by norm_num [MidpointLevels, ReciprocalLevels])
  have hp := firstGap p405_l20 (MidpointLevels 0) (by norm_num [MidpointLevels, ReciprocalLevels])
  refine ⟨p405_l20, ?_⟩
  rw [exercise_6_7_7_corrected p405_l20 0, ht.csInf_eq, hp.csInf_eq]
  norm_num [MidpointLevels, ReciprocalLevels, min_def]

abbrev PrintedMixedCenterMinimumFails := exercise_6_7_7_counterexample

end

end Bruckner.ElementaryRealAnalysis.Chapter06
