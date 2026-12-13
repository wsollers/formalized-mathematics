import Bruckner.ElementaryRealAnalysis.Chapter06.ContinuitySetsConstruction
import Bruckner.ElementaryRealAnalysis.Chapter06.Oscillation

/-! §6.7.2, Theorem 6.28. The two point sets are subsets of the domain,
and continuity at its endpoints is relative to it. The forward argument
uses only closedness of the interval, not connectedness. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter06

open Set Filter Chapter04
open scoped ENNReal Topology

noncomputable section

theorem p404_l43 (f : ℝ → ℝ) (I : Set ℝ) :
    {x | x ∈ I ∧ ContinuousWithinAt f I x} = I ∩ {x | OscillationWithin f I x = 0} := by
  ext x
  exact ⟨fun hx => ⟨hx.1, (theorem_6_25 hx.1).mp hx.2⟩,
    fun hx => ⟨hx.1, (theorem_6_25 hx.1).mpr hx.2⟩⟩

abbrev ContinuitySetAsZeroOscillationTrace := p404_l43

def p404_l46 (f : ℝ → ℝ) (I : Set ℝ) (n : ℕ) : Set ℝ :=
  I ∩ {x | ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ OscillationWithin f I x}

abbrev OscillationThresholdTrace := p404_l46

theorem p405_l04 (f : ℝ → ℝ) {I : Set ℝ} (hI : IsClosed I) :
    (∀ n, IsClosed (p404_l46 f I n)) ∧ IsFσ (⋃ n, p404_l46 f I n) := by
  have hc : ∀ n, IsClosed (p404_l46 f I n) := fun n =>
    hI.inter (theorem_6_27 f I (ENNReal.ofReal (1 / ((n : ℝ) + 1)))).2
  exact ⟨hc, (definition_6_18_iff _).mpr ⟨p404_l46 f I, hc, rfl⟩⟩

abbrev ClosedOscillationThresholdsGiveFSigmaUnion := @p405_l04

theorem p405_l10 (f : ℝ → ℝ) (I : Set ℝ) :
    {x | x ∈ I ∧ ¬ ContinuousWithinAt f I x} = (⋃ n, p404_l46 f I n) ∧
    {x | x ∈ I ∧ ContinuousWithinAt f I x} = I \ (⋃ n, p404_l46 f I n) := by
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hd : {x | x ∈ I ∧ ¬ ContinuousWithinAt f I x} = ⋃ n, p404_l46 f I n := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      have hp : 0 < OscillationWithin f I x :=
        pos_iff_ne_zero.mpr (fun hz => hn ((theorem_6_25 hx).mpr hz))
      obtain ⟨n, hlt⟩ := (ht.eventually (eventually_lt_nhds hp)).exists
      exact mem_iUnion.mpr ⟨n, hx, hlt.le⟩
    · intro hx
      obtain ⟨n, hi, hn⟩ := mem_iUnion.mp hx
      refine ⟨hi, fun hc => ?_⟩
      change ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ OscillationWithin f I x at hn
      have hp : 0 < ENNReal.ofReal (1 / ((n : ℝ) + 1)) := ENNReal.ofReal_pos.mpr (by positivity)
      exact hp.not_ge (hn.trans_eq ((theorem_6_25 hi).mp hc))
  refine ⟨hd, ?_⟩
  rw [← hd]
  ext x
  exact ⟨fun hx => ⟨hx.1, fun hn => hn.2 hx.2⟩,
    fun hx => ⟨hx.1, Classical.byContradiction fun hn => hx.2 ⟨hx.1, hn⟩⟩⟩

abbrev DiscontinuitiesAsOscillationThresholdUnion := p405_l10

theorem theorem_6_28_forward (f : ℝ → ℝ) {I : Set ℝ} (hI : IsClosed I) :
    IsGδ {x | x ∈ I ∧ ContinuousWithinAt f I x} ∧
      IsFσ {x | x ∈ I ∧ ¬ ContinuousWithinAt f I x} := by
  obtain ⟨hd, hc⟩ := p405_l10 f I
  rw [hc, hd, sdiff_eq]
  have hb := (p405_l04 f hI).2
  exact ⟨hI.isGδ.inter hb, hb⟩

abbrev BorelClassesOfContinuityAndDiscontinuitySets := @theorem_6_28_forward

theorem theorem_6_28 :
    (∀ (f : ℝ → ℝ) (I : Set ℝ), IsClosed I →
      IsGδ {x | x ∈ I ∧ ContinuousWithinAt f I x} ∧
      IsFσ {x | x ∈ I ∧ ¬ ContinuousWithinAt f I x}) ∧
    (∀ H : Set ℝ, IsGδ H → ∃ f : ℝ → ℝ, {x | ContinuousAt f x} = H) :=
  ⟨fun f _ hI => theorem_6_28_forward f hI, fun _ hH => theorem_6_28_converse hH⟩

abbrev ContinuitySetsAndTheirRealization := theorem_6_28

theorem p404_l31 (E : Set ℝ) : (∃ f : ℝ → ℝ, {x | ContinuousAt f x} = E) ↔ IsGδ E := by
  refine ⟨?_, theorem_6_28_converse⟩
  rintro ⟨f, rfl⟩
  simpa only [mem_univ, true_and, continuousWithinAt_univ] using
    (theorem_6_28_forward f isClosed_univ).1

abbrev ContinuitySetIffGDelta := p404_l31

theorem p404_l34 : ∃ f : ℝ → ℝ, {x | ContinuousAt f x} = RationalPointsᶜ :=
  (p404_l31 _).mpr (countable_range ((↑) : ℚ → ℝ)).isGδ_compl

abbrev IrrationalsCanBeTheContinuitySet := p404_l34

theorem p407_l04 : ¬ ∃ f : ℝ → ℝ, {x | ContinuousAt f x} = RationalPoints :=
  fun h => example_6_19.2.2.1 ((p404_l31 _).mp h)

abbrev RationalsCannotBeTheContinuitySet := p407_l04

end

end Bruckner.ElementaryRealAnalysis.Chapter06
