import Bruckner.ElementaryRealAnalysis.Chapter08.GaugeIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannProperties
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! §8.9. The local linearization permits a radius depending on the
point. Replacing the radius by a global mesh would integrate even the
bounded derivative of the Pompeiu inverse in the ordinary sense. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04
open scoped Topology

variable {a b z ε r : ℝ} {F f : ℝ → ℝ} {n : ℕ} {x t : ℕ → ℝ}

abbrev p552_l30 := @theorem_8_27
abbrev OrdinaryFundamentalTheoremRequiresIntegrability := @p552_l30

def p553_l09 (F f : ℝ → ℝ) (a b ε z r : ℝ) : Prop :=
  ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, z ∈ Icc u v → u < v → v - u < r →
    |F v - F u - f z * (v - u)| < ε * (v - u)

abbrev ChordErrorBelow := p553_l09

theorem p553_l07 (h : HasDerivWithinAt F (f z) (Icc a b) z) (hε : 0 < ε) :
    ∃ r > 0, ChordErrorBelow F f a b ε z r := by
  have he := (hasDerivWithinAt_iff_isLittleO.mp h).bound (half_pos hε)
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨r, hr, ?_⟩
  intro u hu v hv hz huv hw
  have herr (y : ℝ) (hy : y ∈ Icc a b) (hcell : y ∈ Icc u v) :
      |F y - F z - (y - z) * f z| ≤ ε / 2 * |y - z| := by
    have hb : y ∈ Metric.ball z r :=
      Metric.mem_ball.mpr ((Real.dist_le_of_mem_Icc hcell hz).trans_lt hw)
    simpa only [Set.mem_setOf_eq, smul_eq_mul, Real.norm_eq_abs] using hsmall (show y ∈ Metric.ball z r ∩ Icc a b
      from ⟨hb, hy⟩)
  have hl := herr u hu (left_mem_Icc.mpr huv.le)
  have hh := herr v hv (right_mem_Icc.mpr huv.le)
  rw [abs_of_nonpos (sub_nonpos.mpr hz.1)] at hl
  rw [abs_of_nonneg (sub_nonneg.mpr hz.2)] at hh
  rw [show F v - F u - f z * (v - u) =
    (F v - F z - (v - z) * f z) - (F u - F z - (u - z) * f z) by ring]
  refine (abs_sub _ _).trans_lt ((add_le_add hh hl).trans_lt ?_)
  nlinarith [mul_pos hε (sub_pos.mpr huv)]

abbrev DifferentiabilityGivesPointDependentChordControl := @p553_l07

theorem p553_l16_counterexample :
    ∃ (F : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ), IntervalPartition 0 1 n x ∧
      F 1 - F 0 ≠ ∑ i ∈ Finset.range n, (F (x i) - F (x (i + 1))) := by
  refine ⟨id, 1, fun i => i, ⟨by decide, by simp, by simp, ?_⟩, ?_⟩
  · intro i _
    dsimp only
    exact_mod_cast Nat.lt_succ_self i
  · norm_num

abbrev ReversingTheIncrementsChangesTheTelescopingSign := p553_l16_counterexample

theorem p553_l16_corrected (F f : ℝ → ℝ) (hp : IntervalPartition a b n x) (t : ℕ → ℝ) :
    F b - F a = TaggedSum f n x t +
      ∑ i ∈ Finset.range n, (F (x (i + 1)) - F (x i) - f (t i) * (x (i + 1) - x i)) := by
  rw [TaggedSum, p510_l19, ← Finset.sum_add_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (F (x (i + 1)) - F (x i)) := by
      rw [Finset.sum_range_sub (fun i => F (x i)), hp.2.2.1, hp.2.1]
    _ = _ := Finset.sum_congr rfl fun i _ => by ring

abbrev TaggedSumAndRemainderByForwardIncrements := @p553_l16_corrected

theorem p553_l31 (hp : IntervalPartition a b n x) (ht : TagsOn n x t)
    {δ : ℝ → ℝ} (hw : GaugeFine n x t δ)
    (h : ∀ z ∈ Icc a b, ChordErrorBelow F f a b ε z (δ z)) :
    |TaggedSum f n x t - (F b - F a)| < ε * (b - a) := by
  let R (i : ℕ) := F (x (i + 1)) - F (x i) - f (t i) * (x (i + 1) - x i)
  have he : TaggedSum f n x t - (F b - F a) = -(∑ i ∈ Finset.range n, R i) := by
    rw [p553_l16_corrected F f hp t]
    unfold R
    ring
  rw [he, abs_neg, ← sumWidths hp, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt
    (Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hp.1⟩ ?_)
  intro i hi
  have hi' := Finset.mem_range.mp hi
  exact h _ (cellSubset hp hi' (ht i hi')) _ (cellSubset hp hi' (leftTags hp i hi'))
    _ (cellSubset hp hi' (rightTags hp i hi')) (ht i hi') (hp.2.2.2 i hi') (hw i hi')

abbrev GaugeFineTotalErrorBelowToleranceTimesLength := @p553_l31

theorem p554_l37 (hab : a < b)
    (hF : ∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) :
    HasGaugeIntegral f a b (F b - F a) := by
  refine ⟨hab, fun ε hε => ?_⟩
  have hw := sub_pos.mpr hab
  choose! δ hδ h using fun z hz => p553_l07 (hF z hz) (div_pos hε hw)
  refine ⟨δ, hδ, fun n x t hp hm ht => ?_⟩
  exact (p553_l31 hp ht hm h).trans_eq (div_mul_cancel₀ ε hw.ne')

abbrev GaugeIntegralRecoversEveryDerivative := @p554_l37

theorem p554_l04 :
    ∃ (a b : ℝ) (F f : ℝ → ℝ), a < b ∧
      (∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) ∧
      (∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M) ∧
      HasGaugeIntegral f a b (F b - F a) ∧ ¬ RiemannIntegrable f a b := by
  obtain ⟨a, b, F, hab, hd, ⟨M, _, hm⟩, hn⟩ := p547_l43
  have h (z : ℝ) (hz : z ∈ Icc a b) := (hd z hz).hasDerivWithinAt
  exact ⟨a, b, F, derivWithin F (Icc a b), hab, h, ⟨M, hm⟩, p554_l37 hab h, hn⟩

abbrev GaugeIntegralStrictlyExtendsOrdinaryIntegrationEvenForDerivatives := p554_l04

theorem note_238 (hab : a < b) (h : ∀ ε : ℝ, 0 < ε → ∃ r > 0,
    ∀ z ∈ Icc a b, ChordErrorBelow F f a b ε z r) :
    HasRiemannIntegral f a b (F b - F a) := by
  refine ⟨hab, fun ε hε => ?_⟩
  have hw := sub_pos.mpr hab
  obtain ⟨r, hr, h⟩ := h _ (div_pos hε hw)
  refine ⟨r, hr, fun n x t hp hm ht => ?_⟩
  exact (p553_l31 (δ := fun _ => r) hp ht hm h).trans_eq (div_mul_cancel₀ ε hw.ne')

abbrev UniformChordControlWouldGiveOrdinaryIntegration := @note_238

theorem exercise_8_9_1 :
    ∃ (F f : ℝ → ℝ) (a b : ℝ), a < b ∧
      (∀ z ∈ Icc a b, HasDerivWithinAt F (f z) (Icc a b) z) ∧
      (∀ ε : ℝ, 0 < ε → ∀ z ∈ Icc a b, ∃ r > 0, ChordErrorBelow F f a b ε z r) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ r > 0, ∀ z ∈ Icc a b, ChordErrorBelow F f a b ε z r) := by
  obtain ⟨a, b, F, f, hab, hd, _, _, hn⟩ := p554_l04
  exact ⟨F, f, a, b, hab, hd, fun _ hε z hz => p553_l07 (hd z hz) hε,
    fun h => hn ⟨_, note_238 hab h⟩⟩

abbrev DerivativeChordRadiiNeedNotBeUniform := exercise_8_9_1

end Bruckner.ElementaryRealAnalysis.Chapter08
