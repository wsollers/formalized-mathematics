import Bruckner.ElementaryRealAnalysis.Chapter08.ContinuousIntegral
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannBounds
import Bruckner.ElementaryRealAnalysis.Chapter08.RiemannSufficiencyCover

/-! §8.6.3, PDF 541:10–542:24. First bound the oscillation sum without
using an integral. Then identify the common limit of all tagged sums.
The latter step does not require the function to be Borel measurable. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Set Chapter04 MeasureTheory
open Chapter06 (IsNullSet OscillationOn)
open scoped ENNReal

variable {a b ε M : ℝ} {f : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}

private theorem cellOscillationBound (hb : ∀ z ∈ Icc a b, |f z| ≤ M)
    (hp : IntervalPartition a b n x) {i : ℕ} (hi : i < n) :
    OscillationOn f (Icc (x i) (x (i + 1))) ≤ ENNReal.ofReal (2 * M) := by
  apply Metric.ediam_image_le_iff.mpr
  intro u hu v hv
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hb u (cellSubset hp hi hu))
    (hb v (cellSubset hp hi hv)))

theorem p542_l08 (hab : a < b) (hb : ∀ z ∈ Icc a b, |f z| ≤ M) (hε : 0 < ε)
    (hp : IntervalPartition a b n x) {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    (hlen : (∑ i ∈ S, (x (i + 1) - x i)) < ε / (4 * M + 1))
    (hsmall : ∀ i < n, i ∉ S → OscillationOn f (Icc (x i) (x (i + 1))) <
      ENNReal.ofReal (ε / (2 * (b - a)))) :
    (∑ i ∈ S, (OscillationOn f (Icc (x i) (x (i + 1)))).toReal * (x (i + 1) - x i)) ≤
        2 * M * (ε / (4 * M + 1)) ∧
      2 * M * (ε / (4 * M + 1)) < ε / 2 ∧
      (∑ i ∈ Finset.range n \ S,
        (OscillationOn f (Icc (x i) (x (i + 1)))).toReal * (x (i + 1) - x i)) ≤ ε / 2 := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb a (left_mem_Icc.mpr hab.le))
  have h2M : 0 ≤ 2 * M := by positivity
  have hw (i : ℕ) (hi : i ∈ Finset.range n) : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp hi)).le
  have hba := sub_pos.mpr hab
  let η := ε / (2 * (b - a))
  have hη : 0 < η := div_pos hε (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hlen.le h2M)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right ?_ (hw i (hS hi))
    exact ENNReal.toReal_le_of_le_ofReal h2M
      (cellOscillationBound hb hp (Finset.mem_range.mp (hS hi)))
  · rw [← mul_div_assoc, div_lt_iff₀ (show 0 < 4 * M + 1 by positivity)]
    nlinarith only [hε]
  · calc
      _ ≤ ∑ i ∈ Finset.range n \ S, η * (x (i + 1) - x i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨hi', hiS⟩ := Finset.mem_sdiff.mp hi
        exact mul_le_mul_of_nonneg_right
          (ENNReal.toReal_lt_of_lt_ofReal (hsmall i (Finset.mem_range.mp hi') hiS)).le (hw i hi')
      _ ≤ ∑ i ∈ Finset.range n, η * (x (i + 1) - x i) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun i hi _ => mul_nonneg hη.le (hw i hi))
      _ = ε / 2 := by
        rw [← Finset.mul_sum, sumWidths hp, show η = ε / 2 / (b - a) from (div_div ε 2 (b - a)).symm,
          div_mul_cancel₀ _ hba.ne']

abbrev ExceptionalAndRegularOscillationContributions := @p542_l08

theorem p542_l18 (hab : a < b) (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x → MeshBelow n x δ →
      (∑ i ∈ Finset.range n,
        (OscillationOn f (Icc (x i) (x (i + 1)))).toReal * (x (i + 1) - x i)) < ε := by
  obtain ⟨M, hM⟩ := hb
  have hM₀ := (abs_nonneg _).trans (hM a (left_mem_Icc.mpr hab.le))
  have hw := sub_pos.mpr hab
  obtain ⟨δ, hδ, h⟩ := p541_l29 (show 0 < ε / (2 * (b - a)) by positivity)
    (show 0 < ε / (4 * M + 1) by positivity) hn
  refine ⟨δ, hδ, ?_⟩
  intro n x hp hm
  obtain ⟨S, hS, _, hlen, hgood⟩ := h n x hp hm
  obtain ⟨h₁, h₂, h₃⟩ := p542_l08 hab hM hε hp hS hlen
    (fun i hi hiS => (hgood i hi hiS).2)
  rw [← Finset.sum_sdiff hS]
  exact (add_lt_add_of_le_of_lt h₃ (h₁.trans_lt h₂)).trans_eq (add_halves ε)

abbrev EveryFinePartitionHasSmallOscillationSum := @p542_l18

theorem bounded_ae_fine (hab : a < b) (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x → MeshBelow n x δ →
      OscillationSum f n x < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := p542_l18 hab hb hn hε
  refine ⟨δ, hδ, ?_⟩
  intro n x hp hm
  obtain ⟨M, hM⟩ := hb
  refine lt_of_eq_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (h n x hp hm))
  have hw (i : ℕ) (hi : i ∈ Finset.range n) : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hp.2.2.2 i (Finset.mem_range.mp hi)).le
  rw [OscillationSum, p537_l04,
    ENNReal.ofReal_sum_of_nonneg
      (f := fun i => (OscillationOn f (Icc (x i) (x (i + 1)))).toReal * (x (i + 1) - x i))
      (fun i hi => mul_nonneg ENNReal.toReal_nonneg (hw i hi))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (cellOscillationBound hM hp (Finset.mem_range.mp hi))
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin, mul_comm]

theorem p541_l12 (hab : a < b) (hb : ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) (hε : 0 < ε) :
    ∃ (n : ℕ) (x : ℕ → ℝ), IntervalPartition a b n x ∧
      OscillationSum f n x < ENNReal.ofReal ε := by
  obtain ⟨δ, hδ, h⟩ := bounded_ae_fine hab hb hn hε
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 hab hδ
  exact ⟨n, x, hp, h n x hp hm⟩

abbrev ExistenceOfAPartitionWithSmallOscillationSum := @p541_l12

private theorem integrableOffNullDiscontinuities (hb : ∀ z ∈ Icc a b, |f z| ≤ M)
    (hn : IsNullSet {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}) :
    IntegrableOn f (Icc a b) volume := by
  let E := {z ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) z}
  let G := Icc a b \ toMeasurable volume E
  have hnull : volume (toMeasurable volume E) = 0 :=
    (measure_toMeasurable E).trans ((Chapter06.definition_6_30_iff _).mp hn)
  have hG : MeasurableSet G := measurableSet_Icc.diff (measurableSet_toMeasurable _ _)
  have hc : ContinuousOn f G := by
    intro z hz
    have h : ContinuousWithinAt f (Icc a b) z := by
      by_contra hd
      exact hz.2 (subset_toMeasurable volume E ⟨hz.1, hd⟩)
    exact h.mono sdiff_subset
  have hi : IntegrableOn f G volume := by
    refine IntegrableOn.of_bound (measure_lt_top_mono sdiff_subset measure_Icc_lt_top)
      (hc.aestronglyMeasurable hG) M ?_
    exact (ae_restrict_mem hG).mono fun z hz => by
      rw [Real.norm_eq_abs]
      exact hb z hz.1
  exact hi.congr_set_ae (sdiff_null_ae_eq_self hnull).symm

/-- Sufficiency with the value identified: compare each tagged rectangle
with its integral using the actual oscillation on that closed cell. -/
theorem bounded_ae_hasRiemannIntegral (hab : a < b)
    (hb : ∃ M : ℝ, ∀ x ∈ Icc a b, |f x| ≤ M)
    (hn : IsNullSet {x ∈ Icc a b | ¬ ContinuousWithinAt f (Icc a b) x}) :
    IntervalIntegrable f volume a b ∧ HasRiemannIntegral f a b (∫ x in a..b, f x) := by
  obtain ⟨M, hM⟩ := hb
  have hi := integrableOffNullDiscontinuities hM hn
  refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hi, hab, ?_⟩
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := p542_l18 hab ⟨M, hM⟩ hn hε
  refine ⟨δ, hδ, ?_⟩
  intro n x t hp hm ht
  have hi' (i : ℕ) (hi₀ : i < n) : IntervalIntegrable f volume (x i) (x (i + 1)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (hp.2.2.2 i hi₀).le).mpr
      (hi.mono_set (cellSubset hp hi₀))
  refine lt_of_le_of_lt (taggedIntegralError hp hi'
    (K := fun i => (OscillationOn f (Icc (x i) (x (i + 1)))).toReal) ?_) (h n x hp hm)
  intro i hi₀ z hz
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cellOscillationBound hM hp hi₀)
  rw [← Real.dist_eq, ← edist_le_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hfin]
  exact Chapter06.OscillationBounds.pair_le f (ht i hi₀) hz

abbrev BoundedAlmostEverywhereContinuousIntegralAsTaggedLimit := @bounded_ae_hasRiemannIntegral

end Bruckner.ElementaryRealAnalysis.Chapter08
