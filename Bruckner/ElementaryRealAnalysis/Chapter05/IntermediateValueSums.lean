import Bruckner.ElementaryRealAnalysis.Chapter05.DigitIVP
import Bruckner.ElementaryRealAnalysis.Chapter05.UniformCoreRiemann

/-! §5.4.1, PDF 329. These two forward references concern ordinary
Riemann sums. Neither argument identifies an integral with a gauge limit. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter05

open Chapter04 Set Filter BoxIntegral
open scoped Topology

theorem p329_l10_integral {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) :
    let I : Box (Fin 1) := ⟨fun _ => a, fun _ => b, fun _ => hab⟩
    ∃ y : ℝ, Tendsto (fun π : TaggedPrepartition I =>
      ∑ J ∈ π.boxes, (J.upper 0 - J.lower 0) * f (π.tag J 0))
      (IntegrationParams.Riemann.toFilteriUnion I ⊤) (𝓝 y) := by
  exact (p345_l11 hab hf).2

abbrev ContinuityGivesOrdinaryRiemannIntegrability := @p329_l10_integral

private theorem constantLevelTags {n : ℕ} {x : ℕ → ℝ}
    (hp : IntervalPartition (1 / 4) (3 / 4) n x) {v : ℝ} (hv : v ∈ Icc 0 9) :
    ∃ t : ℕ → ℝ, (∀ i < n, t i ∈ Icc (x i) (x (i + 1))) ∧
      ∑ i ∈ Finset.range n, (x (i + 1) - x i) * DigitMeanUpperLimit (t i) = v / 2 := by
  have h (i : ℕ) (hi : i < n) :
      ∃ y ∈ Ioo (x i) (x (i + 1)), DigitMeanUpperLimit y = v := by
    have hs : Ioo (x i) (x (i + 1)) ⊆ Ioo (0 : ℝ) 1 := by
      intro y hy
      have hy' : y ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
        rw [(p268_l06 hp).1]
        exact mem_iUnion₂.mpr ⟨i, hi, Ioo_subset_Icc_self hy⟩
      exact ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    change v ∈ DigitMeanUpperLimit '' Ioo (x i) (x (i + 1))
    rwa [exercise_5_4_6_d_corrected (hp.2.2.2 i hi) hs]
  choose! t ht he using h
  refine ⟨t, fun i hi => Ioo_subset_Icc_self (ht i hi), ?_⟩
  calc
    _ = ∑ i ∈ Finset.range n, (x (i + 1) - x i) * v := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i (Finset.mem_range.mp hi)]
    _ = v / 2 := by
      rw [← Finset.sum_mul, Finset.sum_range_sub x, hp.2.2.1, hp.2.1]
      ring

theorem p329_l11_integral :
    IntermediateValueOn DigitMeanUpperLimit (Icc (1 / 4) (3 / 4)) ∧
    ¬ ∃ y : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ (n : ℕ) (x t : ℕ → ℝ), IntervalPartition (1 / 4) (3 / 4) n x →
        (∀ i < n, x (i + 1) - x i < δ) → (∀ i < n, t i ∈ Icc (x i) (x (i + 1))) →
        |(∑ i ∈ Finset.range n, (x (i + 1) - x i) * DigitMeanUpperLimit (t i)) - y| < ε := by
  have hs : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 :=
    Icc_subset_Ioo (by norm_num) (by norm_num)
  refine ⟨fun a ha b hb => exercise_5_4_6_d_ivp a (hs ha) b (hs hb), ?_⟩
  rintro ⟨y, hy⟩
  obtain ⟨δ, hδ, h⟩ := hy (1 / 4) (by norm_num)
  obtain ⟨n, x, hp, hm⟩ := p344_l24 (by norm_num : (1 / 4 : ℝ) < 3 / 4) hδ
  obtain ⟨t, ht, he⟩ := constantLevelTags hp (v := 0) (by norm_num [mem_Icc])
  obtain ⟨u, hu, he'⟩ := constantLevelTags hp (v := 1) (by norm_num [mem_Icc])
  have h₀ := h n x t hp hm ht
  have h₁ := h n x u hp hm hu
  rw [he, abs_lt] at h₀
  rw [he', abs_lt] at h₁
  linarith

abbrev IntermediateValuesDoNotEnsureRiemannIntegrability := p329_l11_integral

end Bruckner.ElementaryRealAnalysis.Chapter05
