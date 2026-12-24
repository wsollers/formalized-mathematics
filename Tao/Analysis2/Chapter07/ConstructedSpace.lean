import Tao.Analysis2.Chapter07.LebesgueMeasure
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Package the constructed σ-algebra locally. On its members,
integration of indicators uses exactly the box-cover measure. -/

namespace Tao.Analysis2.Chapter07

noncomputable section
open Set MeasureTheory
open scoped ENNReal

abbrev constructedSpace (n : ℕ) : MeasurableSpace (Coordinates n) where
  MeasurableSet' := Lebesgue
  measurableSet_empty := p171_l33.1
  measurableSet_compl := fun _ h => lemma_7_4_4_a h
  measurableSet_iUnion := fun _ h => (lemma_7_4_9 h).1

attribute [local instance high] constructedSpace

def constructedVolume (n : ℕ) : Measure (Coordinates n) :=
  Measure.ofMeasurable (fun E _ => outer E) lemma_7_2_5_v
    (fun _ hm hd => (lemma_7_4_8 hm hd).2)

theorem constructedVolume_eq {n : ℕ} {E : Set (Coordinates n)} (h : Lebesgue E) :
    constructedVolume n E = outer E := by
  unfold constructedVolume
  rw [Measure.ofMeasurable_apply _ (show MeasurableSet E from h)]

theorem coverMultiplicity {n : ℕ} [NeZero n] {J : Type} [Countable J]
    (U : J → BoxData n) (w : J → ℝ≥0∞) {A : Set (Coordinates n)} {c : ℝ≥0∞}
    (h : ∀ x ∈ A, c ≤ ∑' j, (inside (U j)).indicator (fun _ => w j) x) :
    outer A * c ≤ ∑' j, cost (U j) * w j := by
  let μ := constructedVolume n
  let f (j : J) := (inside (U j)).indicator fun _ => w j
  let S := {x | c ≤ ∑' j, f j x}
  have hU (j) : MeasurableSet (inside (U j)) := (lemma_7_4_4_e _).1
  have hf (j) : Measurable (f j) := measurable_const.indicator (hU j)
  have hS : MeasurableSet S := measurableSet_le measurable_const (Measurable.tsum hf)
  have hs : A ⊆ S := fun x hx => h x hx
  have he : μ S = outer S := constructedVolume_eq hS
  calc
    outer A * c ≤ outer S * c := mul_le_mul_left (lemma_7_2_5_vii hs) _
    _ = ∫⁻ x, S.indicator (fun _ => c) x ∂μ := by
      rw [lintegral_indicator_const hS,he,mul_comm]
    _ ≤ ∫⁻ x, ∑' j, f j x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx]
        exact hx
      · rw [indicator_of_notMem hx]
        exact bot_le
    _ = ∑' j, cost (U j) * w j := by
      rw [lintegral_tsum (fun j => (hf j).aemeasurable)]
      apply tsum_congr
      intro j
      have hj : μ (inside (U j)) = cost (U j) :=
        (constructedVolume_eq (hU j)).trans (corollary_7_2_7 _)
      unfold f
      rw [lintegral_indicator_const (hU j),hj,mul_comm]

end

end Tao.Analysis2.Chapter07
