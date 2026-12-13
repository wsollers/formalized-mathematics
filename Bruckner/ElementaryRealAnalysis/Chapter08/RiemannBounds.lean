import Bruckner.ElementaryRealAnalysis.Chapter08.TaggedSums
import Bruckner.ElementaryRealAnalysis.Chapter06.OscillationCore
import Mathlib.Data.Finset.Max

/-! §§8.2.1 and 8.6. One fixed fine partition suffices: moving one tag
controls the function on its entire cell, including both endpoints. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter08

open Chapter04 Set
open scoped ENNReal

variable {a b I : ℝ} {f : ℝ → ℝ} {n : ℕ} {x : ℕ → ℝ}

private theorem moveTag (f : ℝ → ℝ) (x : ℕ → ℝ) {i : ℕ} (hi : i < n) (z : ℝ) :
    TaggedSum f n x (Function.update x i z) - TaggedSum f n x x =
      (x (i + 1) - x i) * (f z - f (x i)) := by
  simp only [TaggedSum, p510_l19]
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [Function.update_self, mul_sub]
  · intro j _ hji
    rw [Function.update_of_ne hji, sub_self]
  · intro h
    exact (h (Finset.mem_range.mpr hi)).elim

theorem p534_l04 (h : HasRiemannIntegral f a b I) :
    ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M := by
  obtain ⟨δ, hδ, hclose⟩ := h.2 1 zero_lt_one
  obtain ⟨n, x, hp, hm⟩ := Chapter05.p344_l24 h.1 hδ
  let B (i : ℕ) := 2 / (x (i + 1) - x i) + |f (x i)|
  have hn : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hp.1⟩
  obtain ⟨k, _, hmax⟩ := (Finset.range n).exists_max_image B hn
  refine ⟨B k, fun z hz => ?_⟩
  rw [(p268_l06 hp).1] at hz
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
  let t := Function.update x i z
  have ht : TagsOn n x t := by
    intro j hj
    by_cases he : j = i
    · subst j
      simpa [t] using hzi
    · rw [show t j = x j from Function.update_of_ne he _ _]
      exact leftTags hp j hj
  have hw := sub_pos.mpr (hp.2.2.2 i hi)
  have hd : |TaggedSum f n x t - TaggedSum f n x x| < 2 := by
    have h₁ := hclose n x t hp hm ht
    have h₂ := hclose n x x hp hm (leftTags hp)
    rw [abs_sub_comm] at h₂
    linarith [abs_sub_le (TaggedSum f n x t) I (TaggedSum f n x x)]
  unfold t at hd
  rw [moveTag f x hi, abs_mul, abs_of_pos hw, mul_comm] at hd
  have hdiff := (lt_div_iff₀ hw).mpr hd
  apply le_trans _ (hmax i (Finset.mem_range.mpr hi))
  calc
    |f z| = |f z - f (x i) + f (x i)| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add hdiff.le le_rfl)

abbrev EveryRiemannIntegrableFunctionIsBounded := @p534_l04

theorem exercise_8_2_14 (hu : ¬ ∃ M : ℝ, ∀ z ∈ Icc a b, |f z| ≤ M) :
    ¬ RiemannIntegrable f a b :=
  fun ⟨_, h⟩ => hu (p534_l04 h)

abbrev UnboundedFunctionsFailTheFirstMethod := @exercise_8_2_14

noncomputable def p537_l04 (f : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ≥0∞ :=
  ∑ i ∈ Finset.range n, ENNReal.ofReal (x (i + 1) - x i) *
    Chapter06.OscillationOn f (Icc (x i) (x (i + 1)))

noncomputable abbrev OscillationSum := p537_l04

end Bruckner.ElementaryRealAnalysis.Chapter08
