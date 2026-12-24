import Tao.Analysis2.Chapter02.UniformContinuity
import Tao.Analysis2.Chapter03.ContinuousIntervalArea

/-! §3.8. Continuous compactly supported functions and their integrals (PDF 72–73, 77). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set
open scoped Classical

variable {a b c d t u ε δ : ℝ} {f : ℝ → ℝ}

def definition_3_8_4_support (a b : ℝ) (f : ℝ → ℝ) := ∀ x, x ∉ Icc a b → f x = 0
abbrev SupportedOn := definition_3_8_4_support

def definition_3_8_4 (f : ℝ → ℝ) := ∃ a b, SupportedOn a b f
abbrev CompactlySupported := definition_3_8_4

def definition_3_8_4_integral (f : ℝ → ℝ) (t : ℝ) :=
  Continuous f ∧ ∃ a b, SupportedOn a b f ∧ ClosedIntervalArea f a b t

abbrev CompactArea := definition_3_8_4_integral

theorem supportEnlargement (h : SupportedOn a b f) (s : Icc a b ⊆ Icc c d) :
    SupportedOn c d f := fun x hx => h x (fun hm => hx (s hm))

theorem p072_l45 (h : SupportedOn 3 4 f) : SupportedOn 2 5 f :=
  supportEnlargement h (Icc_subset_Icc (by norm_num) (by norm_num))

abbrev EnlargeSupportInterval := @p072_l45

/-- Zero extension adds two exterior cells of area zero. -/
lemma StepArea.extendByZero {g : ℝ → ℝ} (area : StepArea g a b t)
    (left : c ≤ a) (right : b ≤ d) : StepArea ((Icc a b).indicator g) c d t := by
  have before : StepArea ((Icc a b).indicator g) c a (0 * (a-c)) :=
    .constant left fun _ hx => indicator_of_notMem (fun h => hx.2.not_ge h.1) _
  have middle : StepArea ((Icc a b).indicator g) a b t :=
    area.congrOpen fun _ hx => (indicator_of_mem (show _ ∈ Icc a b from ⟨hx.1.le, hx.2.le⟩) g).symm
  have after : StepArea ((Icc a b).indicator g) b d (0 * (d-b)) :=
    .constant right fun _ hx => indicator_of_notMem (fun h => hx.1.not_ge h.2) _
  simpa using (before.join middle).join after

private lemma compareSupportedAreas (h : SupportedOn a b f) (k : SupportedOn c d f)
    (first : RiemannArea f a b t) (second : RiemannArea f c d u) : t ≤ u := by
  apply first.lower.2
  rintro s ⟨g, lower, below⟩
  apply second.upper.2
  rintro r ⟨j, upper, above⟩
  have small := lower.extendByZero (min_le_left a c) (le_max_left b d)
  have large := upper.extendByZero (min_le_right a c) (le_max_right b d)
  apply small.mono large
  intro x _
  apply le_trans (b := f x)
  · by_cases inside : x ∈ Icc a b
    · rw [indicator_of_mem inside]
      exact below x inside
    · rw [indicator_of_notMem inside, h x inside]
  · by_cases inside : x ∈ Icc c d
    · rw [indicator_of_mem inside]
      exact above x inside
    · rw [indicator_of_notMem inside, k x inside]

private lemma zeroOnEmptySupport (h : SupportedOn a b f) (empty : ¬ a ≤ b)
    (area : ClosedIntervalArea f c d t) : t = 0 := by
  have vanishes : f = fun _ => 0 :=
    funext fun x => h x fun hx => empty (hx.1.trans hx.2)
  by_cases ordered : c ≤ d
  · simp only [ClosedIntervalArea, if_pos ordered, vanishes] at area
    exact area.lower.unique (RiemannArea.zero ordered).lower
  · simpa only [ClosedIntervalArea, if_neg ordered] using area

lemma supportedAreaUnique (h : SupportedOn a b f) (k : SupportedOn c d f)
    (first : ClosedIntervalArea f a b t) (second : ClosedIntervalArea f c d u) : t = u := by
  by_cases left : a ≤ b
  · by_cases right : c ≤ d
    · simp only [ClosedIntervalArea, if_pos left, if_pos right] at first second
      exact le_antisymm (compareSupportedAreas h k first second)
        (compareSupportedAreas k h second first)
    · exact (zeroOnEmptySupport k right first).trans (zeroOnEmptySupport k right second).symm
  · exact (zeroOnEmptySupport h left first).trans (zeroOnEmptySupport h left second).symm

theorem lemma_3_8_5 (hf : Continuous f) (h : SupportedOn a b f) (k : SupportedOn c d f) :
    ∃ t, ClosedIntervalArea f a b t ∧ ClosedIntervalArea f c d t := by
  obtain ⟨t, ht⟩ := continuousIntervalArea (hf.continuousOn (s := Icc a b))
  obtain ⟨u, hu⟩ := continuousIntervalArea (hf.continuousOn (s := Icc c d))
  exact ⟨t, ht, (supportedAreaUnique h k ht hu).symm ▸ hu⟩

abbrev CompactIntegralIndependent := @lemma_3_8_5
abbrev exercise_3_8_1 := @lemma_3_8_5
abbrev VerifyCompactIntegralIndependent := @exercise_3_8_1

theorem compactAreaOn (hf : Continuous f) (h : SupportedOn a b f) :
    CompactArea f t ↔ ClosedIntervalArea f a b t := by
  refine ⟨?_, fun ht => ⟨hf, a, b, h, ht⟩⟩
  rintro ⟨_, c, d, k, ht⟩
  obtain ⟨u, hu⟩ := continuousIntervalArea (hf.continuousOn (s := Icc a b))
  exact supportedAreaUnique h k hu ht ▸ hu

end
end Tao.Analysis2.Chapter03
