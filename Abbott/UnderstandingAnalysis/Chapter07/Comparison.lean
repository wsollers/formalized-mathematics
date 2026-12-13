import Abbott.UnderstandingAnalysis.Chapter07.Enumeration
import Abbott.UnderstandingAnalysis.Chapter05.Epilogue

namespace Abbott.UnderstandingAnalysis.Chapter07
open Set Filter MeasureTheory
open scoped Topology
open Bruckner.ElementaryRealAnalysis.Chapter04 Bruckner.ElementaryRealAnalysis.Chapter08

variable {a b c d x y ε M : ℝ} {f g F G : ℝ → ℝ} {n m : ℕ} {p q t : ℕ → ℝ}

open Bruckner.ElementaryRealAnalysis.Chapter05 (RealCharacteristic)
open Bruckner.ElementaryRealAnalysis.Chapter06

theorem theorem_P224L035 (h : Chapter04.jump f x) : ¬ ∃ F : ℝ → ℝ, ∀ z, HasDerivAt F (f z) z := by
  obtain ⟨l,r,p,q,e⟩ := h
  rintro ⟨F,d⟩
  exact e (Chapter05.theorem_P178L023 d p q)
abbrev JumpObstruction := @theorem_P224L035

theorem theorem_P234L031 (h : a < b) (k : GloballyBoundedOn f (Icc a b))
    (s : (Chapter06.badSet f (Icc a b)).Finite) : RiemannIntegrable f a b :=
  corollary_8_19 h k s.countable
abbrev FiniteDiscontinuities := @theorem_P234L031

theorem theorem_P256L038 : volume (Icc (0:ℝ) 1 ∩ RationalPoints) = 0 ∧
    volume (Icc (0:ℝ) 1 \ RationalPoints) = 1 := by
  have k := exercise_7_6_3 (S := RationalPoints) (countable_range _)
  exact ⟨measure_mono_null inter_subset_right k,by rw [measure_sdiff_null k]; simp⟩
abbrev RationalAndIrrationalMeasures := @theorem_P256L038

theorem theorem_P256L052 {u : ℕ → ℝ} (h : range u = RationalPoints) :
    Tendsto (fun n => ∫ z in (0:ℝ)..1, enumerated u n z) atTop
      (𝓝 (∫ z in (0:ℝ)..1, RealCharacteristic RationalPoints z)) := by
  rw [theorem_P256L043]
  exact tendsto_const_nhds.congr fun i => (theorem_8_17_value ((theorem_P256L005 h).1 i)).2
abbrev LebesgueLimit := @theorem_P256L052

theorem theorem_P256L055 (h : HasRiemannIntegral f a b x) :
    IntervalIntegrable f volume a b ∧ x = ∫ z in a..b, f z := theorem_8_17_value h
abbrev LebesgueAgreement := @theorem_P256L055

end Abbott.UnderstandingAnalysis.Chapter07
