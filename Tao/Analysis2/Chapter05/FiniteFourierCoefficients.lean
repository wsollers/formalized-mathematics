import Tao.Analysis2.Chapter05.CharacterCoefficients
import Tao.Analysis2.Chapter05.PeriodicNormLaws

/-! Transfer the formulas in Corollary 5.3.6 to the extended
inner product and norm used for Fourier series. -/

namespace Tao.Analysis2.Chapter05

noncomputable section

open scoped ComplexConjugate

variable {g : ℝ → ℂ}

/-- The extension to general inputs agrees on continuous characters. -/
theorem extendedCharacterOrthonormal (n m : ℤ) :
    PeriodicInner (character n) (character m) = (if n = m then 1 else 0) ∧
    PeriodicNorm (character n) = 1 :=
  ⟨(periodicInnerExtension (characterFunction n) (characterFunction m)).trans (lemma_5_3_5 n m).1,
   (periodicNormExtension (characterFunction n)).trans (lemma_5_3_5 n m).2⟩

theorem innerFiniteSum {ι : Type*} (s : Finset ι) (F : ι → ℝ → ℂ)
    (hF : ∀ i ∈ s, ContinuousPeriodic (F i)) (hg : ContinuousPeriodic g) :
    PeriodicInner (∑ i ∈ s, F i) g = ∑ i ∈ s, PeriodicInner (F i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,periodicInnerBridge
      (show Continuous (0:ℝ → ℂ) from continuous_const) hg.2]
    simp
  | @insert a s ha ih =>
    have hu := hF a (Finset.mem_insert_self ..)
    have hv : ∀ i ∈ s, ContinuousPeriodic (F i) :=
      fun i hi => hF i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha,Finset.sum_insert ha,
      innerSumLeft hu (periodicFiniteSum s F hv) hg,ih hv]

theorem innerTrigSum (N : ℕ) (c : ℤ → ℂ) (hg : ContinuousPeriodic g) :
    PeriodicInner (trigSum N c) g =
      ∑ n ∈ frequencyBand N, c n * PeriodicInner (character n) g := by
  unfold trigSum
  rw [innerFiniteSum (frequencyBand N) (fun n => characterTerm (c n) n)
    (fun n _ => scalePeriodic (c n) (p113_l29 n)) hg]
  exact Finset.sum_congr rfl fun n _ => innerScaleLeft (p113_l29 n) hg (c n)

theorem extendedTrigCoefficient (N : ℕ) (c : ℤ → ℂ) (n : ℤ) :
    PeriodicInner (trigSum N c) (character n) = truncated N c n :=
  (periodicInnerExtension (trigSumFunction N c) (characterFunction n)).trans
    (corollary_5_3_6_coeff N c n)

theorem extendedTrigNormSquared (N : ℕ) (c : ℤ → ℂ) :
    PeriodicNorm (trigSum N c) ^ 2 = ∑ n ∈ frequencyBand N, ‖c n‖ ^ 2 := by
  exact (congrArg (· ^ 2) (periodicNormExtension (trigSumFunction N c))).trans
    (corollary_5_3_6_norm N c)

end

end Tao.Analysis2.Chapter05
