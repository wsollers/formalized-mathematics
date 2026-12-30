import Wilansky.TopologyForAnalysis.Chapter07.PowerThresholds
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Chapter04 Chapter07 Chapter10

theorem p372_l73 :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧ CountablyCompactSpace X ∧
      Pseudocompact X ∧ ¬ Pseudocompact (X × X) ∧
      ∃ f : C(X × X,ℝ), ∀ r : ℝ, ∃ x, r < f x := by
  obtain ⟨X,t,separated,compact,fails⟩ := squareWitness
  exact ⟨X,t,separated,compact,problem_7_1_114,fails,p212_l45 fails⟩
abbrev CountablyCompactTychonoffSquareNotPseudocompact := p372_l73

-- Take the same space in all three slots, so the square tests every pair.
theorem p372_l88 :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      Pseudocompact (X × X) ∧ ¬ Pseudocompact (X × X × X) ∧
      ∃ f : C(X × X × X,ℝ), ∀ r : ℝ, ∃ x, r < f x := by
  obtain ⟨X,t,separated,_,powers,fails⟩ := JointLimits.threshold.{0} (Fin 3)
  haveI : CountablyCompactSpace (Fin 2 → X) := (powers (Fin 2)).mpr (by
    rintro ⟨e⟩
    exact (by decide : ¬ Fintype.card (Fin 3) ≤ Fintype.card (Fin 2))
      (Fintype.card_le_of_embedding e))
  let pair : (Fin 2 → X) ≃ₜ X × X := Homeomorph.finTwoArrow
  have bounded := problem_4_2_104 problem_7_1_114 pair.continuous pair.surjective
  let tuple : X × X × X → Fin 3 → X := fun p => ![p.1,p.2.1,p.2.2]
  have regular : Continuous tuple := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_fst
    · exact continuous_snd.fst
    · exact continuous_snd.snd
  have onto : Function.Surjective tuple := by
    intro x
    refine ⟨(x 0,x 1,x 2),?_⟩
    funext i
    fin_cases i <;> rfl
  have unbounded : ¬ Pseudocompact (X × X × X) :=
    fun h => fails (problem_4_2_104 h regular onto)
  exact ⟨X,t,separated,bounded,unbounded,p212_l45 unbounded⟩
abbrev PseudocompactPairsDoNotControlTriples := p372_l88

theorem p372_l93 :
    ∃ (X : Type) (_ : TopologicalSpace X), T35Space X ∧
      (∀ n : ℕ, Pseudocompact (Fin n → X)) ∧ ¬ Pseudocompact (ℕ → X) ∧
      ∃ f : C((ℕ → X),ℝ), ∀ r : ℝ, ∃ x, r < f x := by
  obtain ⟨X,t,separated,_,powers,fails⟩ := JointLimits.threshold.{0} ℕ
  refine ⟨X,t,separated,fun n => ?_,fails,p212_l45 fails⟩
  haveI : CountablyCompactSpace (Fin n → X) := (powers (Fin n)).mpr
    (fun ⟨e⟩ => not_injective_infinite_finite e e.injective)
  exact problem_7_1_114
abbrev PseudocompactFinitePowersDoNotControlCountablePower := p372_l93

end Wilansky.TopologyForAnalysis.Appendix
