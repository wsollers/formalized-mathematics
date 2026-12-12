import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.ExercisesNewton
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter02.PerfectSets
namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
open Filter Topology Real
set_option autoImplicit false
noncomputable def exercise_3_19_value (a : ℕ → ℝ) : ℝ := ∑' n,a n/(3:ℝ)^(n+1)
noncomputable abbrev ValueOfZeroTwoTernarySeries := @exercise_3_19_value

theorem helper_ternary_digits (a : ℕ → ℝ) (ha : ∀ n,a n=0 ∨ a n=2) :
    ∃ d : ℕ → Fin 3, (∀ n,d n ≠ 1) ∧ (∀ n,(d n:ℝ)=a n) := by
  classical
  let d : ℕ → Fin 3 := fun n => if a n=0 then 0 else 2
  refine ⟨d,?_,?_⟩
  · intro n; dsimp [d]; split <;> decide
  · intro n
    rcases ha n with h | h <;> simp [d,h]
abbrev ZeroTwoRealDigitsHaveFiniteTernaryEncoding := @helper_ternary_digits

theorem exercise_3_19_summable (a : ℕ → ℝ) (ha : ∀ n,a n=0 ∨ a n=2) :
    Summable (fun n => a n/(3:ℝ)^(n+1)) ∧
    definition_3_21 (fun n => a n/(3:ℝ)^(n+1)) (exercise_3_19_value a) := by
  obtain ⟨d,_,hd⟩ := helper_ternary_digits a ha
  have he : ofDigitsTerm d = (fun n => a n/(3:ℝ)^(n+1)) := by
    funext n
    simp only [ofDigitsTerm,hd,div_eq_mul_inv,Nat.cast_ofNat]
  have hs : Summable (fun n => a n/(3:ℝ)^(n+1)) := he ▸ summable_ofDigitsTerm
  exact ⟨hs,(helper_series_limit_iff _ _).mpr hs.hasSum.tendsto_sum_nat⟩
abbrev ZeroTwoTernarySeriesConvergesToItsValue := @exercise_3_19_summable

theorem exercise_3_19 :
    {x : ℝ | ∃ a : ℕ → ℝ,(∀ n,a n=0 ∨ a n=2) ∧ exercise_3_19_value a=x} = Chapter02.definition_2_44 := by
  rw [Chapter02.helper_cantor_eq,cantorSet_eq_zero_two_ofDigits]
  ext x
  constructor
  · rintro ⟨a,ha,rfl⟩
    obtain ⟨d,hd,hda⟩ := helper_ternary_digits a ha
    refine ⟨d,hd,?_⟩
    unfold ofDigits exercise_3_19_value
    apply tsum_congr
    intro n
    simp only [ofDigitsTerm,hda,div_eq_mul_inv,Nat.cast_ofNat]
  · rintro ⟨d,hd,rfl⟩
    refine ⟨fun n => (d n:ℝ),?_,?_⟩
    · intro n
      have hn := hd n
      have hv := (d n).isLt
      have hvne : (d n).val ≠ 1 := by intro h;apply hn;exact Fin.ext h
      have h : (d n).val=0 ∨ (d n).val=2 := by omega
      rcases h with h | h <;> simp [h]
    · unfold ofDigits exercise_3_19_value
      apply tsum_congr
      intro n
      simp only [ofDigitsTerm,div_eq_mul_inv,Nat.cast_ofNat]
abbrev CantorSetIsExactlyTheSetOfZeroTwoTernarySeries := @exercise_3_19
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter03
