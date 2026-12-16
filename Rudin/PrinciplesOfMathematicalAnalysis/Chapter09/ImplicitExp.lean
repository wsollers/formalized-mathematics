import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Five
import Mathlib.Analysis.Calculus.LineDeriv.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "P" => ℝ × ℝ
local notation "T" => ℝ × ℝ × ℝ

def exercise_9_23_function (p : T) := p.1^2*p.2.1 + Real.exp p.1 + p.2.2
noncomputable abbrev ImplicitExponential := @exercise_9_23_function
local notation "F" => exercise_9_23_function

theorem exercise_9_23_derivative :
    HasFDerivAt F (((ContinuousLinearEquiv.refl ℝ ℝ) : ℝ →L[ℝ] ℝ).coprod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (0,1,-1) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (x := ((0,1,-1):T))
  have d := ((((h.fst.mul h.fst).mul h.snd.fst).add h.fst.exp).add h.snd.snd)
  convert! d using 1
  · funext p
    simp [exercise_9_23_function,sq]
  apply ContinuousLinearMap.ext
  intro p
  simp [ContinuousLinearMap.coprod]
noncomputable abbrev ImplicitExponentialDifferential := @exercise_9_23_derivative

theorem exercise_9_23 :
    F (0,1,-1) = 0 ∧ HasLineDerivAt ℝ F 1 (0,1,-1) (1,0,0) ∧
    ∃ (W : Set P) (g : P → ℝ), IsOpen W ∧ (1,-1) ∈ W ∧ ContDiffOn ℝ 1 g W ∧
      g (1,-1) = 0 ∧ (∀ y ∈ W, F (g y,y) = 0) ∧
      HasLineDerivAt ℝ g 0 (1,-1) (1,0) ∧ HasLineDerivAt ℝ g (-1) (1,-1) (0,1) := by
  have C : ContDiffOn ℝ 1 F univ := by unfold exercise_9_23_function; fun_prop
  have z : F (0,1,-1) = 0 := by norm_num [exercise_9_23_function]
  obtain ⟨U,W,g,_,_,_,o,h,c,e,M,D⟩ := theorem_9_28 isOpen_univ (mem_univ _) C z
    exercise_9_23_derivative
  refine ⟨z,?_,W,g,o,h,c,e,fun y hy => ((M y hy _).mpr rfl).2,?_,?_⟩
  · simpa [ContinuousLinearMap.coprod] using exercise_9_23_derivative.hasLineDerivAt (1,0,0)
  · simpa using D.hasLineDerivAt (1,0)
  simpa using D.hasLineDerivAt (0,1)
noncomputable abbrev ExponentialImplicitGraph := @exercise_9_23

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
