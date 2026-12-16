import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Implicit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

local notation "P" => ℝ × ℝ
local notation "T" => ℝ × ℝ × ℝ
local notation "Z" => (ℝ × ℝ) × (ℝ × ℝ × ℝ)

def example_9_29_system (z : Z) : P :=
  (2 * Real.exp z.1.1 + z.1.2 * z.2.1 - 4 * z.2.2.1 + 3,
   z.1.2 * Real.cos z.1.1 - 6 * z.1.1 + 2 * z.2.1 - z.2.2.2)
noncomputable abbrev RudinFiveSystem := @example_9_29_system

def example_9_29_first : P ≃L[ℝ] P where
  toFun x := (2*x.1 + 3*x.2, -6*x.1 + x.2)
  invFun x := ((x.1 - 3*x.2)/20, (6*x.1 + 2*x.2)/20)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring
  left_inv := by intro x; ext <;> simp <;> ring
  right_inv := by intro x; ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop
noncomputable abbrev FirstBlockInverse := @example_9_29_first

def example_9_29_second : T →L[ℝ] P where
  toFun x := (x.1 - 4*x.2.1, 2*x.1 - x.2.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring
  cont := by fun_prop
noncomputable abbrev SecondBlock := @example_9_29_second

theorem example_9_29_differential :
    HasFDerivAt example_9_29_system
      ((example_9_29_first : P →L[ℝ] P).coprod example_9_29_second) ((0,1),3,2,7) := by
  have h := hasFDerivAt_id (𝕜 := ℝ) (x := (((0,1),3,2,7) : Z))
  have a := (((h.fst.fst.exp.const_mul 2).add (h.fst.snd.mul h.snd.fst)).sub
    (h.snd.snd.fst.const_mul 4)).add_const 3
  have b := (((h.fst.snd.mul h.fst.fst.cos).sub (h.fst.fst.const_mul 6)).add
    (h.snd.fst.const_mul 2)).sub h.snd.snd.snd
  convert! a.prodMk b using 1
  ext z <;> norm_num [example_9_29_first, example_9_29_second, ContinuousLinearMap.coprod] <;> ring
noncomputable abbrev FiveSystemDerivative := @example_9_29_differential

theorem example_9_29 :
    ∃ (W : Set T) (g : T → P), IsOpen W ∧ (3,2,7) ∈ W ∧ ContDiffOn ℝ 1 g W ∧
      g (3,2,7) = (0,1) ∧ (∀ y ∈ W, example_9_29_system (g y,y) = 0) ∧
      ∀ u v w : ℝ, fderiv ℝ g (3,2,7) (u,v,w) =
        (u/4 + v/5 - 3*w/20, -u/2 + 6*v/5 + w/10) := by
  have C : ContDiffOn ℝ 1 example_9_29_system univ := by
    unfold example_9_29_system
    fun_prop
  obtain ⟨U,W,g,_,_,_,o,h,c,e,M,D⟩ := theorem_9_28 isOpen_univ (mem_univ _) C
    (by norm_num [example_9_29_system]) example_9_29_differential
  refine ⟨W,g,o,h,c,e,fun y hy => ((M y hy _).mpr rfl).2, fun u v w => ?_⟩
  rw [D.fderiv]
  change (-((u-4*v - 3*(2*u-w))/20), -((6*(u-4*v)+2*(2*u-w))/20)) = _
  ext <;> simp <;> ring
noncomputable abbrev FiveVariableSystem := @example_9_29

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
