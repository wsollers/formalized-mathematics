import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Tactic.NormNum

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section4_4
open Set
open scoped Cardinal

theorem exercise_7 : Cardinal.mk C(ℝ, ℝ) = Cardinal.continuum ∧
    Cardinal.mk C(EuclideanSpace ℝ (Fin 2), EuclideanSpace ℝ (Fin 2)) = Cardinal.continuum := by
  have count (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X]
      (hX : Cardinal.mk X = Cardinal.continuum) : Cardinal.mk C(X, X) = Cardinal.continuum := by
    classical
    obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense X
    letI : _root_.Countable D := hDc.to_subtype
    have hi : Function.Injective (fun f : C(X, X) => fun d : D => f d) := by
      intro f g he
      apply ContinuousMap.ext
      intro x
      have hd : EqOn f g D := fun d hd => congrFun he ⟨d, hd⟩
      exact hd.closure f.continuous g.continuous (hDd x)
    apply le_antisymm
    · calc
        Cardinal.mk C(X, X) ≤ Cardinal.mk (D → X) := Cardinal.mk_le_of_injective hi
        _ = Cardinal.mk X ^ Cardinal.mk D := by simp
        _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := by
          rw [hX]
          exact Cardinal.power_le_power_left (ne_of_gt (Cardinal.aleph0_pos.trans_le Cardinal.aleph0_le_continuum)) Cardinal.mk_le_aleph0
        _ = Cardinal.continuum := Cardinal.continuum_power_aleph0
    · rw [← hX]
      apply Cardinal.mk_le_of_injective (f := fun x : X => ContinuousMap.const X x)
      intro x y he
      exact congrArg (fun f : C(X, X) => f (Classical.choice (inferInstance : Nonempty X))) he
  refine ⟨count ℝ Cardinal.mk_real, count (EuclideanSpace ℝ (Fin 2)) ?_⟩
  calc
    Cardinal.mk (EuclideanSpace ℝ (Fin 2)) = Cardinal.mk (Fin 2 → ℝ) :=
      Cardinal.mk_congr (WithLp.equiv 2 (Fin 2 → ℝ))
    _ = Cardinal.continuum ^ (2 : Cardinal) := by norm_num [Cardinal.mk_real]
    _ = Cardinal.continuum := Cardinal.power_nat_eq Cardinal.aleph0_le_continuum (by norm_num)
abbrev ContinuousSelfMapCardinalities := exercise_7

end Kaplansky.SetTheoryAndMetricSpaces.Section4_4
