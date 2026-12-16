import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.RankChange
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X →L[ℝ] Y} {P : Y →L[ℝ] Y}

variable {V : Set X} {H : X → X}

theorem theorem_9_32_fiber (o : IsOpen V) (v : Convex ℝ V)
    (D : ∀ x ∈ V, DifferentiableAt ℝ H x)
    (C : ∀ x ∈ V, DifferentiableAt ℝ f (H x))
    (r : ∀ x ∈ V, finrank ℝ (LinearMap.range (fderiv ℝ f (H x)).toLinearMap) =
      finrank ℝ (LinearMap.range A.toLinearMap))
    (e : ∀ x ∈ V, P (f (H x)) = A x)
    {x y : X} (hx : x ∈ V) (hy : y ∈ V) (q : A x = A y) : f (H y) = f (H x) := by
  let l := fun t : ℝ => x + t • (y-x)
  have L : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => f (H (l u))) 0 t := by
    intro t ht
    have m : l t ∈ V := v.add_smul_sub_mem hx hy ht
    have b := (C _ m).hasFDerivAt.comp _ (D _ m).hasFDerivAt
    have p := P.hasFDerivAt.comp _ b
    have E : (A : X → Y) =ᶠ[𝓝 (l t)] P ∘ f ∘ H :=
      by filter_upwards [o.mem_nhds m] with z hz using (e z hz).symm
    have eq := (p.congr_of_eventuallyEq E).unique A.hasFDerivAt
    have k := helper_kernel (A := A) (P := P) (fderiv ℝ f (H (l t))) (fderiv ℝ H (l t))
      (r _ m) (fun w => DFunLike.congr_fun eq w) (v := y-x) (by rw [map_sub, q, sub_self])
    have d : HasDerivAt l (y-x) t := by
      simpa [l] using (((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    have a := b.comp_hasDerivAt (f := l) t d
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, k] using a
  have w := constant_of_has_deriv_right_zero (f := fun u => f (H (l u)))
    (fun t ht => (L t ht).continuousAt.continuousWithinAt)
    (fun t ht => (L t (Ico_subset_Icc_self ht)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
  simpa [l] using w
noncomputable abbrev ConstantRankFibers := @theorem_9_32_fiber

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
