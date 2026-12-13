import Bruckner.ElementaryRealAnalysis.Chapter11.LimitsCoordinates
import Bruckner.ElementaryRealAnalysis.Chapter11.CrossProduct
import Mathlib.Analysis.Normed.Module.RCLike.Real

/-! §11.6.3. The second displayed rule on PDF 697 scales the argument,
not the output. Even on the whole plane that rule fails for constant maps. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter
open scoped RealInnerProductSpace Topology

variable {n m : ℕ} {E : Set (Rn n)} {x : Rn n}
variable {f g : Rn n → Rn m} {y z : Rn m}

theorem theorem_11_37_1 (hx : AccPt x (Filter.principal E))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 z)) :
    Tendsto (fun w => f w + g w) (𝓝[E \ {x}] x) (𝓝 (y + z)) := by
  apply (theorem_11_36 hx _ _).mpr
  intro i
  exact ((theorem_11_36 hx f y).mp hf i).add ((theorem_11_36 hx g z).mp hg i)

abbrev SumOfEuclideanMapLimits := @theorem_11_37_1

theorem theorem_11_37_2_counterexample :
    ∃ f g : Rn 2 → Rn 2, ∃ y z : Rn 2,
      AccPt (0 : Rn 2) (Filter.principal univ) ∧
      Tendsto f (𝓝[≠] 0) (𝓝 y) ∧ Tendsto g (𝓝[≠] 0) (𝓝 z) ∧
      ¬ Tendsto (fun w => f ((2 : ℝ) • w)) (𝓝[≠] 0) (𝓝 ((2 : ℝ) • y)) := by
  let v : Rn 2 := !₂[1, 0]
  refine ⟨fun _ => v, fun _ => 0, v, 0, ?_, tendsto_const_nhds, tendsto_const_nhds, ?_⟩
  · rw [accPt_principal_iff_nhdsWithin, ← compl_eq_univ_sdiff]
    infer_instance
  · intro h
    have he : v = (2 : ℝ) • v := tendsto_nhds_unique (tendsto_const_nhds (x := v)) h
    have he₀ := congrArg (fun w : Rn 2 => w 0) he
    change (1 : ℝ) = 2 * 1 at he₀
    norm_num at he₀

abbrev ScalingTheInputDoesNotScaleAConstantLimit := theorem_11_37_2_counterexample

theorem theorem_11_37_2_corrected (hx : AccPt x (Filter.principal E)) (a : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) :
    Tendsto (fun w => a • f w) (𝓝[E \ {x}] x) (𝓝 (a • y)) := by
  apply (theorem_11_36 hx _ _).mpr
  intro i
  exact ((theorem_11_36 hx f y).mp hf i).const_mul a

abbrev ScalingTheOutputScalesTheLimit := @theorem_11_37_2_corrected

theorem theorem_11_38 (hx : AccPt x (Filter.principal E))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 z)) :
    Tendsto (fun w => ⟪f w, g w⟫_ℝ) (𝓝[E \ {x}] x) (𝓝 ⟪y, z⟫_ℝ) := by
  apply (lemma_11_30 hx _ _).mpr
  intro u hE hne hu
  exact theorem_11_16_iii ((lemma_11_30 hx f y).mp hf u hE hne hu)
    ((lemma_11_30 hx g z).mp hg u hE hne hu)

abbrev DotProductOfEuclideanMapLimits := @theorem_11_38

abbrev exercise_11_6_6_counterexample := theorem_11_37_2_counterexample

abbrev RefuteThePrintedInputScalingExercise := exercise_11_6_6_counterexample

theorem exercise_11_6_6_corrected (hx : AccPt x (Filter.principal E)) (a : ℝ)
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 z)) :
    Tendsto (fun w => f w + g w) (𝓝[E \ {x}] x) (𝓝 (y + z)) ∧
    Tendsto (fun w => a • f w) (𝓝[E \ {x}] x) (𝓝 (a • y)) :=
  ⟨theorem_11_37_1 hx hf hg, theorem_11_37_2_corrected hx a hf⟩

abbrev ProveAdditionAndCorrectedScalingOfMapLimits := @exercise_11_6_6_corrected

theorem exercise_11_6_7 {f g : Rn n → Rn 3} {y z : Rn 3}
    (hx : AccPt x (Filter.principal E))
    (hf : Tendsto f (𝓝[E \ {x}] x) (𝓝 y)) (hg : Tendsto g (𝓝[E \ {x}] x) (𝓝 z)) :
    Tendsto (fun w => VectorProduct (f w) (g w)) (𝓝[E \ {x}] x) (𝓝 (VectorProduct y z)) := by
  have h := (theorem_11_36 hx f y).mp hf
  have k := (theorem_11_36 hx g z).mp hg
  apply (theorem_11_36 hx _ _).mpr
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  · exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

abbrev CrossProductOfEuclideanMapLimits := @exercise_11_6_7

end Bruckner.ElementaryRealAnalysis.Chapter11
