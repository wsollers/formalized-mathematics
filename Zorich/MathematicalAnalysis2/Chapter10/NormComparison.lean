import Zorich.MathematicalAnalysis2.Chapter10.Norms
import Mathlib.Analysis.RCLike.Lemmas

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open Set Filter Topology Metric
open Zorich.MathematicalAnalysis2.Chapter09

variable {K : Type} [NormedField K] {X : Type*} [AddCommGroup X] [Module K X]
  {N : X → ℝ}

-- PDF 65:4–5. Translate the second leg of the triangle by x.
theorem exercise_10_1_1_a (K : Type) [NormedField K] [Module K X] {d : X → X → ℝ}
    (metric : definition_9_1_1 d) (translation : ∀ x y t, d (x+t) (y+t) = d x y)
    (homogeneous : ∀ (c : K) x y, d (c • x) (c • y) = ‖c‖ * d x y) :
    definition_10_1_1 K (fun x => d 0 x) := by
  refine ⟨fun x => (metric.zero 0 x).trans eq_comm, fun c x => ?_, fun x y => ?_⟩
  · simpa only [smul_zero] using homogeneous c 0 x
  have second : d x (x+y) = d 0 y := by simpa only [zero_add, add_comm y] using translation 0 y x
  exact (metric.triangle 0 x (x+y)).trans_eq (congrArg (d 0 x + ·) second)

-- PDF 65:6–7. The reverse triangle inequality gives continuity.
theorem exercise_10_1_1_b (laws : definition_10_1_1 K N) :
    letI := (p060_l12 laws).toMetricSpace
    Continuous N := by
  letI := (p060_l12 laws).toMetricSpace
  apply Metric.continuous_iff.mpr
  intro x ε pos
  refine ⟨ε,pos,fun y small => ?_⟩
  rw [Real.dist_eq]
  exact (formula_10_2 laws y x).trans_lt small

-- In a basis, a finite sum of coordinate differences times fixed
-- lengths bounds the variation of the norm. This uses no prior
-- comparison of norms or topology on X.
private theorem continuousInBasis {n : ℕ} (b : Module.Basis (Fin n) K X)
    (laws : definition_10_1_1 K N) :
    Continuous (fun u => N (b.equivFun.symm u)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  let error := fun u : Fin n → K => ∑ i, ‖u i - v i‖ * N (b i)
  have continuous : Continuous error := by unfold error; fun_prop
  have tends : Tendsto error (𝓝 v) (𝓝 0) := by
    simpa only [show error v = 0 by simp [error]] using continuous.tendsto v
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) tends
  rw [Real.dist_eq]
  refine (formula_10_2 laws _ _).trans ?_
  rw [← map_sub, b.equivFun_symm_apply]
  refine (formula_10_1 laws _ _).trans ?_
  simp only [laws.homogeneous, Pi.sub_apply, error, le_refl]

-- PDF 65:8–12. Minimize and maximize the ratio on the coordinate
-- unit sphere, where the denominator never vanishes. A common scaling
-- then gives the bounds for every nonzero vector.
theorem exercise_10_1_1_c {K : Type} [RCLike K] [Module K X] [FiniteDimensional K X]
    {P : X → ℝ} (first : definition_10_1_1 K N) (second : definition_10_1_1 K P) :
    ∃ M > 0, ∃ L > 0, ∀ x, M * N x ≤ P x ∧ P x ≤ L * N x := by
  let n := Module.finrank K X
  let b := Module.finBasis K X
  let e := b.equivFun.symm
  let S := sphere (0 : Fin n → K) 1
  let ratio := fun u => P (e u) / N (e u)
  have pos {Q : X → ℝ} (laws : definition_10_1_1 K Q) {x : X} (hx : x ≠ 0) :
      0 < Q x := lt_of_le_of_ne (p059_l33 laws x).1 fun h => hx ((laws.zero x).mp h.symm)
  have sphereNonzero (u) (hu : u ∈ S) : e u ≠ 0 := by
    rw [map_ne_zero_iff _ e.injective]
    have one : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    exact norm_ne_zero_iff.mp (one ▸ one_ne_zero)
  have onSphere (u) (hu : u ∈ S) : 0 < ratio u :=
    div_pos (pos second (sphereNonzero u hu)) (pos first (sphereNonzero u hu))
  have normalized (x : X) (hx : x ≠ 0) : ∃ u ∈ S, ratio u = P x / N x := by
    let v := b.equivFun x
    have nonzero : v ≠ 0 := (map_ne_zero_iff _ b.equivFun.injective).mpr hx
    let c := (‖v‖ : K)⁻¹
    have unit : ‖c‖ * ‖v‖ = 1 := by
      rw [show c = (‖v‖ : K)⁻¹ from rfl, norm_inv, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr nonzero)]
    refine ⟨c • v, mem_sphere_zero_iff_norm.mpr ((norm_smul c v).trans unit), ?_⟩
    have eval : e v = x := b.equivFun.symm_apply_apply x
    unfold ratio
    rw [map_smul, eval, first.homogeneous, second.homogeneous]
    exact mul_div_mul_left _ _ (left_ne_zero_of_mul_eq_one unit)
  by_cases trivial : ∀ x : X, x = 0
  · exact ⟨1,one_pos,1,one_pos,fun x => by
      rw [trivial x, (first.zero 0).mpr rfl, (second.zero 0).mpr rfl]; simp⟩
  obtain ⟨x,hx⟩ := not_forall.mp trivial
  obtain ⟨u,hu,_⟩ := normalized x hx
  have nonempty : S.Nonempty := ⟨u,hu⟩
  letI : ProperSpace K := FiniteDimensional.proper_rclike K K
  have compact : IsCompact S := isCompact_sphere _ _
  have continuous : ContinuousOn ratio S :=
    (continuousInBasis b second).continuousOn.div (continuousInBasis b first).continuousOn
      fun v hv => (pos first (sphereNonzero v hv)).ne'
  obtain ⟨a,ha,low⟩ := compact.exists_isMinOn nonempty continuous
  obtain ⟨z,hz,high⟩ := compact.exists_isMaxOn nonempty continuous
  refine ⟨_,onSphere a ha,_,onSphere z hz,fun y => ?_⟩
  by_cases zero : y = 0
  · rw [zero, (first.zero 0).mpr rfl, (second.zero 0).mpr rfl]
    simp
  obtain ⟨v,hv,same⟩ := normalized y zero
  exact ⟨(le_div_iff₀ (pos first zero)).mp ((low hv).trans_eq same),
    (div_le_iff₀ (pos first zero)).mp (same.symm.trans_le (high hv))⟩

abbrev NormFromHomogeneousMetric := @exercise_10_1_1_a
abbrev ContinuityInNormMetric := @exercise_10_1_1_b
abbrev FiniteDimensionalNormComparison := @exercise_10_1_1_c

end
end Zorich.MathematicalAnalysis2.Chapter10
