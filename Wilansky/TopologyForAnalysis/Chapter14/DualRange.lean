import Wilansky.TopologyForAnalysis.Chapter14.BanachArrows

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter14
open CategoryTheory Set Chapter12

private abbrev curves : RealBanach := ⟨C(unitInterval,ℝ)⟩
private def coordinate : C(unitInterval,ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
private def multiplyCoordinate : curves ⟶ curves :=
  ⟨ContinuousLinearMap.mul ℝ C(unitInterval,ℝ) coordinate,
    (ContinuousLinearMap.opNorm_mul_apply_le ℝ C(unitInterval,ℝ) coordinate).trans
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun t => by
        change ‖(t : ℝ)‖ ≤ 1
        rw [Real.norm_of_nonneg t.property.1]
        exact t.property.2)⟩

private theorem coordinateMonic : Mono multiplyCoordinate := by
  constructor
  intro Z g h same
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro z
  apply DFunLike.ext'
  apply Continuous.ext_on (dense_compl_singleton (0 : unitInterval))
    (g.val z).continuous (h.val z).continuous
  intro t different
  have nonzero : (t : ℝ) ≠ 0 := fun eq => different (Subtype.ext eq)
  exact mul_left_cancel₀ nonzero
    (congrArg (fun k : Z ⟶ curves => k.val z t) same)

private def evaluation : curves →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ (0 : unitInterval)

private abbrev coordinatePull : (curves →L[ℝ] ℝ) →L[ℝ] (curves →L[ℝ] ℝ) :=
  (pullDual multiplyCoordinate).val

private theorem farFromEvaluation (g : curves →L[ℝ] ℝ) :
    1 / 2 ≤ ‖evaluation - coordinatePull g‖ := by
  let δ := 1 / (2 * (‖g‖ + 1))
  have positive : 0 < δ := by unfold δ; positivity
  have denominator (t : unitInterval) : 0 < δ + (t : ℝ) :=
    add_pos_of_pos_of_nonneg positive t.property.1
  let peak : C(unitInterval,ℝ) := ⟨fun t => δ / (δ + (t : ℝ)),
    continuous_const.div (continuous_const.add continuous_subtype_val)
      (fun t => (denominator t).ne')⟩
  have height : evaluation peak = 1 := by
    change δ / (δ + 0) = 1
    rw [add_zero,div_self positive.ne']
  have small : ‖peak‖ ≤ 1 := by
    apply (ContinuousMap.norm_le _ zero_le_one).mpr
    intro t
    change ‖δ / (δ + (t : ℝ))‖ ≤ 1
    rw [Real.norm_of_nonneg (div_nonneg positive.le (denominator t).le)]
    exact (div_le_one (denominator t)).mpr (le_add_of_nonneg_right t.property.1)
  have weighted : ‖multiplyCoordinate.val peak‖ ≤ δ := by
    apply (ContinuousMap.norm_le _ positive.le).mpr
    intro t
    change ‖(t : ℝ) * (δ / (δ + (t : ℝ)))‖ ≤ δ
    rw [Real.norm_of_nonneg (mul_nonneg t.property.1 (div_nonneg positive.le (denominator t).le)),
      ← mul_div_assoc,div_le_iff₀ (denominator t)]
    nlinarith [sq_nonneg δ]
  have bound : ‖g (multiplyCoordinate.val peak)‖ ≤ 1/2 := by
    refine (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_left weighted (norm_nonneg g)).trans ?_)
    unfold δ
    rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 2 * (‖g‖ + 1))]
    linarith
  let difference := evaluation - coordinatePull g
  have controls : ‖difference peak‖ ≤ ‖difference‖ :=
    (difference.le_opNorm peak).trans (mul_le_of_le_one_right (norm_nonneg _) small)
  change ‖evaluation peak - g (multiplyCoordinate.val peak)‖ ≤ ‖difference‖ at controls
  rw [height,Real.norm_eq_abs] at controls
  rw [Real.norm_eq_abs] at bound
  linarith [(abs_le.mp bound).2,(abs_le.mp controls).2]

theorem problem_14_3_201_c_counterexample :
    ∃ (X Y : RealBanach) (f : X ⟶ Y), Mono f ∧ ¬ Epi (pullDual f) := by
  refine ⟨curves,curves,multiplyCoordinate,coordinateMonic,fun epic => ?_⟩
  let dual := pullDual multiplyCoordinate
  let S := coordinatePull.range
  have outside : evaluation ∉ S.topologicalClosure := by
    intro member
    have lower : closure (S : Set (curves →L[ℝ] ℝ)) ⊆
        {h | 1/2 ≤ ‖evaluation - h‖} := by
      apply closure_minimal _ (isClosed_le continuous_const (continuous_const.sub continuous_id).norm)
      rintro _ ⟨g,rfl⟩
      exact farFromEvaluation g
    have impossible : (1:ℝ)/2 ≤ ‖evaluation - evaluation‖ := lower member
    norm_num at impossible
  obtain ⟨witness,zero,one⟩ := problem_12_4_13 S.topologicalClosure
    S.isClosed_topologicalClosure outside
  have equal := dualTestsCancel dual witness 0 (fun g => zero _ (S.le_topologicalClosure ⟨g,rfl⟩))
  exact zero_ne_one ((congrArg (fun h : (curves →L[ℝ] ℝ) →L[ℝ] ℝ => h evaluation) equal).symm.trans one)
abbrev MonicOperatorWithoutEpicDual := problem_14_3_201_c_counterexample -- 335:47-48 | Multiplication by the coordinate on interval functions is injective; peak tests separate evaluation at zero from the closure of the dual range. | ContinuousLinearMap.mul,ContinuousMap.evalCLM

end Wilansky.TopologyForAnalysis.Chapter14
