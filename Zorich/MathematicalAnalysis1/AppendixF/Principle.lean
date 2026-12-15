import Zorich.MathematicalAnalysis1.AppendixF.Iteration
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Function Filter Topology Set Metric
open scoped NNReal
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem p608_l23 : CompleteSpace X ↔
    ∀ u : ℕ → X, CauchySeq u → ∃ a, Tendsto u atTop (𝓝 a) := by
  constructor
  · intro h u hu
    exact cauchySeq_tendsto_of_complete hu
  · exact UniformSpace.complete_of_cauchySeq_tendsto
abbrev SequentialCompletenessCriterion := @p608_l23

theorem p608_l26 : CompleteSpace ℝ ∧ CompleteSpace (Icc (-1:ℝ) 1) ∧
    (∀ x y : ℝ, dist x y = |x-y|) ∧ {x : ℝ | |x| ≤ 1} = Icc (-1) 1 :=
  ⟨inferInstance, isClosed_Icc.completeSpace_coe, Real.dist_eq,
    Set.ext fun x => (abs_le : |x| ≤ 1 ↔ -1 ≤ x ∧ x ≤ 1)⟩
abbrev LineAndUnitIntervalComplete := @p608_l26

theorem p608_l28 (a : ℝ) :
    ¬ CompleteSpace ({a}ᶜ : Set ℝ) ∧
    (a ∈ Icc (-1:ℝ) 1 → ¬ CompleteSpace (Icc (-1:ℝ) 1 \ {a} : Set ℝ)) := by
  have missing (s : Set ℝ) (ha : a ∉ s) (h : ∀ ε : ℝ, 0 < ε → ∃ b ∈ s, dist a b < ε) :
      ¬ CompleteSpace s := by
    intro hc
    exact ha ((completeSpace_coe_iff_isComplete.mp hc).isClosed.closure_subset
      (mem_closure_iff.mpr h))
  constructor
  · apply missing _ (by simp)
    intro ε hε
    refine ⟨a+ε/2, by simp; linarith, ?_⟩
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · intro ha
    apply missing _ (by simp)
    intro ε hε
    let d := min (ε/2) (1:ℝ)
    have h : 0 < d := lt_min (by linarith) zero_lt_one
    have e : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have k : d ≤ 1 := min_le_right _ _
    rcases le_total a 0 with p|p
    · refine ⟨a+d, ⟨⟨by linarith [ha.1], by linarith⟩, ?_⟩, ?_⟩
      · change a+d ≠ a; linarith
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · refine ⟨a-d, ⟨⟨by linarith, by linarith [ha.2]⟩, ?_⟩, ?_⟩
      · change a-d ≠ a; linarith
      · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
abbrev RemovingEvenAnEndpointDestroysCompleteness := @p608_l28

theorem problem_f_2_a (n : ℕ) :
    CompleteSpace (EuclideanSpace ℝ (Fin n)) ∧ CompleteSpace ℂ ∧
      CompleteSpace (EuclideanSpace ℂ (Fin n)) :=
  ⟨inferInstance, inferInstance, inferInstance⟩
abbrev CompleteRealAndComplexEuclideanSpaces := @problem_f_2_a

theorem problem_f_2_b [CompleteSpace X] (a : X) (r : ℝ) :
    CompleteSpace (closedBall a r) := isClosed_closedBall.completeSpace_coe
abbrev ClosedBallWithInducedMetric := @problem_f_2_b

def definition_f_1 (g : X → Y) := ∃ q : ℝ≥0, q < 1 ∧ LipschitzWith q g
abbrev StrictMetricContraction := @definition_f_1

theorem p608_l36 (g : X → Y) :
    StrictMetricContraction g ↔
      ∃ q ∈ Ico (0:ℝ) 1, ∀ x y, dist (g x) (g y) ≤ q * dist x y := by
  constructor
  · rintro ⟨q, h, b⟩
    exact ⟨q, ⟨q.coe_nonneg, NNReal.coe_lt_one.mpr h⟩, b.dist_le_mul⟩
  · rintro ⟨q, ⟨h, k⟩, b⟩
    exact ⟨⟨q,h⟩, k, lipschitzWith_iff_dist_le_mul.mpr b⟩
abbrev TwoSpaceContractionTest := @p608_l36

theorem p608_l51 {g : ℝ → ℝ} {q : ℝ} (h : Differentiable ℝ g)
    (b : ∀ x, |deriv g x| ≤ q) (k : q < 1) : StrictMetricContraction g := by
  apply (p608_l36 g).mpr
  refine ⟨q, ⟨(abs_nonneg _).trans (b 0), k⟩, fun x y => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact convex_univ.norm_image_sub_le_of_norm_deriv_le (fun t _ => h t)
    (fun t _ => by simpa using b t) (mem_univ y) (mem_univ x)
abbrev ScalarDerivativeContraction := @p608_l51

theorem p609_l04 {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {s : Set E} (hs : Convex ℝ s)
    {g : E → Z} {D : E → E →L[ℝ] Z} {q : ℝ≥0}
    (h : ∀ t ∈ s, HasFDerivWithinAt g (D t) s t) (b : ∀ t ∈ s, ‖D t‖ ≤ q)
    (k : q < 1) : LipschitzOnWith q g s ∧ StrictMetricContraction (fun t : s => g t) := by
  have l : LipschitzOnWith q g s := hs.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le h b
  exact ⟨l, q, k, lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    l.dist_le_mul x x.property y y.property⟩
abbrev ConvexDomainContraction := @p609_l04

-- Apply the Cauchy argument on the induced metric; do not require an ambient contraction.
theorem equation_f_6_prime {s : Set X} (hs : IsComplete s) {g : X → X} {q : ℝ≥0}
    (hq : q < 1) (l : LipschitzOnWith q g s) (m : MapsTo g s s) (a : X) (ha : a ∈ s) :
    ∃ z ∈ s, g z = z ∧ (∀ y ∈ s, g y = y → y = z) ∧
      ∀ x ∈ s, Tendsto (fun n : ℕ => g^[n] x) atTop (𝓝 z) ∧
        ∀ n : ℕ, dist z (g^[n] x) ≤ (q:ℝ)^n / (1-q) * dist (g x) x := by
  let G : s → s := fun x => ⟨g x, m x.property⟩
  have c : ContractingWith q G := ⟨hq, lipschitzWith_iff_dist_le_mul.mpr fun x y =>
    l.dist_le_mul x x.property y y.property⟩
  letI : CompleteSpace s := hs.completeSpace_coe
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (AppendixB.p588_l13 c ⟨a,ha⟩)
  have fix := AppendixB.p588_l16 c hz
  refine ⟨z, z.property, congrArg Subtype.val fix, fun y hy e =>
    congrArg Subtype.val (c.fixedPoint_unique' (x := ⟨y,hy⟩) (Subtype.ext e) fix), ?_⟩
  intro x hx
  let u : s := ⟨x,hx⟩
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (AppendixB.p588_l13 c u)
  have eq := c.fixedPoint_unique' (AppendixB.p588_l16 c hw) fix
  subst w
  have val (n : ℕ) : (G^[n] u).val = g^[n] x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iterate_succ_apply', iterate_succ_apply' g]
      exact congrArg g ih
  constructor
  · simpa only [Function.comp_def, val] using (continuous_subtype_val.tendsto z).comp hw
  · intro n
    rw [← val n]
    exact equation_f_6 (fun i => G^[i] u) (NNReal.coe_lt_one.mpr hq)
      (fun i => (AppendixB.p587_l25 c u i).2) hw n
abbrev BanachIterationOnCompleteSubset := @equation_f_6_prime

theorem p609_l08_obstruction :
    let S : Set ℝ := ∅
    CompleteSpace S ∧ StrictMetricContraction (id : S → S) ∧
      ¬ ∃ x : S, IsFixedPt id x := by
  intro S
  have none (x : S) : False := x.property
  exact ⟨isClosed_empty.completeSpace_coe, ⟨0,zero_lt_one,
    lipschitzWith_iff_dist_le_mul.mpr fun x => (none x).elim⟩,
    fun ⟨x,_⟩ => none x⟩
abbrev EmptyCompleteContractionHasNoPoint := @p609_l08_obstruction

theorem p609_l08_corrected [CompleteSpace X] {g : X → X} (h : StrictMetricContraction g) :
    Nonempty X ↔ ∃! x, IsFixedPt g x := by
  obtain ⟨q,k,l⟩ := h
  constructor
  · rintro ⟨x⟩
    obtain ⟨z,_,fix,uniq,_⟩ := equation_f_6_prime isClosed_univ.isComplete k l.lipschitzOnWith
      (fun _ _ => mem_univ _) x (mem_univ x)
    exact ⟨z,fix,fun y => uniq y (mem_univ y)⟩
  · rintro ⟨z,_,_⟩
    exact ⟨z⟩
abbrev ExactCarrierConditionForFixedPoint := @p609_l08_corrected

end
end Zorich.MathematicalAnalysis1.AppendixF
