import Zorich.MathematicalAnalysis2.Chapter09.Weight

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric TopologicalSpace Cardinal
open Zorich.MathematicalAnalysis1.Chapter07

-- PDF 29:20–22. The book tests all open neighborhoods of each point.
theorem definition_9_2_7 {X : Type*} [TopologicalSpace X] (E : Set X) :
    Dense E ↔ ∀ x U, definition_9_2_5 x U → (E ∩ U).Nonempty := by
  constructor
  · intro dense x U around
    rw [inter_comm]
    exact (_root_.mem_closure_iff.mp (dense x)) U around.1 around.2
  · intro meets x
    apply _root_.mem_closure_iff.mpr
    intro U opened member
    rw [inter_comm]
    exact meets x U ⟨opened, member⟩

-- PDF 29:23–25. Use a rational point between x and x + r on the line
-- and the coordinate construction of Example 3 in Euclidean space.
theorem example_9_2_6 : Dense (range fun q : ℚ => (q : ℝ)) := by
  apply Metric.denseRange_iff.mpr
  intro x r positive
  obtain ⟨q, left, right⟩ := exists_rat_btwn (lt_add_of_pos_right x positive)
  refine ⟨q, ?_⟩
  rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr left)]
  linarith

theorem p029_l24 (n : ℕ) : Dense (range (rationalCenter (k := n))) := by
  apply Metric.denseRange_iff.mpr
  intro x r positive
  by_cases dimension : 0 < n
  · exact rationalCenterNear dimension x positive
  · refine ⟨0, ?_⟩
    have same : x = rationalCenter 0 := by
      ext i
      exact False.elim (dimension (Nat.zero_lt_of_lt i.isLt))
    rw [same, dist_self]
    exact positive

-- PDF 29:26–27. Select a point from each nonempty member of a
-- smallest base. This works also for the empty topological space.
theorem p029_l26 (X : Type*) [TopologicalSpace X] :
    ∃ D : Set X, Dense D ∧ #D ≤ definition_9_2_4 X := by
  obtain ⟨B, basis, size⟩ := (p028_l03 X).1
  let family := {U ∈ B | U.Nonempty}
  let select (U : family) := U.property.2.choose
  refine ⟨range select, (definition_9_2_7 _).mpr ?_, ?_⟩
  · intro x G around
    obtain ⟨U, member, inside, sub⟩ := basis.isOpen_iff.mp around.1 x around.2
    let basic : family := ⟨U, member, ⟨x,inside⟩⟩
    exact ⟨select basic, mem_range_self _, sub basic.property.2.choose_spec⟩
  · rw [← size]
    exact mk_range_le.trans (mk_le_mk_of_subset fun _ member => member.1)

-- PDF 29:28–29. State separability on a metric space as in the text.
theorem definition_9_2_8 (X : Type*) [MetricSpace X] :
    SeparableSpace X ↔ ∃ D : Set X, D.Countable ∧ Dense D :=
  ⟨fun h => h.exists_countable_dense, fun h => ⟨h⟩⟩

def rationalTuple {n : ℕ} (q : Fin n → ℚ) (i : Fin n) : ℝ := q i

private lemma rationalTupleNear {n : ℕ} (x : Fin n → ℝ) {r : ℝ} (positive : 0 < r) :
    ∃ q : Fin n → ℚ, dist x (rationalTuple q) < r := by
  choose q left right using fun i => exists_rat_btwn (lt_add_of_pos_right (x i) positive)
  refine ⟨q, (dist_pi_lt_iff positive).mpr ?_⟩
  intro i
  change dist (x i) (q i : ℝ) < r
  rw [dist_comm, Real.dist_eq, abs_of_pos (sub_pos.mpr (left i))]
  linarith [right i]

-- PDF 29:30–31. Bound each p-th power by the p-th power of the
-- maximum. Include a spare copy for the empty coordinate set.
private lemma powerBound {n : ℕ} {p : ℝ} (hp : 1 ≤ p) (x y : Fin n → ℝ) :
    p019_l33 p x y ≤ ((n : ℝ) + 1) ^ p⁻¹ * dist x y := by
  have positive := zero_lt_one.trans_le hp
  have upper : ∑ i, |x i - y i| ^ p ≤ ((n : ℝ) + 1) * dist x y ^ p := by
    calc
      _ ≤ ∑ _ : Fin n, dist x y ^ p := by
        refine Finset.sum_le_sum fun i _ => Real.rpow_le_rpow (abs_nonneg _) ?_ positive.le
        simpa only [Real.dist_eq] using dist_le_pi_dist x y i
      _ = (n : ℝ) * dist x y ^ p := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (Real.rpow_nonneg dist_nonneg p)
  have bound := Real.rpow_le_rpow (by positivity) upper (inv_nonneg.mpr positive.le)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg dist_nonneg _),
    Real.rpow_rpow_inv dist_nonneg positive.ne'] at bound
  simpa only [p019_l33, one_div] using bound

-- Make the induced topology explicit, so the function space does
-- not silently revert to the product topology of the maximum metric.
@[implicit_reducible]
def distanceTopology {X : Type*} {d : X → X → ℝ} (metric : definition_9_1_1 d) :
    TopologicalSpace X :=
  letI := metric.toMetricSpace
  inferInstance

private theorem separableOfApproximation {X Q : Type*} [Countable Q]
    {d : X → X → ℝ} (metric : definition_9_1_1 d) (points : Q → X)
    (near : ∀ x r, 0 < r → ∃ q, d x (points q) < r) :
    @Dense X (distanceTopology metric) (range points) ∧
    @SeparableSpace X (distanceTopology metric) := by
  letI := metric.toMetricSpace
  have dense : Dense (range points) := Metric.denseRange_iff.mpr near
  exact ⟨dense, (definition_9_2_8 X).mpr ⟨_,countable_range _,dense⟩⟩

theorem p029_l30 (n : ℕ) {p : ℝ} (hp : 1 ≤ p) :
    let topology := distanceTopology (example_9_1_3 (n := n) hp)
    @Dense _ topology (range (rationalTuple (n := n))) ∧
    @SeparableSpace (Fin n → ℝ) topology := by
  apply separableOfApproximation
  intro x r positive
  have factor : 0 < ((n : ℝ) + 1) ^ p⁻¹ := by positivity
  obtain ⟨q, close⟩ := rationalTupleNear x (div_pos positive factor)
  refine ⟨q, (powerBound hp x _).trans_lt ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ factor).mp close

theorem example_9_2_7 (n : ℕ) :
    SeparableSpace (Point n) ∧ SeparableSpace (Fin n → ℝ) ∧
    ∀ p : ℝ, ∀ hp : 1 ≤ p,
      @SeparableSpace (Fin n → ℝ) (distanceTopology (example_9_1_3 (n := n) hp)) := by
  have dense : Dense (range (rationalTuple (n := n))) :=
    Metric.denseRange_iff.mpr fun x _ positive => rationalTupleNear x positive
  exact ⟨(definition_9_2_8 _).mpr ⟨_,countable_range _,p029_l24 n⟩,
    (definition_9_2_8 _).mpr ⟨_,countable_range _,dense⟩,
    fun _ hp => (p029_l30 n hp).2⟩

abbrev DenseByNeighborhoods := @definition_9_2_7
abbrev RationalLineDense := @example_9_2_6
abbrev RationalPointsDense := @p029_l24
abbrev DenseSetBoundedByWeight := @p029_l26
abbrev SeparableMetricSpace := @definition_9_2_8
abbrev RationalPowerMetricDensity := @p029_l30
abbrev StandardMetricsSeparable := @example_9_2_7

end
end Zorich.MathematicalAnalysis2.Chapter09
