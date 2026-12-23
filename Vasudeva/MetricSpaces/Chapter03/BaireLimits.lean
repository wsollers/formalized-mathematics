import Vasudeva.MetricSpaces.Chapter03.LimitExercises
import Vasudeva.MetricSpaces.Chapter02.Category

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter03
open Set Filter Topology Real
variable {X : Type*} [MetricSpace X] {u : ℕ → X → ℝ} {f : X → ℝ}

def goodApproximation (u : ℕ → X → ℝ) (f : X → ℝ) (ε : ℝ) :=
  ⋃ m, interior {x | dist (u m x) (f x) ≤ ε}

-- 160:5-161:2 Continuity is equivalent to local approximation at every reciprocal scale.
theorem equation_3_25 (regular : ∀ n, Continuous (u n)) (pointwise : definition_3_6_1 u f) :
    {x | ContinuousAt f x} = ⋂ n : ℕ, goodApproximation u f (1/(n+1:ℝ)) := by
  ext x
  rw [mem_setOf_eq, mem_iInter]
  constructor
  · intro continuous n
    let ε := 1/(n+1:ℝ)
    obtain ⟨m, close⟩ := (Metric.tendsto_nhds.mp (pointwise x) ε (by unfold ε; positivity)).exists
    exact mem_iUnion.mpr ⟨m, mem_interior_iff_mem_nhds.mpr
      ((((regular m).continuousAt.dist continuous).eventually (gt_mem_nhds close)).mono
        (fun _ good => good.le))⟩
  intro all
  apply continuousOfNearApproximants
  intro ε positive
  obtain ⟨n, small⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds positive)).exists
  obtain ⟨m, inside⟩ := mem_iUnion.mp (all n)
  have nearby : ∀ᶠ y in 𝓝 x, dist (u m y) (f y) ≤ 1/(n+1:ℝ) :=
    mem_interior_iff_mem_nhds.mp inside
  exact ⟨u m, (regular m).continuousAt, nearby.mono fun _ bound => bound.trans small.le⟩
abbrev ReciprocalApproximationCriterion := @equation_3_25

-- 161:3-40 Closed tail-control sets cover the domain and have negligible boundaries.
theorem p161_l03 (regular : ∀ n, Continuous (u n)) (pointwise : definition_3_6_1 u f)
    {ε : ℝ} (positive : 0 < ε) : IsMeagre (goodApproximation u f ε)ᶜ := by
  let F (m : ℕ) := ⋂ k ≥ m, {x | dist (u m x) (u k x) ≤ ε}
  have closed (m : ℕ) : IsClosed (F m) := isClosed_iInter fun k => isClosed_iInter
    fun _ => isClosed_le ((regular m).dist (regular k)) continuous_const
  have small (m : ℕ) : IsMeagre (frontier (F m)) :=
    (isClosed_frontier.isNowhereDense_iff.mpr (interior_frontier (closed m))).isMeagre
  refine (isMeagre_iUnion small).mono ?_
  intro x outside
  obtain ⟨m, tail⟩ := Metric.cauchySeq_iff.mp (pointwise x).cauchySeq ε positive
  have belongs : x ∈ F m := mem_iInter₂.mpr fun k late => (tail m le_rfl k late).le
  have subset : F m ⊆ {x | dist (u m x) (f x) ≤ ε} := by
    intro y inside
    exact le_of_tendsto ((tendsto_const_nhds (x := u m y)).dist (pointwise y))
      ((eventually_ge_atTop m).mono fun k late => mem_iInter₂.mp inside k late)
  exact mem_iUnion.mpr ⟨m, subset_closure belongs, fun inside =>
    outside (mem_iUnion.mpr ⟨m, interior_mono subset inside⟩)⟩
abbrev MeagreApproximationFailure := @p161_l03

-- 159:50-161:61 A pointwise limit of continuous functions has meagre discontinuity set.
theorem exercise_3_8_27 (regular : ∀ n, Continuous (u n)) (pointwise : definition_3_6_1 u f) :
    IsMeagre {x | ¬ContinuousAt f x} := by
  change IsMeagre {x | ContinuousAt f x}ᶜ
  rw [equation_3_25 regular pointwise, compl_iInter]
  exact isMeagre_iUnion fun _ => p161_l03 regular pointwise (by positivity)
abbrev BaireDiscontinuitySet := @exercise_3_8_27

-- 158:6-24 When a level is omitted, its lower cut is a countable union of closed tail sets.
theorem p158_l06 (regular : ∀ n, Continuous (u n)) (pointwise : definition_3_6_1 u f)
    (avoids : ∀ x, f x ≠ 1/2) :
    let tails := fun k : ℕ => ⋂ n ≥ k, {x | u n x ≤ 1/2}
    (∀ k, IsClosed (tails k)) ∧ (⋃ k, tails k) = {x | f x < 1/2} := by
  intro tails
  refine ⟨fun k => isClosed_iInter fun n => isClosed_iInter fun _ =>
    isClosed_le (regular n) continuous_const, ?_⟩
  ext x
  constructor
  · intro member
    obtain ⟨k, inside⟩ := mem_iUnion.mp member
    exact lt_of_le_of_ne (le_of_tendsto (pointwise x) ((eventually_ge_atTop k).mono
      fun n late => mem_iInter₂.mp inside n late)) (avoids x)
  · intro below
    obtain ⟨k, tail⟩ := eventually_atTop.mp ((pointwise x).eventually (gt_mem_nhds below))
    exact mem_iUnion.mpr ⟨k, mem_iInter₂.mpr fun n late => (tail n late).le⟩
abbrev ClosedTailDescription := @p158_l06

-- 158:24-27 A closed subset of the irrationals is nowhere dense.
theorem p158_l24 {F : Set ℝ} (closed : IsClosed F) (irrational : ∀ x ∈ F, Irrational x) :
    IsNowhereDense F := by
  rw [closed.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  intro x inside
  have dense : Dense (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast
  obtain ⟨_, ⟨q, rfl⟩, member⟩ := dense.exists_mem_open
    isOpen_interior (show (interior F).Nonempty from ⟨x, inside⟩)
  exact irrational _ (interior_subset member) ⟨q, rfl⟩
abbrev ThinClosedIrrationalSet := @p158_l24

-- 158:1-27 The rational indicator is not a pointwise limit of continuous functions.
theorem exercise_3_8_24 :
    ¬∃ u : ℕ → ℝ → ℝ, (∀ n, Continuous (u n)) ∧ definition_3_6_1 u rationalIndicator := by
  rintro ⟨u, regular, converges⟩
  have omitted (x : ℝ) : rationalIndicator x ≠ 1/2 := by
    unfold rationalIndicator; split <;> norm_num
  obtain ⟨closed, cover⟩ := p158_l06 regular converges omitted
  have identify : {x | rationalIndicator x < 1/2} = {x | Irrational x} := by
    ext x
    by_cases hx : Irrational x <;> norm_num [rationalIndicator, hx]
  rw [identify] at cover
  apply Chapter02.corollary_2_4_4
  rw [← cover]
  exact isMeagre_iUnion fun k => (p158_l24 (closed k) fun x member =>
    (show x ∈ {x | Irrational x} by rw [← cover]; exact mem_iUnion.mpr ⟨k, member⟩)).isMeagre
abbrev DirichletNotBaireOne := exercise_3_8_24

-- 161:62 The meagreness theorem gives a second obstruction to such a limit.
theorem p161_l62 :
    ¬∃ u : ℕ → ℝ → ℝ, (∀ n, Continuous (u n)) ∧ definition_3_6_1 u rationalIndicator := by
  rintro ⟨u, regular, converges⟩
  exact Chapter02.theorem_2_4_3 ℝ ((exercise_3_8_27 regular converges).mono
    (fun x _ => (example_3_3_3_ii x).2))
abbrev DirichletByMeagreDiscontinuities := p161_l62

def factorialAngle (k : ℕ) (x : ℝ) := (k.factorial : ℝ)*π*x
def integerTest (k : ℕ) (x : ℝ) : ℝ := if sin (factorialAngle k x) = 0 then 1 else 0

-- 158:27-28 Factorial trigonometric powers recover the indicator as an iterated limit.
theorem p158_l27 :
    (∀ k n : ℕ, Continuous (fun x => cos (factorialAngle k x)^(2*n))) ∧
    (∀ k x, Tendsto (fun n : ℕ => cos (factorialAngle k x)^(2*n)) atTop (𝓝 (integerTest k x))) ∧
    definition_3_6_1 integerTest rationalIndicator := by
  refine ⟨fun k n => by unfold factorialAngle; fun_prop, ?_, ?_⟩
  · intro k x
    simp only [pow_mul, integerTest]
    have identity := sin_sq_add_cos_sq (factorialAngle k x)
    split
    · rename_i zero
      rw [show cos (factorialAngle k x)^2 = 1 by nlinarith]
      simpa using (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ)))
    · rename_i nonzero
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _)
        (by nlinarith [sq_pos_of_ne_zero nonzero])
  intro x
  apply tendsto_const_nhds.congr'
  by_cases irrational : Irrational x
  · refine Eventually.of_forall fun k => ?_
    have nonzero : sin (factorialAngle k x) ≠ 0 := by
      intro zero
      obtain ⟨z, eq⟩ := sin_eq_zero_iff.mp zero
      apply irrational
      refine ⟨(z : ℚ)/k.factorial, ?_⟩
      push_cast
      apply (div_eq_iff (by positivity : (k.factorial : ℝ) ≠ 0)).mpr
      apply mul_right_cancel₀ Real.pi_pos.ne'
      rw [eq, factorialAngle]; ring
    simp [integerTest, rationalIndicator, irrational, nonzero]
  obtain ⟨q, rfl⟩ := not_not.mp irrational
  filter_upwards [eventually_ge_atTop q.den] with k late
  obtain ⟨r, divides⟩ := Nat.dvd_factorial q.den_pos late
  have zero : sin (factorialAngle k q) = 0 := by
    apply sin_eq_zero_iff.mpr
    refine ⟨q.num*r, ?_⟩
    rw [factorialAngle, Rat.cast_def, divides]
    have positive := q.den_pos
    push_cast
    field_simp
  simp [rationalIndicator, integerTest, zero]
abbrev DirichletDoubleLimit := p158_l27

end Vasudeva.MetricSpaces.Chapter03
