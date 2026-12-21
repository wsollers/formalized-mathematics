import Copson.MetricSpaces.Chapter04.Spaces
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
open Filter Topology Set
namespace Copson.MetricSpaces.Chapter04
open Chapter02

def CauchyFor {X : Type*} (distance : X → X → ℝ) (terms : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ start, ∀ m ≥ start, ∀ n ≥ start, distance (terms m) (terms n) < ε

def CompleteFor {X : Type*} (distance : X → X → ℝ) : Prop :=
  ∀ terms : ℕ → X, CauchyFor distance terms →
    ∃ limit, Tendsto (fun n => distance (terms n) limit) atTop (𝓝 0)

lemma completeFor_iff {X : Type*} [MetricSpace X] :
    CompleteFor (dist : X → X → ℝ) ↔ CompleteSpace X := by
  rw [p054_l27]
  simp only [CompleteFor, CauchyFor, Metric.cauchySeq_iff, ← tendsto_iff_dist_tendsto_zero]

def weight (index : ℕ) : ℝ := 1 / ((index + 1).factorial : ℝ)

lemma weightPositive (i : ℕ) : 0 < weight i := by
  have positive := Nat.factorial_pos (i + 1)
  unfold weight
  positivity

lemma weightsSummable : Summable weight := by
  simpa [weight] using (summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial 1)

variable {spaces : ℕ → Type*} [∀ i, MetricSpace (spaces i)]

def coordinateCharge (x y : ∀ i, spaces i) (i : ℕ) := weight i * Compressed dist (x i) (y i)

def exercise_4_7_distance (x y : ∀ i, spaces i) := ∑' i, coordinateCharge x y i
abbrev FactorialDistance (x y : ∀ i, spaces i) := exercise_4_7_distance x y

lemma chargeBounds (x y : ∀ i, spaces i) (i : ℕ) :
    0 ≤ coordinateCharge x y i ∧ coordinateCharge x y i ≤ weight i :=
  ⟨mul_nonneg (weightPositive i).le (p027_l07 p025_l13 (x i) (y i)).1,
    mul_le_of_le_one_right (weightPositive i).le (p027_l07 p025_l13 (x i) (y i)).2.le⟩

lemma chargesSummable (x y : ∀ i, spaces i) : Summable (coordinateCharge x y) :=
  Summable.of_nonneg_of_le (fun i => (chargeBounds x y i).1) (fun i => (chargeBounds x y i).2)
    weightsSummable

theorem exercise_4_7_i (spaces : ℕ → Type*) [∀ i, MetricSpace (spaces i)] :
    IsMetric (FactorialDistance (spaces := spaces)) := by
  constructor
  · intro x y
    constructor
    · intro zero
      funext i
      by_contra different
      have nonzero := mt (p026_l32 p025_l13 (x i) (y i)).mp different
      have positive : 0 < coordinateCharge x y i :=
        mul_pos (weightPositive i) (lt_of_le_of_ne (p027_l07 p025_l13 _ _).1 nonzero.symm)
      exact ((chargesSummable x y).tsum_pos (fun j => (chargeBounds x y j).1) i positive).ne' zero
    · rintro rfl
      simp [FactorialDistance, exercise_4_7_distance, coordinateCharge, Compressed, p026_l28]
  · intro x y z
    unfold FactorialDistance exercise_4_7_distance
    rw [← (chargesSummable x y).tsum_add (chargesSummable x z)]
    apply (chargesSummable y z).tsum_le_tsum _ ((chargesSummable x y).add (chargesSummable x z))
    intro i
    change coordinateCharge y z i ≤ coordinateCharge x y i + coordinateCharge x z i
    unfold coordinateCharge
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((p027_l02 p025_l13).2 (x i) (y i) (z i)) (weightPositive i).le
abbrev FactorialProductMetric := exercise_4_7_i

lemma coordinateCauchy {terms : ℕ → ∀ i, spaces i}
    (cauchy : CauchyFor FactorialDistance terms) (i : ℕ) :
    CauchySeq (fun n => terms n i) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  have valid := weightPositive i
  obtain ⟨start, bound⟩ := cauchy (weight i * (ε / (1 + ε))) (by positivity)
  refine ⟨start, fun m lateM n lateN => ?_⟩
  have small := ((chargesSummable (terms m) (terms n)).le_tsum i
    (fun j _ => (chargeBounds _ _ j).1)).trans_lt (bound m lateM n lateN)
  unfold coordinateCharge at small
  have comparison := (mul_lt_mul_iff_right₀ valid).mp small
  unfold Compressed p026_l28 at comparison
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at comparison
  nlinarith

lemma productLimit {terms : ℕ → ∀ i, spaces i} {limit : ∀ i, spaces i}
    (converges : ∀ i, Tendsto (fun n => terms n i) atTop (𝓝 (limit i))) :
    Tendsto (fun n => FactorialDistance (terms n) limit) atTop (𝓝 0) := by
  have individual (i : ℕ) : Tendsto (fun n => coordinateCharge (terms n) limit i) atTop (𝓝 0) := by
    have vanishes := tendsto_iff_dist_tendsto_zero.mp (converges i)
    simpa [coordinateCharge, Compressed, p026_l28] using
      (tendsto_const_nhds (x := weight i)).mul
        (vanishes.div ((tendsto_const_nhds (x := (1 : ℝ))).add vanishes) (by norm_num))
  have result := tendsto_tsum_of_dominated_convergence
    (f := fun n i => coordinateCharge (terms n) limit i) (g := fun _ => 0)
    weightsSummable individual (Eventually.of_forall fun n i => by
      rw [Real.norm_of_nonneg (chargeBounds _ _ _).1]
      exact (chargeBounds _ _ _).2)
  rw [tsum_zero] at result
  exact result.congr' (Eventually.of_forall fun n =>
    tsum_apply (Pi.summable.mpr fun m => chargesSummable (terms m) limit))

theorem exercise_4_7_ii (spaces : ℕ → Type*) [∀ i, MetricSpace (spaces i)]
    [∀ i, CompleteSpace (spaces i)] : CompleteFor (FactorialDistance (spaces := spaces)) := by
  intro terms cauchy
  choose limit converges using fun i => cauchySeq_tendsto_of_complete (coordinateCauchy cauchy i)
  exact ⟨limit, productLimit converges⟩
abbrev CompleteFactorialProduct := exercise_4_7_ii

theorem exercise_4_6_i : IsMetric (WeightedDistance (K := ℝ) weight) :=
  p032_l21 ℝ weightPositive weightsSummable
abbrev FactorialRealMetric := exercise_4_6_i

theorem exercise_4_6_ii : CompleteFor (WeightedDistance (K := ℝ) weight) := by
  have same : WeightedDistance (K := ℝ) weight = FactorialDistance (spaces := fun _ => ℝ) := by
    funext x y
    simp only [WeightedDistance, p032_l17, FactorialDistance, exercise_4_7_distance,
      coordinateCharge, Compressed, p026_l28, dist_eq_norm]
  rw [same]
  exact exercise_4_7_ii _
abbrev CompleteFactorialRealSequences := exercise_4_6_ii

theorem exercise_4_8 : CompleteFor Chapter01.Chord := by
  intro terms cauchy
  have ambient : CauchySeq (Chapter01.spherePoint ∘ terms) := Metric.cauchySeq_iff.mpr cauchy
  obtain ⟨point, converges⟩ := cauchySeq_tendsto_of_complete ambient
  have closed : IsClosed (range Chapter01.spherePoint) := by
    rw [Chapter01.p006_l10]
    exact isClosed_eq continuous_norm continuous_const
  obtain ⟨limit, rfl⟩ := closed.mem_of_tendsto converges
    (Eventually.of_forall fun n => mem_range_self (terms n))
  exact ⟨limit, tendsto_iff_dist_tendsto_zero.mp converges⟩
abbrev CompleteChordalPlane := exercise_4_8

abbrev Window (i : ℕ) := Icc (-((i : ℝ) + 1)) ((i : ℝ) + 1)

def windows (f : C(ℝ, ℝ)) (i : ℕ) : C(Window i, ℝ) :=
  ⟨fun t => f t, f.continuous.comp continuous_subtype_val⟩

lemma windowCover (t : ℝ) : ∃ i : ℕ, Window i ∈ 𝓝 t := by
  obtain ⟨i, large⟩ := exists_nat_gt |t|
  exact ⟨i, Icc_mem_nhds (by linarith [(abs_lt.mp large).1]) (by linarith [(abs_lt.mp large).2])⟩

theorem exercise_4_9_carrier (f : ℝ → ℝ) :
    Continuous f ↔ ∀ a b : ℝ, a ≤ b → ContinuousOn f (Icc a b) := by
  refine ⟨fun continuous _ _ _ => continuous.continuousOn, fun localLimits => continuous_iff_continuousAt.mpr ?_⟩
  intro t
  obtain ⟨i, neighborhood⟩ := windowCover t
  exact (localLimits (-((i : ℝ) + 1)) ((i : ℝ) + 1)
    (by linarith [Nat.cast_nonneg (α := ℝ) i])).continuousAt neighborhood
abbrev ContinuousOnEveryFiniteInterval := exercise_4_9_carrier

theorem exercise_4_9_distance (f g : C(ℝ, ℝ)) (i : ℕ) :
    dist (windows f i) (windows g i) = ⨆ t : Window i, |f t - g t| :=
  Chapter01.p007_l14 _ _
abbrev WindowSupremumFormula := exercise_4_9_distance

def localDistance (f g : C(ℝ, ℝ)) :=
  FactorialDistance (spaces := fun i => C(Window i, ℝ)) (windows f) (windows g)

theorem exercise_4_9_i : IsMetric localDistance := by
  have laws := exercise_4_7_i (fun i => C(Window i, ℝ))
  refine ⟨fun f g => (laws.1 _ _).trans ?_, fun f g h => laws.2 _ _ _⟩
  constructor
  · intro same
    ext t
    obtain ⟨i, neighborhood⟩ := windowCover t
    exact DFunLike.congr_fun (congrFun same i) ⟨t, mem_of_mem_nhds neighborhood⟩
  · exact congrArg windows
abbrev LocalUniformMetric := exercise_4_9_i

theorem exercise_4_9_ii : CompleteFor localDistance := by
  intro terms cauchy
  let sequence := fun n => windows (terms n)
  have localCauchy (i : ℕ) : CauchySeq (fun n => sequence n i) :=
    coordinateCauchy (spaces := fun i => C(Window i, ℝ)) (terms := sequence) cauchy i
  choose limits converges using fun i => cauchySeq_tendsto_of_complete (localCauchy i)
  let limit := fun t : ℝ => limUnder atTop (fun n => terms n t)
  have agrees (i : ℕ) (t : Window i) : limit t.val = limits i t :=
    ((ContinuousMap.tendsto_iff_tendstoUniformly.mp (converges i)).tendsto_at t).limUnder_eq
  have continuous : Continuous limit := by
    apply continuous_iff_continuousAt.mpr
    intro t
    obtain ⟨i, neighborhood⟩ := windowCover t
    have same : (Window i).restrict limit = (limits i : Window i → ℝ) := funext (agrees i)
    apply ContinuousOn.continuousAt (s := Window i) _ neighborhood
    rw [continuousOn_iff_continuous_restrict, same]
    exact (limits i).continuous
  let globalLimit : C(ℝ, ℝ) := ⟨limit, continuous⟩
  refine ⟨globalLimit, productLimit (spaces := fun i => C(Window i, ℝ))
    (terms := sequence) (limit := windows globalLimit) fun i => ?_⟩
  have same : windows globalLimit i = limits i := ContinuousMap.ext (agrees i)
  rw [same]
  exact converges i
abbrev LocalUniformCompleteness := exercise_4_9_ii

end Copson.MetricSpaces.Chapter04
