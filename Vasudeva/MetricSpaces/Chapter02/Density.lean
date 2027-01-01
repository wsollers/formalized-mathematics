import Vasudeva.MetricSpaces.Chapter02.Covers
import Vasudeva.MetricSpaces.Chapter01.Completion
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Logic.Denumerable

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter02
open Set Filter TopologicalSpace Chapter01
open scoped Topology ENNReal Polynomial
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem definition_2_3_12 (D : Set X) :
    (Dense D ↔ closure D = univ) ∧
    (Dense D ↔ ∀ x, ∃ u : ℕ → X, (∀ n, u n ∈ D) ∧ Tendsto u atTop (𝓝 x)) :=
  ⟨dense_iff_closure_eq, forall_congr' fun _ => mem_closure_iff_seq_limit⟩
abbrev DensityBySequences := @definition_2_3_12

theorem p092_l03_counterexample :
    (∅ : Set ℝ) ⊆ univ ∧ interior (univ : Set ℝ)ᶜ = ∅ ∧ ¬Dense (∅ : Set ℝ) := by
  refine ⟨empty_subset _, by simp, fun dense => ?_⟩
  exact dense.nonempty.ne_empty rfl
abbrev DensityDoesNotDescend := p092_l03_counterexample

-- The complement is that of the set itself, because of Errata Vasudeva-015.
theorem p092_l03_corrected (D : Set X) : (Dense D ↔ interior Dᶜ = ∅) ∧ Dense (univ : Set X) :=
  ⟨by rw [interior_eq_empty_iff_dense_compl, compl_compl], dense_univ⟩
abbrev ComplementInteriorDensity := @p092_l03_corrected

theorem example_2_3_13_i : Dense rationalPoints ∧ Dense rationalPointsᶜ ∧
    rationalPoints.Countable ∧ ¬ rationalPointsᶜ.Countable := by
  refine ⟨Rat.denseRange_cast, dense_irrational, countable_range _, fun small => ?_⟩
  have all := (show rationalPoints.Countable from countable_range _).union small
  rw [union_compl_self] at all
  exact not_countable_univ all
abbrev TwoDenseArithmeticClasses := example_2_3_13_i

abbrev UnitCurve := C(Icc (0 : ℝ) 1, ℝ)
def realize := Polynomial.toContinuousMapOnAlgHom (Icc (0 : ℝ) 1)
def rationalCurves : Set UnitCurve := range fun q : ℚ[X] => realize (q.map (algebraMap ℚ ℝ))

private lemma rationalPolynomialCount : Countable ℚ[X] := by
  refine Function.Injective.countable (f := fun p : ℚ[X] => p.toFinsupp.coeff) ?_
  intro p q equal
  exact Polynomial.toFinsupp_injective (AddMonoidAlgebra.coeff_injective equal)

theorem p092_l27 (n : ℕ) :
    Nonempty ({p : ℚ[X] // p.degree = n} ≃ (Fin (n+1) → ℚ)) := by
  letI := rationalPolynomialCount
  let f : ℕ → {p : ℚ[X] // p.degree = n} := fun k =>
    ⟨Polynomial.C ((k : ℚ)+1) * Polynomial.X^n, Polynomial.degree_C_mul_X_pow n (by positivity)⟩
  have injective : Function.Injective f := by
    intro i j equal
    have coefficient := congrArg (fun p : {p : ℚ[X] // p.degree = n} => p.val.coeff n) equal
    simp only [f, Polynomial.coeff_C_mul_X_pow, if_pos (Eq.refl n)] at coefficient
    have same : (i : ℚ) = (j : ℚ) := add_right_cancel coefficient
    exact_mod_cast same
  letI := Infinite.of_injective f injective
  infer_instance
abbrev FixedDegreeCardinality := p092_l27

theorem p092_l21 (p : ℝ[X]) : realize p ∈ closure rationalCurves := by
  induction p using Polynomial.induction_on with
  | C a =>
    rw [Metric.mem_closure_iff]
    intro ε positive
    obtain ⟨_, ⟨q, rfl⟩, near⟩ := Metric.mem_closure_iff.mp (example_2_3_13_i.1 a) ε positive
    refine ⟨_, ⟨Polynomial.C q, rfl⟩, (ContinuousMap.dist_lt_iff positive).mpr fun t => ?_⟩
    simpa [realize] using near
  | add p q left right =>
    rw [map_add]
    refine map_mem_closure₂ (f := (· + ·)) continuous_add left right ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ⟨a+b, by simp⟩
  | monomial n a previous =>
    rw [pow_succ, ← mul_assoc, map_mul]
    have variableCurve : realize Polynomial.X ∈ rationalCurves := ⟨Polynomial.X, by simp⟩
    refine map_mem_closure₂ (f := (· * ·)) continuous_mul previous (subset_closure variableCurve) ?_
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    exact ⟨p*q, by simp⟩
abbrev RationalCoefficientApproximation := p092_l21

theorem example_2_3_13_iii : rationalCurves.Countable ∧ Dense rationalCurves := by
  letI := rationalPolynomialCount
  refine ⟨countable_range _, fun f => ?_⟩
  have nearby : f ∈ closure (range realize) := by
    rw [Metric.mem_closure_iff]
    intro ε positive
    obtain ⟨p, error⟩ := exists_polynomial_near_continuousMap 0 1 f ε positive
    exact ⟨_, mem_range_self p, by rw [dist_comm, dist_eq_norm]; exact error⟩
  exact closure_minimal (range_subset_iff.mpr p092_l21) isClosed_closure nearby
abbrev DenseRationalPolynomials := example_2_3_13_iii

theorem example_2_3_13_iv (unit : UnitDiscrete X) (D : Set X) : Dense D ↔ D = univ := by
  rw [dense_iff_closure_eq, (example_2_1_22_iv unit D).closure_eq]
abbrev DiscreteDensity := @example_2_3_13_iv

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]
def headSum (p : ℝ≥0∞) (n : ℕ) (v : Fin n → ℝ) : PowerSpace ℝ p :=
  ∑ i : Fin n, lp.single p i.val (v i)
def rationalHeads (p : ℝ≥0∞) := ⋃ n : ℕ,
  range (fun v : Fin n → ℚ => headSum p n fun i => (v i : ℝ))

theorem example_2_3_13_v (finite : p ≠ ∞) :
    (rationalHeads p).Countable ∧ Dense (rationalHeads p) := by
  refine ⟨countable_iUnion fun _ => countable_range _, fun x => ?_⟩
  have approximated (n : ℕ) : cutoff n x ∈ closure (rationalHeads p) := by
    have dense : DenseRange (Pi.map (fun _ : Fin n => ((↑) : ℚ → ℝ))) :=
      DenseRange.piMap fun _ => Rat.denseRange_cast
    have continuous : Continuous (headSum p n) := by
      apply continuous_finsetSum
      exact fun i _ => (lp.isometry_single i.val).continuous.comp (continuous_apply i)
    have same : cutoff n x = headSum p n (fun i => x i.val) := by
      unfold cutoff headSum
      rw [Fin.sum_univ_eq_sum_range (fun i => lp.single p i (x i))]
    rw [same]
    refine closure_mono ?_ (mem_closure_image continuous.continuousAt (dense (fun i => x i.val)))
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact mem_iUnion.mpr ⟨n, v, rfl⟩
  have converges : Tendsto (fun n => cutoff n x) atTop (𝓝 x) :=
    (lp.hasSum_single finite x).tendsto_sum_nat
  exact isClosed_closure.mem_of_tendsto converges (Eventually.of_forall approximated)
abbrev DenseRationalHeads := @example_2_3_13_v

theorem example_2_3_13_vi {embed : X → Y} (completion : Chapter01.definition_1_5_1 embed) :
    DenseRange embed := dense_iff_closure_eq.mpr ((p080_l08 embed).mpr completion.2.2)
abbrev DenseInCompletion := @example_2_3_13_vi

theorem definition_2_3_14 (X : Type*) [MetricSpace X] :
    SeparableSpace X ↔ ∃ D : Set X, D.Countable ∧ Dense D :=
  ⟨fun separable => separable.exists_countable_dense, fun witness => ⟨witness⟩⟩
abbrev CountableDenseSubsetTest := @definition_2_3_14
theorem equation_2_1 (X : Type*) [MetricSpace X] [Nonempty X] :
    SeparableSpace X ↔ ∃ u : ℕ → X, ∀ x, ∃ v : ℕ → X,
      (∀ n, v n ∈ range u) ∧ Tendsto v atTop (𝓝 x) := by
  constructor
  · intro separable
    letI := separable
    obtain ⟨u, dense⟩ := exists_dense_seq X
    exact ⟨u, (definition_2_3_12 _).2.mp dense⟩
  · rintro ⟨u, approximate⟩
    exact ⟨⟨_, countable_range u, (definition_2_3_12 _).2.mpr approximate⟩⟩
abbrev DenseSequenceTest := @equation_2_1

theorem example_2_3_15 (finite : p ≠ ∞) (n : ℕ) :
    SeparableSpace ℝ ∧ SeparableSpace (Tuple p n) ∧ SeparableSpace UnitCurve ∧
    SeparableSpace (PowerSpace ℝ p) :=
  ⟨inferInstance, ⟨⟨_, example_2_3_13_ii p n⟩⟩, ⟨⟨_, example_2_3_13_iii⟩⟩,
    ⟨⟨_, example_2_3_13_v finite⟩⟩⟩
abbrev SeparableExamples := @example_2_3_15

theorem p093_l40 (unit : UnitDiscrete X) : SeparableSpace X ↔ Countable X := by
  letI := discreteTopology_iff_forall_isOpen.mpr (example_2_1_6_iii unit)
  exact separableSpace_iff_countable
abbrev DiscreteSeparability := @p093_l40

abbrev SupSequences := PowerSpace ℝ ∞
def binaries := {x : SupSequences | ∀ i, x i = 0 ∨ x i = 1}

theorem p093_l47 (u : ℕ → SupSequences) :
    ∃ x ∈ binaries, ∀ n, x n ≠ u n n := by
  classical
  let diagonal := fun n => if u n n = 1 then (0 : ℝ) else 1
  have bounded : Memℓp diagonal ∞ := by
    apply memℓp_infty
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    change ‖diagonal n‖ ≤ 1
    unfold diagonal; split <;> simp
  refine ⟨⟨diagonal, bounded⟩, fun n => ?_, fun n => ?_⟩
  · change diagonal n = 0 ∨ diagonal n = 1
    unfold diagonal; split <;> simp
  · change diagonal n ≠ u n n
    unfold diagonal
    split
    · rename_i one
      exact fun equal => zero_ne_one (equal.trans one)
    · rename_i notOne
      exact fun equal => notOne equal.symm
abbrev BinaryDiagonal := p093_l47

theorem p094_l01 : ¬binaries.Countable := by
  intro small
  obtain ⟨x, binary, _⟩ := p093_l47 (fun _ => 0)
  obtain ⟨u, covers⟩ := small.exists_eq_range ⟨x, binary⟩
  obtain ⟨y, member, differs⟩ := p093_l47 u
  rw [covers] at member
  obtain ⟨n, rfl⟩ := member
  exact differs n rfl
abbrev UncountablyManyBinarySequences := p094_l01

theorem p094_l06 {x y : SupSequences} (left : x ∈ binaries) (right : y ∈ binaries)
    (different : x ≠ y) : dist x y = 1 := by
  rw [dist_eq_norm]
  apply le_antisymm
  · refine lp.norm_le_of_forall_le zero_le_one fun i => ?_
    rcases left i with zero | one <;> rcases right i with zero' | one' <;> simp [*]
  · obtain ⟨i, distinct⟩ : ∃ i, x i ≠ y i := by
      by_contra! equal; exact different (Subtype.ext (funext equal))
    refine le_trans ?_ (lp.norm_apply_le_norm (by simp : (∞ : ℝ≥0∞) ≠ 0) (x-y) i)
    rcases left i with zero | one <;> rcases right i with zero' | one' <;> simp_all
abbrev BinarySeparation := @p094_l06

theorem p093_l42 : ¬SeparableSpace SupSequences := by
  intro separable
  letI := separable
  letI : SeparableSpace binaries := proposition_2_3_16 binaries
  have unit : UnitDiscrete binaries := fun x y distinct =>
    p094_l06 x.property y.property (fun equal => distinct (Subtype.ext equal))
  exact p094_l01 ((p093_l40 unit).mp inferInstance)
abbrev NonseparableBoundedSequences := p093_l42

end Vasudeva.MetricSpaces.Chapter02
