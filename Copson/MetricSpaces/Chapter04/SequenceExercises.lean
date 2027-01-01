import Copson.MetricSpaces.Chapter04.Spaces
import Mathlib.Analysis.PSeries

noncomputable section
open Filter Set Topology
open scoped ENNReal
namespace Copson.MetricSpaces.Chapter04
open Chapter02

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

theorem exercise_4_1_i {A : Set X} (complete : CompleteSpace A) : IsClosed A :=
  (completeSpace_coe_iff_isComplete.mp complete).isClosed
abbrev CompleteSubspacesAreClosed := @exercise_4_1_i

theorem exercise_4_1_ii [CompleteSpace X] {F : Set X} (closed : IsClosed F) :
    CompleteSpace F := completeSpace_coe_iff_isComplete.mpr closed.isComplete
abbrev ClosedSubspacesAreComplete := @exercise_4_1_ii

theorem exercise_4_2 : CompleteSpace (ℝ × ℝ) ∧
    ∀ x y : ℝ × ℝ, dist x y = max |x.1 - y.1| |x.2 - y.2| :=
  ⟨inferInstance, fun x y => by simp only [Prod.dist_eq, Real.dist_eq]⟩
abbrev CompleteMaximumPlane := exercise_4_2

abbrev FiniteSequences := {x : SquareSequences ℝ // {i | x i ≠ 0}.Finite}

theorem exercise_4_3_carrier (x : ℕ → ℝ) (finite : {i | x i ≠ 0}.Finite) : Memℓp x 2 :=
  (memℓp_zero finite).of_exponent_ge bot_le
abbrev FiniteSupportIsSquareSummable := exercise_4_3_carrier

theorem exercise_4_3_i :
    IsMetric (fun x y : FiniteSequences => Real.sqrt (∑' i, (x.val i - y.val i) ^ 2)) := by
  have formula (x y : FiniteSequences) :
      dist x y = Real.sqrt (∑' i, (x.val i - y.val i) ^ 2) := by
    simp only [Subtype.dist_eq, p062_l04, Real.norm_eq_abs, sq_abs]
  simp only [← formula]
  exact p025_l13
abbrev FiniteSupportQuadraticMetric := exercise_4_3_i

def harmonicVector : SquareSequences ℝ := by
  refine ⟨fun i => 1 / ((i : ℝ) + 1), memℓp_gen ?_⟩
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, div_pow, one_pow]
    using (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)

def harmonicPartial (n : ℕ) : SquareSequences ℝ :=
  ∑ i ∈ Finset.range (n + 1), lp.single 2 i (harmonicVector i)

theorem exercise_4_3_terms (n i : ℕ) :
    harmonicPartial n i = if i ≤ n then 1 / ((i : ℝ) + 1) else 0 := by
  rw [harmonicPartial, lp.coeFn_sum]
  refine (Finset.sum_apply (M := fun _ : ℕ => ℝ) i (Finset.range (n + 1))
    (fun j => Pi.single j (harmonicVector j))).trans ?_
  simp only [Finset.sum_pi_single, Finset.mem_range, Nat.lt_succ_iff, harmonicVector]
abbrev HarmonicTruncationCoordinates := exercise_4_3_terms

def truncatedHarmonic (n : ℕ) : FiniteSequences :=
  ⟨harmonicPartial n, (finite_Iic n).subset fun i nonzero => by
    by_contra outside
    exact nonzero ((exercise_4_3_terms n i).trans (if_neg outside))⟩

lemma harmonicLimit : Tendsto (Subtype.val ∘ truncatedHarmonic) atTop (𝓝 harmonicVector) :=
  (tendsto_add_atTop_iff_nat 1).mpr
    (lp.hasSum_single (by simp : (2 : ℝ≥0∞) ≠ ∞) harmonicVector).tendsto_sum_nat

theorem exercise_4_3_ii : CauchySeq truncatedHarmonic :=
  (isometryCauchy isometry_subtype_coe _).mp harmonicLimit.cauchySeq
abbrev HarmonicTruncationsCauchy := exercise_4_3_ii

theorem exercise_4_3_iii : ¬CompleteSpace FiniteSequences := by
  intro complete
  obtain ⟨limit, converges⟩ := (p054_l27 _).mp complete _ exercise_4_3_ii
  have same : limit.val = harmonicVector :=
    tendsto_nhds_unique (isometry_subtype_coe.tendsto_nhds_iff.mp converges) harmonicLimit
  apply Set.infinite_univ (α := ℕ)
  refine limit.property.subset fun i _ => ?_
  change limit.val i ≠ 0
  rw [same]
  change 1 / ((i : ℝ) + 1) ≠ 0
  positivity
abbrev FiniteSupportNotComplete := exercise_4_3_iii

theorem exercise_4_4_i : IsMetric (fun x y : BoundedSequences ℝ => ⨆ i, |x i - y i|) := by
  simpa only [p032_l26, Real.norm_eq_abs] using
    (show IsMetric (fun x y : BoundedSequences ℝ => dist x y) from p025_l13)
abbrev BoundedSequenceSupMetric := exercise_4_4_i

theorem exercise_4_4_ii : CompleteSpace (BoundedSequences ℝ) := inferInstance
abbrev BoundedSequencesComplete := exercise_4_4_ii

def convergentMembers : Set (BoundedSequences ℝ) := {x | ∃ a, Tendsto x atTop (𝓝 a)}

theorem exercise_4_5_carrier {x : ℕ → ℝ} {a : ℝ} (converges : Tendsto x atTop (𝓝 a)) :
    Memℓp x ∞ := by
  obtain ⟨bound, below⟩ := (Chapter01.p022_l12 converges.cauchySeq).2
  apply memℓp_infty
  refine ⟨bound, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (Real.norm_eq_abs _).trans_le (below n).le
abbrev ConvergentSequencesBounded := @exercise_4_5_carrier

theorem exercise_4_5_i : IsMetric (fun x y : convergentMembers => ⨆ i, |x.val i - y.val i|) := by
  simpa only [Subtype.dist_eq, p032_l26, Real.norm_eq_abs] using
    (show IsMetric (fun x y : convergentMembers => dist x y) from p025_l13)
abbrev ConvergentSequenceSupMetric := exercise_4_5_i

theorem exercise_4_5_ii : CompleteSpace convergentMembers := by
  apply exercise_4_1_ii
  apply isClosed_of_closure_subset
  intro x adherent
  apply (Chapter01.p021_l33 x).mpr
  apply Metric.cauchySeq_iff.mpr
  intro ε positive
  have third : 0 < ε / 3 := by positivity
  obtain ⟨y, member, near⟩ := Metric.mem_closure_iff.mp adherent (ε / 3) third
  have close (i : ℕ) : dist (x i) (y i) < ε / 3 := by
    rw [dist_eq_norm] at near ⊢
    exact (lp.norm_apply_le_norm (by simp) (x - y) i).trans_lt near
  obtain ⟨start, bound⟩ := Metric.cauchySeq_iff.mp
    ((Chapter01.p021_l33 y).mp member) (ε / 3) third
  refine ⟨start, fun m lateM n lateN => ?_⟩
  apply lt_of_le_of_lt (dist_triangle4 _ (y m) (y n) _)
  rw [dist_comm (y n) (x n)]
  linarith [close m, close n, bound m lateM n lateN]
abbrev ConvergentSequencesComplete := exercise_4_5_ii

theorem exercise_4_12_metric (x y : X × Y) :
    dist x y = max (dist x.1 y.1) (dist x.2 y.2) := Prod.dist_eq
abbrev PairMaximumDistance := @exercise_4_12_metric

theorem exercise_4_12_i (terms : ℕ → X × Y) (x : X) (y : Y) :
    Tendsto terms atTop (𝓝 (x, y)) ↔
      Tendsto (fun n => (terms n).1) atTop (𝓝 x) ∧
      Tendsto (fun n => (terms n).2) atTop (𝓝 y) :=
  ⟨fun converges => ⟨converges.fst_nhds, converges.snd_nhds⟩, fun both => both.1.prodMk_nhds both.2⟩
abbrev ProductLimitCoordinates := @exercise_4_12_i

theorem exercise_4_12_ii (terms : ℕ → X × Y) :
    CauchySeq terms ↔ CauchySeq (fun n => (terms n).1) ∧ CauchySeq (fun n => (terms n).2) :=
  ⟨fun cauchy => ⟨uniformContinuous_fst.comp_cauchySeq cauchy,
    uniformContinuous_snd.comp_cauchySeq cauchy⟩, fun both => both.1.prodMk both.2⟩
abbrev ProductCauchyCoordinates := @exercise_4_12_ii

theorem exercise_4_12_iii_counterexample :
    CompleteSpace (Empty × ℚ) ∧ ¬CompleteSpace ℚ :=
  ⟨Metric.complete_of_cauchySeq_tendsto fun terms _ => (terms 0).1.elim, p054_l16⟩
abbrev EmptyProductHidesIncompleteFactor := exercise_4_12_iii_counterexample

-- Empty alternatives added because of Errata Copson-013.
theorem exercise_4_12_iii_corrected (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    CompleteSpace (X × Y) ↔ IsEmpty X ∨ IsEmpty Y ∨ (CompleteSpace X ∧ CompleteSpace Y) := by
  rcases isEmpty_or_nonempty X with emptyX | inhabitedX
  · exact iff_of_true (Metric.complete_of_cauchySeq_tendsto fun terms _ =>
      isEmptyElim (terms 0).1) (.inl emptyX)
  rcases isEmpty_or_nonempty Y with emptyY | inhabitedY
  · exact iff_of_true (Metric.complete_of_cauchySeq_tendsto fun terms _ =>
      isEmptyElim (terms 0).2) (.inr (.inl emptyY))
  rw [completeSpace_prod_of_nonempty]
  refine ⟨fun complete => .inr (.inr complete), ?_⟩
  rintro (emptyX | emptyY | complete)
  · exact (emptyX.false (Classical.choice inhabitedX)).elim
  · exact (emptyY.false (Classical.choice inhabitedY)).elim
  · exact complete
abbrev ExactProductCompleteness := exercise_4_12_iii_corrected

end Copson.MetricSpaces.Chapter04
