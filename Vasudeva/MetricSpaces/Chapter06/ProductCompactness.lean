import Vasudeva.MetricSpaces.Chapter06.Cylinders
import Vasudeva.MetricSpaces.Chapter05.Nets

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter06
open Set Filter Metric Topology Chapter05

lemma completeFactors {ι : Type*} {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    [∀ i, Nonempty (Y i)] [CompleteSpace (∀ i, Y i)] (j : ι) : CompleteSpace (Y j) := by
  classical
  apply Metric.complete_of_cauchySeq_tendsto
  intro u cauchy
  let base : ∀ i, Y i := fun i => Classical.arbitrary (Y i)
  let lift := fun n => Function.update base j (u n)
  have lifted : CauchySeq lift := by
    letI : Nonempty ι := ⟨j⟩
    change Cauchy (map lift atTop)
    rw [cauchy_pi_iff]
    intro i
    rw [map_map]
    change CauchySeq (fun n => lift n i)
    by_cases same : i = j
    · subst i
      simpa [lift] using cauchy
    · have constant : (fun n => lift n i) = fun _ : ℕ => base i := by
        funext n
        exact Function.update_of_ne same _ _
      rw [constant]
      exact (tendsto_const_nhds (x := base i)).cauchySeq
  obtain ⟨x, tends⟩ := cauchySeq_tendsto_of_complete lifted
  exact ⟨x j, by simpa [lift] using tendsto_pi_nhds.mp tends j⟩

lemma boundedFactors {ι : Type*} {Y : ι → Type*} [∀ i, MetricSpace (Y i)]
    [∀ i, Nonempty (Y i)] (bounded : TotallyBounded (univ : Set (∀ i, Y i))) (j : ι) :
    TotallyBounded (univ : Set (Y j)) := by
  have image := bounded.image (Pi.uniformContinuous_proj Y j)
  rw [image_univ, (Function.surjective_eval j).range_eq] at image
  exact image

variable {X : ℕ → Type*} [∀ i, MetricSpace (X i)] [∀ i, Nonempty (X i)]
    (bounded : UnitDiameters X)

theorem proposition_6_3_5 :
    letI := productMetric bounded
    CompleteSpace (∀ i, X i) ↔ ∀ i, CompleteSpace (X i) := by
  constructor
  · intro complete
    letI := complete
    exact completeFactors
  · intro complete
    letI := complete
    infer_instance
abbrev CompleteExactlyWhenFactorsComplete := @proposition_6_3_5

theorem p218_l35 (base : ∀ i, X i) (j : ℕ) :
    letI := productMetric bounded
    (∀ i, IsClosed (p209_l40 i ({base i} : Set (X i)))) ∧
      IsClosed {x : ∀ i, X i | ∀ i, i ≠ j → x i = base i} := by
  refine ⟨fun i => isClosed_singleton.preimage (continuous_apply i), ?_⟩
  have form : {x : ∀ i, X i | ∀ i, i ≠ j → x i = base i} =
      ⋂ i, ⋂ _ : i ≠ j, p209_l40 i ({base i} : Set (X i)) := by
    ext x
    simp [p209_l40, p208_l27]
  rw [form]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_singleton.preimage (continuous_apply i)
abbrev ClosedCoordinateSlices := @p218_l35

theorem p218_l41_complete (base : ∀ i, X i) (j : ℕ) :
    letI := productMetric bounded
    CompleteSpace (∀ i, X i) → IsComplete {x : ∀ i, X i | ∀ i, i ≠ j → x i = base i} := by
  intro complete
  letI := complete
  exact (p218_l35 base j).2.isComplete
abbrev ClosedFactorSliceIsComplete := @p218_l41_complete

theorem p218_l41 (base : ∀ i, X i) (j : ℕ) :
    Set.BijOn (Function.update base j) univ {x | ∀ i, i ≠ j → x i = base i} := by
  refine ⟨fun a _ i different => Function.update_of_ne different _ _, ?_, ?_⟩
  · intro a _ b _ same
    simpa using congrFun same j
  · intro x member
    refine ⟨x j, mem_univ _, funext fun i => ?_⟩
    by_cases same : i = j
    · subst i; simp
    · rw [Function.update_of_ne same, member i same]
abbrev ParametrizeSingleFreeFactor := @p218_l41

theorem p219_l16 (i : ℕ) {ε δ : ℝ} (small : 2 ^ (i+1) * δ < ε)
    {A : Set (∀ j, X j)} :
    letI := productMetric bounded
    p180_l47 δ A → p180_l47 ε (p208_l27 i '' A) := by
  letI := productMetric bounded
  rintro ⟨finite, positive, covers⟩
  refine ⟨finite.image _, lt_trans (by positivity) small, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Function.surjective_eval (β := X) i y
  obtain ⟨a, member, near⟩ := covers x
  exact ⟨_, mem_image_of_mem _ member, (p216_l50 bounded a x i).trans_lt
    ((mul_lt_mul_of_pos_left near (by positivity : (0:ℝ) < 2 ^ (i+1))).trans small)⟩
abbrev ProjectFiniteNet := @p219_l16

theorem p219_l32 (each : ∀ i, TotallyBounded (univ : Set (X i))) (u : ℕ → ∀ i, X i) :
    ∃ rows : ℕ → ℕ → ℕ, (∀ i, StrictMono (rows i)) ∧
      (∀ i, ∃ step : ℕ → ℕ, StrictMono step ∧ rows (i+1) = rows i ∘ step) ∧
      ∀ i, CauchySeq (fun k => u (rows i k) i) := by
  have extract (i : ℕ) (indices : ℕ → ℕ) :
      ∃ step : ℕ → ℕ, StrictMono step ∧ CauchySeq (fun k => u (indices (step k)) i) :=
    (theorem_5_1_12 _).mp (each i) (fun k => u (indices k) i) fun _ => mem_univ _
  choose take increasing cauchy using extract
  let rows : ℕ → ℕ → ℕ := Nat.rec (motive := fun _ => ℕ → ℕ) (take 0 id)
    (fun i prior => prior ∘ take (i+1) prior)
  refine ⟨rows, ?_, fun i => ⟨_, increasing (i+1) (rows i), rfl⟩, ?_⟩
  · intro i
    induction i with
    | zero => exact increasing 0 id
    | succ i prior => exact prior.comp (increasing (i+1) (rows i))
  · intro i
    cases i with
    | zero => exact cauchy 0 id
    | succ i => exact cauchy (i+1) (rows i)
abbrev NestedCoordinateExtractions := @p219_l32

theorem p219_l39 (u : ℕ → ∀ i, X i) (rows : ℕ → ℕ → ℕ)
    (increasing : ∀ i, StrictMono (rows i))
    (nested : ∀ i, ∃ step : ℕ → ℕ, StrictMono step ∧ rows (i+1) = rows i ∘ step)
    (cauchy : ∀ i, CauchySeq (fun k => u (rows i k) i)) :
    let diagonal := fun k => rows k k
    StrictMono diagonal ∧ (∀ i k, i ≤ k → ∃ j ≥ k, diagonal k = rows i j) ∧
      ∀ i, CauchySeq (fun k => u (diagonal k) i) := by
  intro diagonal
  have later (i k : ℕ) (order : i ≤ k) : ∀ m, ∃ j ≥ m, rows k m = rows i j := by
    induction k, order using Nat.le_induction with
    | base => exact fun m => ⟨m, le_rfl, rfl⟩
    | succ k _ previous =>
      obtain ⟨step, strict, identity⟩ := nested k
      intro m
      obtain ⟨j, large, equal⟩ := previous (step m)
      exact ⟨j, (strict.id_le m).trans large, by rw [identity]; exact equal⟩
  refine ⟨strictMono_nat_of_lt_succ ?_, fun i k order => later i k order k, fun i =>
    Metric.cauchySeq_iff.mpr ?_⟩
  · intro k
    obtain ⟨j, large, equal⟩ := later k (k+1) (Nat.le_succ _) (k+1)
    exact (increasing k (show k < j by omega)).trans_eq equal.symm
  · intro ε positive
    obtain ⟨N, near⟩ := Metric.cauchySeq_iff.mp (cauchy i) ε positive
    refine ⟨max i N, fun m firstLate n secondLate => ?_⟩
    obtain ⟨firstIndex, firstBound, left⟩ := later i m (by omega) m
    obtain ⟨secondIndex, secondBound, right⟩ := later i n (by omega) n
    dsimp only [diagonal]
    rw [left, right]
    exact near firstIndex (by omega) secondIndex (by omega)
abbrev DiagonalCauchyInEveryCoordinate := @p219_l39

include bounded in
theorem proposition_6_3_6 :
    letI := productMetric bounded
    TotallyBounded (univ : Set (∀ i, X i)) ↔ ∀ i, TotallyBounded (univ : Set (X i)) := by
  letI := productMetric bounded
  refine ⟨boundedFactors, fun each => (theorem_5_1_12 _).mpr ?_⟩
  intro u _
  obtain ⟨rows, increasing, nested, cauchy⟩ := p219_l32 each u
  obtain ⟨strict, _, limits⟩ := p219_l39 u rows increasing nested cauchy
  exact ⟨_, strict, (proposition_6_3_4_cauchy (u ∘ fun k => rows k k)).mpr limits⟩
abbrev TotallyBoundedExactlyWhenFactorsAre := @proposition_6_3_6

include bounded in
theorem theorem_6_3_7 :
    letI := productMetric bounded
    CompactSpace (∀ i, X i) ↔ ∀ i, CompactSpace (X i) := by
  letI := productMetric bounded
  refine (theorem_5_1_17 (∀ i, X i)).trans
    ((and_congr (proposition_6_3_5 (X := X)) (proposition_6_3_6 bounded)).trans ?_)
  simp only [theorem_5_1_17, forall_and]
abbrev CountableTychonoffCriterion := @theorem_6_3_7

end Vasudeva.MetricSpaces.Chapter06
