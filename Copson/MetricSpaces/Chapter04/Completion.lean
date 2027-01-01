import Copson.MetricSpaces.Chapter04.Sequences
import Mathlib.Data.Setoid.Basic
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Topology.MetricSpace.Completion

noncomputable section
open Metric Set Filter Topology UniformSpace
namespace Copson.MetricSpaces.Chapter04

theorem p057_l32 : ¬CompleteSpace ℚ ∧ CompleteSpace ℝ := ⟨p054_l16, inferInstance⟩
abbrev RationalAndRealCompleteness := p057_l32

def p057_l34 : ℚ ≃+* (Rat.castHom ℝ).fieldRange :=
  (Rat.castHom ℝ).rangeRestrictFieldEquiv
abbrev RationalSubfieldEquivalence := p057_l34

theorem p058_l02 : Isometry (fun q : ℚ => (q : ℝ)) ∧ DenseRange (fun q : ℚ => (q : ℝ)) :=
  ⟨rationalIsometry, Rat.denseRange_cast⟩
abbrev RationalIsometricDenseEmbedding := p058_l02

variable {X : Type*} [MetricSpace X]

abbrev p058_l07 (X : Type*) [MetricSpace X] := {u : ℕ → X // CauchySeq u}
abbrev Representatives := p058_l07

def p058_l09 (u v : Representatives X) :=
  Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 0)
abbrev Asymptotic (u v : Representatives X) := p058_l09 u v

def represented (u : Representatives X) : Completion X :=
  letI : Nonempty (Completion X) := ⟨(u.val 0 : Completion X)⟩
  limUnder atTop (fun n => (u.val n : Completion X))

theorem p060_l06 (u : Representatives X) :
    Tendsto (fun n => (u.val n : Completion X)) atTop (𝓝 (represented u)) :=
  ((isometryCauchy Completion.coe_isometry u.val).mpr u.property).tendsto_limUnder
abbrev EmbeddedTermsApproachClass := @p060_l06

theorem p059_l12 (u v : Representatives X) :
    Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 (dist (represented u) (represented v))) := by
  simpa only [Completion.dist_eq] using (p060_l06 u).dist (p060_l06 v)
abbrev CompletionDistanceLimit := @p059_l12

lemma represented_eq_iff (u v : Representatives X) :
    represented u = represented v ↔ Asymptotic u v := by
  constructor
  · intro same
    simpa only [Asymptotic, p058_l09, same, dist_self] using p059_l12 u v
  · exact fun vanishes => eq_of_dist_eq_zero (tendsto_nhds_unique (p059_l12 u v) vanishes)

theorem p058_l11 (u : Representatives X) (offset : ℕ) :
    Asymptotic u ⟨fun n => u.val (n + offset), (cauchySeq_shift offset).mpr u.property⟩ := by
  apply (represented_eq_iff _ _).mp
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat offset).mpr (p060_l06 u)) (p060_l06 _)
abbrev ShiftEquivalent := @p058_l11

def constantRepresentative (x : X) : Representatives X :=
  ⟨fun _ => x, tendsto_const_nhds.cauchySeq⟩

theorem p058_l12 (u : Representatives X) (x : X) :
    Asymptotic u (constantRepresentative x) ↔ Tendsto u.val atTop (𝓝 x) :=
  tendsto_iff_dist_tendsto_zero.symm
abbrev ConstantClassTest := @p058_l12

theorem p058_l13 (X : Type*) [MetricSpace X] : Equivalence (Asymptotic (X := X)) :=
  ⟨fun u => (represented_eq_iff _ _).mp rfl,
    fun {u v} same => (represented_eq_iff _ _).mp ((represented_eq_iff _ _).mpr same).symm,
    fun {u v w} left right => (represented_eq_iff _ _).mp
      (((represented_eq_iff _ _).mpr left).trans ((represented_eq_iff _ _).mpr right))⟩
abbrev AsymptoticEquivalence := p058_l13

theorem p061_l09 (points : ℕ → Completion X) (errors : ℕ → ℝ) (positive : ∀ n, 0 < errors n) :
    ∃ originals : ℕ → X, ∀ n, dist (originals n : Completion X) (points n) < errors n := by
  have available (n : ℕ) : ∃ x : X, dist (x : Completion X) (points n) < errors n := by
    obtain ⟨_, ⟨x, rfl⟩, near⟩ := Metric.mem_closure_iff.mp
      (Completion.denseRange_coe (points n)) _ (positive n)
    exact ⟨x, by rwa [dist_comm]⟩
  choose originals near using available
  exact ⟨originals, near⟩
abbrev ChooseOriginalApproximations := @p061_l09

def p058_l14 (X : Type*) [MetricSpace X] :
    Quotient (Setoid.ker (represented (X := X))) ≃ Completion X := by
  refine Setoid.quotientKerEquivOfSurjective represented ?_
  intro point
  obtain ⟨terms, close⟩ := p061_l09 (fun _ => point) (fun n => 1 / ((n : ℝ) + 1))
    (fun _ => by positivity)
  have converges : Tendsto (fun n => (terms n : Completion X)) atTop (𝓝 point) :=
    tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => dist_nonneg) (fun n => (close n).le))
  let u : Representatives X :=
    ⟨terms, (isometryCauchy Completion.coe_isometry terms).mp converges.cauchySeq⟩
  exact ⟨u, tendsto_nhds_unique (p060_l06 u) converges⟩
abbrev SequenceQuotientEquivalence := p058_l14

theorem p058_l18 (u : Representatives X) (x : X) :
    represented u = (x : Completion X) ↔ Tendsto u.val atTop (𝓝 x) := by
  rw [Completion.coe_isometry.tendsto_nhds_iff]
  exact ⟨fun same => same ▸ p060_l06 u, fun converges => tendsto_nhds_unique (p060_l06 u) converges⟩
abbrev OriginalPointClass := @p058_l18

theorem p058_l23 (u : Representatives X) :
    represented u ∉ range ((↑) : X → Completion X) ↔ ¬∃ x, Tendsto u.val atTop (𝓝 x) := by
  simp only [mem_range, ← p058_l18, eq_comm]
abbrev NewPointClass := @p058_l23

theorem p058_l28 (u v : Representatives X) (m n : ℕ) :
    |dist (u.val m) (v.val m) - dist (u.val n) (v.val n)| ≤
      dist (u.val m) (u.val n) + dist (v.val m) (v.val n) := p053_l20 _ _ _ _
abbrev RepresentativeDistanceVariation := @p058_l28

theorem p058_l34 (u v : Representatives X) :
    CauchySeq (fun n => dist (u.val n) (v.val n)) ∧
    ∃ limit, Tendsto (fun n => dist (u.val n) (v.val n)) atTop (𝓝 limit) :=
  ⟨(p059_l12 u v).cauchySeq, _, p059_l12 u v⟩
abbrev RepresentativeDistancesConverge := @p058_l34

theorem p059_l03 {u v otherU otherV : Representatives X}
    (left : Asymptotic u otherU) (right : Asymptotic v otherV) :
    Tendsto (fun n => dist (otherU.val n) (otherV.val n)) atTop
      (𝓝 (dist (represented u) (represented v))) := by
  rw [(represented_eq_iff _ _).mpr left, (represented_eq_iff _ _).mpr right]
  exact p059_l12 _ _
abbrev IndependentOfRepresentatives := @p059_l03

theorem p059_l13 (x y : X) : dist (x : Completion X) (y : Completion X) = dist x y :=
  Completion.dist_eq x y
abbrev EmbeddedDistance := @p059_l13

theorem p059_l17 (X : Type*) [MetricSpace X] :
    Chapter02.IsMetric (dist : Completion X → Completion X → ℝ) := Chapter02.p025_l13
abbrev CompletionMetric := p059_l17

theorem p059_l18 (u v : Representatives X) :
    dist (represented u) (represented v) = 0 ↔ Asymptotic u v :=
  dist_eq_zero.trans (represented_eq_iff _ _)
abbrev ZeroDistanceClassCriterion := @p059_l18

theorem p059_l23 (a b : Completion X) : dist a b = dist b a := dist_comm _ _
abbrev CompletionSymmetry := @p059_l23

theorem p059_l26 (a b c : Completion X) : dist b c ≤ dist a b + dist a c :=
  dist_triangle_left _ _ _
abbrev CompletionTriangle := @p059_l26

abbrev p059_l29 (X : Type*) [MetricSpace X] := range ((↑) : X → Completion X)
abbrev OriginalCopy := p059_l29

def p059_l30 (X : Type*) [MetricSpace X] : X ≃ᵢ OriginalCopy X :=
  Completion.coe_isometry.isometryEquivOnRange
abbrev OriginalCopyIsometry := p059_l30

theorem p060_l02 (X : Type*) [MetricSpace X] : Dense (OriginalCopy X) :=
  Completion.denseRange_coe
abbrev DenseOriginalCopy := p060_l02

theorem p060_l09 (u : Representatives X) (k : ℕ) :
    Tendsto (fun n => dist (u.val n) (u.val k)) atTop
      (𝓝 (dist (represented u) (u.val k : Completion X))) := by
  simpa only [Completion.dist_eq] using
    (p060_l06 u).dist (tendsto_const_nhds (x := (u.val k : Completion X)))
abbrev DistanceToEmbeddedTerm := @p060_l09

theorem p060_l10 (u : Representatives X) {ε : ℝ} (positive : 0 < ε) :
    ∃ start, ∀ k ≥ start, dist (represented u) (u.val k : Completion X) ≤ ε := by
  obtain ⟨start, bound⟩ := Metric.cauchySeq_iff.mp u.property ε positive
  exact ⟨start, fun k late => le_of_tendsto (p060_l09 u k)
    ((eventually_ge_atTop start).mono fun n later => (bound n later k late).le)⟩
abbrev EmbeddedTailDistanceBound := @p060_l10

theorem p060_l15 {point : Completion X} (newPoint : point ∉ OriginalCopy X) :
    AccPt point (𝓟 (OriginalCopy X)) := by
  apply (Chapter03.p038_l20 _ _).mpr
  exact ⟨p060_l02 X point, fun isolated => newPoint (Chapter03.isolatedMember isolated)⟩
abbrev NewPointsAreAccumulationPoints := @p060_l15

theorem p060_l22 {terms : ℕ → X} (cauchy : CauchySeq (fun n => (terms n : Completion X))) :
    ∃ proof : CauchySeq terms,
      Tendsto (fun n => (terms n : Completion X)) atTop (𝓝 (represented ⟨terms, proof⟩)) :=
  ⟨(isometryCauchy Completion.coe_isometry _).mp cauchy, p060_l06 _⟩
abbrev OriginalCopyCauchyLimit := @p060_l22

theorem p061_l11 {points : ℕ → Completion X} {originals : ℕ → X} {ε : ℝ}
    (near : ∀ n, dist (originals n : Completion X) (points n) < ε)
    {m n : ℕ} (close : dist (points m) (points n) < ε) :
    dist (originals m) (originals n) < 3 * ε ∧
      dist (originals m : Completion X) (points n) < 2 * ε := by
  rw [← p059_l13]
  constructor
  · apply lt_of_le_of_lt (dist_triangle4 _ (points m) (points n) _)
    rw [dist_comm (points n)]
    linarith [near m, near n]
  · linarith [dist_triangle (originals m : Completion X) (points m) (points n), near m]
abbrev FixedToleranceBounds := @p061_l11

theorem p061_l12_counterexample :
    let originals : ℕ → ℝ := fun n => if n % 2 = 0 then 0 else 1
    CauchySeq (fun _ : ℕ => ((0 : ℝ) : Completion ℝ)) ∧
      (∀ n, dist (originals n : Completion ℝ) ((0 : ℝ) : Completion ℝ) < 2) ∧
      ¬CauchySeq originals := by
  intro originals
  refine ⟨tendsto_const_nhds.cauchySeq, fun n => ?_, fun cauchy => ?_⟩
  · rw [Completion.dist_eq, Real.dist_eq]
    unfold originals
    split <;> norm_num
  · obtain ⟨start, bound⟩ := Metric.cauchySeq_iff.mp cauchy 1 one_pos
    have impossible := bound (2 * start) (by omega) (2 * start + 1) (by omega)
    norm_num [originals, Real.dist_eq, Nat.add_mod] at impossible
abbrev FixedToleranceDoesNotEnsureCauchy := p061_l12_counterexample

theorem p061_l16 {points : ℕ → Completion X} {originals : ℕ → X} {ε : ℝ}
    (near : ∀ n, dist (originals n : Completion X) (points n) < ε)
    {n : ℕ} (tail : ∀ m > n, dist (points m) (points n) < ε)
    {limit : Completion X} (converges : Tendsto (fun m => (originals m : Completion X))
      atTop (𝓝 limit)) : dist limit (points n) ≤ 2 * ε :=
  le_of_tendsto (converges.dist tendsto_const_nhds)
    ((eventually_gt_atTop n).mono fun m later => (p061_l11 near (tail m later)).2.le)
abbrev FixedToleranceLimitBound := @p061_l16

theorem p061_l17_counterexample :
    let approximants := fun _ : ℕ => ((1 : ℝ) : Completion ℝ)
    let points := fun _ : ℕ => ((0 : ℝ) : Completion ℝ)
    CauchySeq points ∧ (∀ n, dist (approximants n) (points n) < 2) ∧
      Tendsto approximants atTop (𝓝 ((1 : ℝ) : Completion ℝ)) ∧
      ¬Tendsto points atTop (𝓝 ((1 : ℝ) : Completion ℝ)) := by
  intro approximants points
  refine ⟨tendsto_const_nhds.cauchySeq, fun n => ?_, tendsto_const_nhds, fun converges => ?_⟩
  · norm_num [approximants, points, Completion.dist_eq, Real.dist_eq]
  · have zero : Tendsto points atTop (𝓝 ((0 : ℝ) : Completion ℝ)) := tendsto_const_nhds
    exact zero_ne_one (Completion.coe_isometry.injective (tendsto_nhds_unique zero converges))
abbrev FixedToleranceCanChangeTheLimit := p061_l17_counterexample

-- The distance bound shrinks with the index because of Errata Copson-018.
theorem p061_l12_corrected {points : ℕ → Completion X} (cauchy : CauchySeq points) :
    ∃ originals : ℕ → X, CauchySeq originals ∧
      (∀ n, dist (originals n : Completion X) (points n) < 1 / ((n : ℝ) + 1)) ∧
      ∃ point, Tendsto (fun n => (originals n : Completion X)) atTop (𝓝 point) ∧
        Tendsto points atTop (𝓝 point) := by
  obtain ⟨originals, close⟩ := p061_l09 points (fun n => 1 / ((n : ℝ) + 1)) (fun _ => by positivity)
  obtain ⟨point, converges⟩ := cauchySeq_tendsto_of_complete cauchy
  have tends : Tendsto (fun n => (originals n : Completion X)) atTop (𝓝 point) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have upper := tendsto_one_div_add_atTop_nhds_zero_nat.add
      (tendsto_iff_dist_tendsto_zero.mp converges)
    rw [zero_add] at upper
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
      (fun _ => dist_nonneg) fun n =>
        (dist_triangle _ (points n) _).trans (add_le_add (close n).le le_rfl)
  exact ⟨originals, (isometryCauchy Completion.coe_isometry _).mp tends.cauchySeq,
    close, point, tends, converges⟩
abbrev VanishingErrorsGiveCommonLimit := @p061_l12_corrected

theorem p060_l18 (X : Type*) [MetricSpace X] : CompleteSpace (Completion X) := inferInstance
abbrev CompleteSequenceClassSpace := p060_l18

end Copson.MetricSpaces.Chapter04
