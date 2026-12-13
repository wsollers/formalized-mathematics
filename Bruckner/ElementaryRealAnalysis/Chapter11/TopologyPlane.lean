import Bruckner.ElementaryRealAnalysis.Chapter11.Topology
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Topology.Instances.Irrational

/-! §11.3. The four plane examples, the two embedded intervals, and the
classifications requested in Exercise 6. Indices 0 and 1 denote x and y. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter11

open Set Filter

local instance : PerfectSpace (Rn 2) := perfectSpace_of_module ℝ (Rn 2)

abbrev example_11_8_set := {z : Rn 2 | z 1 = 0}

abbrev PlaneXAxis := example_11_8_set

private theorem axisClosed : IsClosed PlaneXAxis :=
  isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1) continuous_const

private theorem axisInterior : interior PlaneXAxis = ∅ := by
  apply interior_eq_empty_iff_dense_compl.mpr
  exact (dense_compl_singleton (0 : ℝ)).preimage
    (PiLp.isOpenMap_apply 2 (fun _ : Fin 2 => ℝ) 1)

private theorem axisUnbounded : ¬ Bornology.IsBounded PlaneXAxis := by
  intro hb
  obtain ⟨M, hM, hsub⟩ := (p675_l06 _).mp hb
  let z : Rn 2 := !₂[M, 0]
  have hz : z ∈ PlaneXAxis := rfl
  have h := Metric.mem_ball.mp (hsub hz)
  rw [dist_zero_right] at h
  have hle := PiLp.norm_apply_le z 0
  change ‖M‖ ≤ ‖z‖ at hle
  rw [Real.norm_of_nonneg hM.le] at hle
  exact h.not_ge hle

theorem example_11_8 :
    ¬ IsOpen PlaneXAxis ∧ IsClosed PlaneXAxis ∧
      (∀ z ∈ PlaneXAxis, AccPt z (principal PlaneXAxis) ∧ z ∈ frontier PlaneXAxis) ∧
      ¬ Bornology.IsBounded PlaneXAxis := by
  have hconv : Convex ℝ PlaneXAxis := by
    intro x hx y hy a b _ _ _
    change x 1 = 0 at hx
    change y 1 = 0 at hy
    change a * x 1 + b * y 1 = 0
    rw [hx, hy, mul_zero, mul_zero, add_zero]
  have hnt : PlaneXAxis.Nontrivial := by
    refine ⟨0, rfl, !₂[1, 0], rfl, fun he => ?_⟩
    exact zero_ne_one (α := ℝ) (congrArg (fun z : Rn 2 => z 0) he)
  refine ⟨?_, axisClosed, ?_, axisUnbounded⟩
  · intro ho
    exact hnt.nonempty.ne_empty (ho.interior_eq.symm.trans axisInterior)
  · intro z hz
    refine ⟨hconv.isPreconnected.preperfect_of_nontrivial hnt z hz, subset_closure hz, ?_⟩
    rw [axisInterior]
    simp

abbrev AxisTopologicalProperties := example_11_8

private theorem notDenseOfBounded {S : Set (Rn 2)} (hb : Bornology.IsBounded S) : ¬ Dense S := by
  intro hd
  have h := hb.closure
  rw [hd.closure_eq] at h
  exact axisUnbounded (h.subset (subset_univ _))

private theorem radiusSq (z : Rn 2) : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private theorem diskTest (z : Rn 2) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.closedBall 0 r ↔ z 0 ^ 2 + z 1 ^ 2 ≤ r ^ 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg z) hr, radiusSq]

private theorem openDiskTest (z : Rn 2) {r : ℝ} (hr : 0 ≤ r) :
    z ∈ Metric.ball 0 r ↔ z 0 ^ 2 + z 1 ^ 2 < r ^ 2 := by
  rw [Metric.mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg z) hr, radiusSq]

private theorem perfectDisk {r : ℝ} (hr : r ≠ 0) :
    Perfect (Metric.closedBall (0 : Rn 2) r) := by
  rw [← closure_ball 0 hr]
  exact Metric.isOpen_ball.perfect_closure

abbrev example_11_9_set := {z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 ≤ 1}

abbrev ClosedUnitDisk := example_11_9_set

private theorem unitDiskEq : ClosedUnitDisk = Metric.closedBall 0 1 := by
  ext z
  change z 0 ^ 2 + z 1 ^ 2 ≤ 1 ↔ z ∈ Metric.closedBall 0 1
  rw [diskTest z zero_le_one, one_pow]

theorem example_11_9 :
    ¬ IsOpen ClosedUnitDisk ∧ IsClosed ClosedUnitDisk ∧
      (∀ z ∈ ClosedUnitDisk, AccPt z (principal ClosedUnitDisk)) ∧
      frontier ClosedUnitDisk = {z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 = 1} ∧
      Bornology.IsBounded ClosedUnitDisk := by
  rw [unitDiskEq]
  have hf : frontier (Metric.closedBall (0 : Rn 2) 1) =
      {z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 = 1} := by
    rw [frontier_closedBall 0 one_ne_zero]
    ext z
    rw [Metric.mem_sphere, dist_zero_right, ← sq_eq_sq₀ (norm_nonneg z) zero_le_one,
      radiusSq, one_pow, mem_setOf]
  refine ⟨?_, Metric.isClosed_closedBall, (perfectDisk one_ne_zero).acc, hf,
    Metric.isBounded_closedBall⟩
  intro ho
  have hempty := isClopen_iff_frontier_eq_empty.mp
    (show IsClopen (Metric.closedBall (0 : Rn 2) 1) from ⟨Metric.isClosed_closedBall, ho⟩)
  rw [hf] at hempty
  have hmem : (!₂[1, 0] : Rn 2) ∈ {z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 = 1} := by
    change (1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num
  exact (show ({z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 = 1}).Nonempty from ⟨_, hmem⟩).ne_empty hempty

abbrev ClosedDiskTopologicalProperties := example_11_9

abbrev example_11_10_set := {z : Rn 2 | ∀ i, z i ∈ range ((↑) : ℚ → ℝ)}

abbrev PlaneRationalGrid := example_11_10_set

private theorem gridDense : Dense PlaneRationalGrid := by
  have h : Dense (Set.pi (Set.univ : Set (Fin 2))
      (fun _ => range ((↑) : ℚ → ℝ)) : Set (Fin 2 → ℝ)) :=
    dense_pi _ fun _ _ => Rat.denseRange_cast
  have hd := h.preimage (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).isOpenMap
  apply hd.mono
  intro z hz i
  exact hz i (mem_univ _)

private theorem gridComplementDense : Dense PlaneRationalGridᶜ := by
  have hd := dense_irrational.preimage (PiLp.isOpenMap_apply 2 (fun _ : Fin 2 => ℝ) 0)
  apply hd.mono
  intro z h hz
  exact h (hz 0)

theorem example_11_10 :
    ¬ IsOpen PlaneRationalGrid ∧ ¬ IsClosed PlaneRationalGrid ∧
      (∀ z : Rn 2, AccPt z (principal PlaneRationalGrid) ∧ z ∈ frontier PlaneRationalGrid) ∧
      ¬ Bornology.IsBounded PlaneRationalGrid := by
  have hi := interior_eq_empty_iff_dense_compl.mpr gridComplementDense
  refine ⟨fun ho => gridDense.nonempty.ne_empty (ho.interior_eq.symm.trans hi), ?_, ?_,
    fun hb => notDenseOfBounded hb gridDense⟩
  · intro hc
    obtain ⟨z, hz⟩ := gridComplementDense.nonempty
    exact hz (hc.closure_subset (gridDense z))
  · intro z
    refine ⟨?_, gridDense z, by rw [hi]; simp⟩
    rw [← mem_derivedSet, ← derivedSet_closure, gridDense.closure_eq]
    exact PerfectSpace.univ_preperfect z (mem_univ _)

abbrev RationalGridTopologicalProperties := example_11_10

/-- The membership clause on PDF 674 cannot be imposed throughout:
the grid omits some of its ambient limit points. -/
theorem p674_l24_obstruction :
    (∃ z : Rn 2, AccPt z (principal PlaneRationalGrid) ∧ z ∉ relDerivedSet PlaneRationalGrid) ∧
    (relDerivedSet PlaneRationalGrid ⊆ PlaneRationalGrid ∧ ¬ IsClosed PlaneRationalGrid) ∧
    closure PlaneRationalGrid ≠ PlaneRationalGrid ∪ relDerivedSet PlaneRationalGrid := by
  obtain ⟨z, hz⟩ := gridComplementDense.nonempty
  refine ⟨⟨z, (example_11_10.2.2.1 z).1, fun h => hz (relDerivedSet_subset h)⟩,
    ⟨relDerivedSet_subset, example_11_10.2.1⟩, ?_⟩
  intro he
  have h := gridDense z
  rw [he] at h
  exact hz (h.elim id (fun h' => relDerivedSet_subset h'))

abbrev MemberOnlyLimitPointsMissClosure := p674_l24_obstruction

abbrev example_11_11_set := {z : Rn 2 | 1 < z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 2}

abbrev HalfOpenPlanarAnnulus := example_11_11_set

private theorem outerRadius : 1 < Real.sqrt 2 := Real.one_lt_sqrt_two

private theorem annulusEq :
    HalfOpenPlanarAnnulus =
      (Metric.closedBall 0 1)ᶜ ∩ Metric.closedBall 0 (Real.sqrt 2) := by
  ext z
  change (1 < z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 2) ↔
    z ∈ (Metric.closedBall 0 1)ᶜ ∩ Metric.closedBall 0 (Real.sqrt 2)
  rw [mem_inter_iff, mem_compl_iff, diskTest z zero_le_one, one_pow, not_le,
    diskTest z (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem annulusClosure :
    closure HalfOpenPlanarAnnulus =
      {z : Rn 2 | 1 ≤ z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 ≤ 2} := by
  let A := (Metric.closedBall (0 : Rn 2) 1)ᶜ
  let K := Metric.closedBall (0 : Rn 2) (Real.sqrt 2)
  have h : closure (A ∩ K) = closure A ∩ K := by
    refine Subset.antisymm (closure_inter_subset.trans
      (inter_subset_inter Subset.rfl Metric.isClosed_closedBall.closure_subset)) ?_
    rintro z ⟨hz, hzK⟩
    by_cases hA : z ∈ A
    · exact subset_closure ⟨hA, hzK⟩
    · have hi : z ∈ Metric.closedBall (0 : Rn 2) 1 := not_not.mp hA
      have hb : z ∈ Metric.ball (0 : Rn 2) (Real.sqrt 2) :=
        Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hi).trans_lt outerRadius)
      exact closure_mono (inter_subset_inter Subset.rfl Metric.ball_subset_closedBall)
        (Metric.isOpen_ball.closure_inter ⟨hz, hb⟩)
  rw [annulusEq]
  change closure (A ∩ K) = _
  rw [h]
  dsimp only [A, K]
  rw [closure_compl, interior_closedBall 0 one_ne_zero]
  ext z
  rw [mem_inter_iff, mem_compl_iff, openDiskTest z zero_le_one, one_pow, not_lt,
    diskTest z (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mem_setOf]

private theorem annulusInterior :
    interior HalfOpenPlanarAnnulus =
      {z : Rn 2 | 1 < z 0 ^ 2 + z 1 ^ 2 ∧ z 0 ^ 2 + z 1 ^ 2 < 2} := by
  rw [annulusEq, interior_inter, Metric.isClosed_closedBall.isOpen_compl.interior_eq,
    interior_closedBall 0 (zero_lt_one.trans outerRadius).ne']
  ext z
  rw [mem_inter_iff, mem_compl_iff, diskTest z zero_le_one, one_pow, not_le,
    openDiskTest z (Real.sqrt_nonneg 2), Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), mem_setOf]

theorem example_11_11 :
    ¬ IsOpen HalfOpenPlanarAnnulus ∧ ¬ IsClosed HalfOpenPlanarAnnulus ∧
      (∀ z : Rn 2, 1 ≤ z 0 ^ 2 + z 1 ^ 2 → z 0 ^ 2 + z 1 ^ 2 ≤ 2 →
        AccPt z (principal HalfOpenPlanarAnnulus)) ∧
      frontier HalfOpenPlanarAnnulus =
        {z : Rn 2 | z 0 ^ 2 + z 1 ^ 2 = 1 ∨ z 0 ^ 2 + z 1 ^ 2 = 2} ∧
      Bornology.IsBounded HalfOpenPlanarAnnulus := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ho
    have hz : (!₂[1, 1] : Rn 2) ∈ HalfOpenPlanarAnnulus := by
      change 1 < (1 : ℝ) ^ 2 + 1 ^ 2 ∧ (1 : ℝ) ^ 2 + 1 ^ 2 ≤ 2
      norm_num
    rw [← ho.interior_eq, annulusInterior] at hz
    have : (1 : ℝ) ^ 2 + 1 ^ 2 < 2 := hz.2
    norm_num at this
  · intro hc
    have hz : (!₂[1, 0] : Rn 2) ∈ closure HalfOpenPlanarAnnulus := by
      rw [annulusClosure]
      change 1 ≤ (1 : ℝ) ^ 2 + 0 ^ 2 ∧ (1 : ℝ) ^ 2 + 0 ^ 2 ≤ 2
      norm_num
    have : 1 < (1 : ℝ) ^ 2 + 0 ^ 2 := (hc.closure_subset hz).1
    norm_num at this
  · have hp : Preperfect HalfOpenPlanarAnnulus := by
      rw [annulusEq]
      exact (perfectDisk (zero_lt_one.trans outerRadius).ne').acc.open_inter
        Metric.isClosed_closedBall.isOpen_compl
    intro z hlo hhi
    rw [← mem_derivedSet, ← derivedSet_closure]
    refine hp.perfect_closure.acc z ?_
    rw [annulusClosure]
    exact ⟨hlo, hhi⟩
  · rw [frontier, annulusClosure, annulusInterior]
    ext z
    simp only [Set.mem_sdiff, mem_setOf_eq]
    constructor
    · rintro ⟨⟨hl, hu⟩, hn⟩
      rcases hl.eq_or_lt with h | h
      · exact Or.inl h.symm
      exact Or.inr (hu.eq_or_lt.resolve_right (fun h' => hn ⟨h, h'⟩))
    · rintro (he | he) <;> rw [he] <;> norm_num
  · rw [annulusEq]
    exact Metric.isBounded_closedBall.subset inter_subset_right

abbrev AnnulusTopologicalProperties := example_11_11

/-- In fact the openness test for the first set needs no interval assumption.
It includes the case where the open interval is empty. -/
theorem exercise_11_3_5 (I J : Set ℝ) (hJ : IsClosed J) :
    (IsOpen {z : Rn 2 | z 0 ∈ I ∧ z 1 = 0} ↔ I = ∅) ∧
    IsClosed {z : Rn 2 | z 0 ∈ J ∧ z 1 = 0} := by
  refine ⟨⟨?_, ?_⟩, (hJ.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0)).inter
    axisClosed⟩
  · intro ho
    apply eq_empty_of_forall_notMem
    intro t ht
    have hsub : {z : Rn 2 | z 0 ∈ I ∧ z 1 = 0} ⊆ PlaneXAxis := fun _ hz => hz.2
    have hz : (!₂[t, 0] : Rn 2) ∈ interior PlaneXAxis :=
      interior_maximal hsub ho ⟨ht, rfl⟩
    rw [axisInterior] at hz
    exact hz
  · rintro rfl
    simp

abbrev IntervalsOnTheHorizontalAxis := exercise_11_3_5

private theorem noIsolated {S : Set (Rn 2)} (h : Preperfect S) : S \ derivedSet S = ∅ :=
  eq_empty_of_forall_notMem fun z hz => hz.2 (h z hz.1)

theorem exercise_11_3_6_a_1 :
    PlaneXAxis \ derivedSet PlaneXAxis = ∅ ∧ ¬ Dense PlaneXAxis ∧ IsNowhereDense PlaneXAxis := by
  refine ⟨noIsolated (fun z hz => (example_11_8.2.2.1 z hz).1), ?_,
    axisClosed.isNowhereDense_iff.mpr axisInterior⟩
  intro hd
  have : (1 : ℝ) = 0 := axisClosed.closure_subset (hd !₂[0, 1])
  exact one_ne_zero this

abbrev AxisNowhereDenseWithoutIsolatedPoints := exercise_11_3_6_a_1

theorem exercise_11_3_6_a_2 :
    ClosedUnitDisk \ derivedSet ClosedUnitDisk = ∅ ∧
      ¬ Dense ClosedUnitDisk ∧ ¬ IsNowhereDense ClosedUnitDisk := by
  refine ⟨noIsolated example_11_9.2.2.1, notDenseOfBounded example_11_9.2.2.2.2, ?_⟩
  rw [unitDiskEq, Metric.isClosed_closedBall.isNowhereDense_iff,
    interior_closedBall 0 one_ne_zero]
  exact (Metric.nonempty_ball.mpr zero_lt_one).ne_empty

abbrev ClosedDiskNeitherDenseNorNowhereDense := exercise_11_3_6_a_2

theorem exercise_11_3_6_a_3 :
    PlaneRationalGrid \ derivedSet PlaneRationalGrid = ∅ ∧
      Dense PlaneRationalGrid ∧ ¬ IsNowhereDense PlaneRationalGrid := by
  refine ⟨noIsolated (fun z _ => (example_11_10.2.2.1 z).1), gridDense, ?_⟩
  rw [IsNowhereDense, gridDense.closure_eq, interior_univ]
  exact univ_nonempty.ne_empty

abbrev RationalGridDenseWithoutIsolatedPoints := exercise_11_3_6_a_3

theorem exercise_11_3_6_a_4 :
    HalfOpenPlanarAnnulus \ derivedSet HalfOpenPlanarAnnulus = ∅ ∧
      ¬ Dense HalfOpenPlanarAnnulus ∧ ¬ IsNowhereDense HalfOpenPlanarAnnulus := by
  refine ⟨noIsolated (fun z hz => example_11_11.2.2.1 z hz.1.le hz.2),
    notDenseOfBounded example_11_11.2.2.2.2, ?_⟩
  intro hn
  have hmem : (!₂[1, 1 / 2] : Rn 2) ∈ interior HalfOpenPlanarAnnulus := by
    rw [annulusInterior]
    change 1 < (1 : ℝ) ^ 2 + (1 / 2) ^ 2 ∧ (1 : ℝ) ^ 2 + (1 / 2) ^ 2 < 2
    norm_num
  have h := interior_mono subset_closure hmem
  change interior (closure HalfOpenPlanarAnnulus) = ∅ at hn
  rw [hn] at h
  exact h

abbrev AnnulusNeitherDenseNorNowhereDense := exercise_11_3_6_a_4

theorem exercise_11_3_6_c_counterexample :
    closure PlaneRationalGrid ⊆ frontier PlaneRationalGrid ∧ ¬ IsNowhereDense PlaneRationalGrid :=
  ⟨fun z _ => (example_11_10.2.2.1 z).2, exercise_11_3_6_a_3.2.2⟩

abbrev RationalGridRefutesNowhereDenseConverse := exercise_11_3_6_c_counterexample

end Bruckner.ElementaryRealAnalysis.Chapter11
