import Trench.IntroductionToRealAnalysis.Chapter05.Vectors
import Trench.IntroductionToRealAnalysis.Chapter01.Covers
import Trench.IntroductionToRealAnalysis.Chapter04.Computations
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.DerivedSet
import Mathlib.Topology.DiscreteSubset
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Filter Metric Real Bornology
open scoped Topology ENNReal
variable {n : ℕ} {x y : E n} {u v : ℕ → E n} {S T : Set (E n)} {r : ℝ}

theorem definition_5_1_11 : S ∈ 𝓝 x ↔ ∃ ε : ℝ, 0 < ε ∧ {y | ‖y-x‖ < ε} ⊆ S := by
  simp only [Metric.mem_nhds_iff,Metric.ball,dist_eq_norm]

theorem p299_l30 :
    (x ∈ interior S ↔ S ∈ 𝓝 x) ∧
    (x ∈ interior Sᶜ ↔ Sᶜ ∈ 𝓝 x) ∧
    (x ∈ frontier S ↔ x ∈ closure S ∧ x ∉ interior S) ∧
    (x ∈ derivedSet S ↔ AccPt x (𝓟 S)) ∧
    (x ∈ S \ derivedSet S ↔ x ∈ S ∧ ¬AccPt x (𝓟 S)) ∧
    (IsOpen S ↔ ∀ y ∈ S, S ∈ 𝓝 y) ∧ (IsClosed S ↔ IsOpen Sᶜ) :=
  ⟨mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds,Iff.rfl,Iff.rfl,Iff.rfl,
    isOpen_iff_mem_nhds,isOpen_compl_iff.symm⟩

theorem example_5_1_7 (hy : y ∈ ball x r) :
    0 < r-dist y x ∧ ball y (r-dist y x) ⊆ ball x r ∧ IsOpen (ball x r) := by
  refine ⟨sub_pos.mpr hy,?_,isOpen_ball⟩
  intro z hz; exact (dist_triangle z y x).trans_lt (lt_sub_iff_add_lt.mp hz)

theorem p300_l31 (hy : y ∈ ball x r) :
    (∀ z, dist z y < r-dist z x → z ∈ ball x r) ∧
    0 < (r-dist y x)/2 ∧ ∀ z ∈ ball y ((r-dist y x)/2), dist z y < r-dist z x := by
  refine ⟨fun z h => mem_ball.mpr (by linarith [dist_nonneg (x := z) (y := y)]),
    half_pos (sub_pos.mpr hy),fun z hz => ?_⟩
  rw [mem_ball] at hz
  linarith [dist_triangle z y x]

theorem p300_l34_counterexample : ¬IsOpen (closedBall (0 : E 2) 1) := by
  intro h
  let v : E 2 := !₂[1,0]
  have d : ‖v‖ = 1 := lengthOfSquare zero_le_one (by norm_num [v,Fin.sum_univ_succ])
  have a : v ∈ interior (closedBall (0 : E 2) 1) := by
    rw [h.interior_eq,mem_closedBall,dist_zero_right,d]
  rw [interior_closedBall _ one_ne_zero,mem_ball,dist_zero_right,d] at a
  exact lt_irrefl _ a

theorem p301_l25_corrected (t : ℝ) (z : E n) :
    t • y+(1-t) • x-z = t • (y-z)+(1-t) • (x-z) := by module

theorem p301_l25_counterexample :
    let x : E 2 := !₂[1,0]
    let t : ℝ := 1/2
    x ∈ ball x 1 ∧ t ∈ Ioo (0:ℝ) 1 ∧
      ‖t • x+(1-t) • x-x‖ ≠ ‖t • (x-x)+(1-t) • x-x‖ := by
  intro x t
  refine ⟨mem_ball_self one_pos,by norm_num [t],?_⟩
  rw [p301_l25_corrected]
  simp only [sub_self,smul_zero,add_zero,zero_add,norm_zero,ne_eq,eq_comm (a := (0:ℝ)),
    norm_eq_zero]
  intro e
  have := congrArg (fun z : E 2 => z 0) e
  norm_num [x,t] at this

theorem p301_l11 (a r : ℝ) :
    ball a r = Ioo (a-r) (a+r) ∧ closedBall a r = Icc (a-r) (a+r) := by
  constructor <;> ext t
  · rw [mem_ball,Real.dist_eq,abs_lt,mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  · rw [mem_closedBall,Real.dist_eq,abs_le,mem_Icc]; constructor <;> intro h <;> constructor <;> linarith

theorem p301_l20 {z : E n} (hy : y ∈ ball x r) (hz : z ∈ ball x r) :
    segment ℝ y z ⊆ ball x r := (convex_ball x r).segment_subset hy hz

theorem lemma_5_1_12 {z : E n} (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    segment ℝ y z ⊆ closedBall x r := (convex_closedBall x r).segment_subset hy hz

theorem p301_l19_counterexample :
      let v : E 2 := !₂[1,0]
      (0:E 2) ∈ closedBall 0 1 ∧ v ∈ closedBall 0 1 ∧
      (0:E 2) ∈ segment ℝ 0 v ∧ (0:E 2) ∉ definition_5_1_10 0 v (Ioo 0 1) := by
    intro v
    have e : ‖v‖ = 1 := lengthOfSquare zero_le_one (by norm_num [v,Fin.sum_univ_succ])
    refine ⟨mem_closedBall_self zero_le_one,by rw [mem_closedBall,dist_zero_right,e],
      left_mem_segment ..,?_⟩
    rintro ⟨t,ht,h⟩
    have q := congrArg (fun z : E 2 => z 0) h
    exact ht.1.ne' (by simpa [v] using q)

theorem p301_l27 {ι : Type*} (U : ι → Set (E n)) :
    ((∀ i, IsOpen (U i)) → IsOpen (⋃ i, U i)) ∧
    ((∀ i, IsClosed (U i)) → IsClosed (⋂ i, U i)) ∧
    (IsClosed S ↔ derivedSet S ⊆ S) :=
  ⟨fun h => isOpen_iUnion h,fun h => isClosed_iInter h,isClosed_iff_derivedSet_subset S⟩

theorem definition_5_1_13 : Tendsto u atTop (𝓝 x) ↔
    Tendsto (fun k => ‖u k-x‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero

theorem theorem_5_1_14 : Tendsto u atTop (𝓝 x) ↔
    ∀ i, Tendsto (fun k => u k i) atTop (𝓝 (x i)) := by
  rw [(PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds

theorem theorem_5_1_15 : (∃ x, Tendsto u atTop (𝓝 x)) ↔
    ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, ∀ j ≥ N, ‖u i-u j‖ < ε := by
  simp only [← dist_eq_norm,← Metric.cauchySeq_iff]
  exact ⟨fun ⟨_,h⟩ => h.cauchySeq,cauchySeq_tendsto_of_complete⟩

theorem definition_5_1_16 (S : Set (E n)) :
    ediam S = (⨆ x ∈ S, ⨆ y ∈ S, ENNReal.ofReal ‖x-y‖) ∧
    (ediam S = ⊤ ↔ ¬IsBounded S) := by
  refine ⟨?_,ediam_eq_top_iff_unbounded⟩
  simp only [← dist_eq_norm,← edist_dist,Metric.ediam]

theorem theorem_5_1_17 (A : ℕ → Set (E n)) (d : Antitone A)
    (c : ∀ i, IsClosed (A i)) (h : ∀ i, (A i).Nonempty)
    (t : Tendsto (fun i => ediam (A i)) atTop (𝓝 0)) :
    ∃! x, x ∈ ⋂ i, A i := by
  choose w hw using h
  have k : CauchySeq w := EMetric.cauchySeq_iff_le_tendsto_0.mpr
    ⟨_,fun i j m hi hj => edist_le_ediam_of_mem (d hi (hw i)) (d hj (hw j)),t⟩
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete k
  have mem : ∀ i, z ∈ A i := fun i => (c i).mem_of_tendsto hz
    ((eventually_ge_atTop i).mono fun j hj => d hj (hw j))
  refine ⟨z,mem_iInter.mpr mem,fun a ha => edist_eq_zero.mp (le_antisymm ?_ bot_le)⟩
  exact ge_of_tendsto t (Eventually.of_forall fun i =>
    edist_le_ediam_of_mem (mem_iInter.mp ha i) (mem i))

theorem p303_l04_counterexample : ¬ edist x x < ediam {x} ∧ x ∉ derivedSet {x} := by
  exact ⟨by simp,fun h => Set.Infinite.of_accPt h (finite_singleton x)⟩

theorem p303_l04_corrected (A : ℕ → Set (E n)) (d : Antitone A)
    (c : ∀ i, IsClosed (A i)) (a : ∀ i, u i ∈ A i) (t : Tendsto u atTop (𝓝 x)) (k : ℕ) :
    (∀ i ≥ k, ∀ j ≥ k, edist (u i) (u j) ≤ ediam (A k)) ∧ x ∈ A k :=
  ⟨fun i hi j hj => edist_le_ediam_of_mem (d hi (a i)) (d hj (a j)),
    (c k).mem_of_tendsto t ((eventually_ge_atTop k).mono fun i hi => d hi (a i))⟩

theorem p304_l34 (a : Fin n → ℝ) {L : ℝ} (p : 0 ≤ L) :
    let box := fun (b : Fin n → ℝ) (d : ℝ) => {y : E n | ∀ i, y i ∈ Icc (b i) (b i+d)}
    let corner := fun (u : Fin n → Bool) i => if u i then a i+L/2 else a i
    Fintype.card (Fin n → Bool) = 2^n ∧ box a L = ⋃ u, box (corner u) (L/2) := by
  intro box corner
  refine ⟨by simp,?_⟩
  ext y; constructor
  · intro h
    refine mem_iUnion.mpr ⟨fun i => decide (a i+L/2 < y i),fun i => ?_⟩
    have h₁ := (h i).1
    have h₂ := (h i).2
    simp only [corner,decide_eq_true_eq,mem_Icc]
    split <;> constructor <;> linarith
  · intro h i
    obtain ⟨u,hu⟩ := mem_iUnion.mp h
    have e := hu i
    simp only [corner,mem_Icc] at e
    split at e <;> constructor <;> linarith

abbrev p303_l15 := @Metric.isCompact_iff_isClosed_bounded

abbrev theorem_5_1_18 := @Trench.IntroductionToRealAnalysis.Chapter01.p035_l42

theorem p304_l41 (b : IsBounded S) (i : S.Infinite) : ∃ x, AccPt x (𝓟 S) := by
  obtain ⟨x,_,h⟩ := i.exists_accPt_of_subset_isCompact b.isCompact_closure subset_closure
  exact ⟨x,h⟩

theorem p307_l48 (u : ℕ → E n) (x : E n) :
    Tendsto u atTop (𝓝 x) ↔ ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ‖u k-x‖ < ε := by
  simp only [Metric.tendsto_atTop,dist_eq_norm]

theorem p308_l03 (h : Tendsto u atTop (𝓝 x)) (k : Tendsto v atTop (𝓝 y)) (c : ℝ) :
    IsBounded (range u) ∧ Tendsto (fun i => u i+v i) atTop (𝓝 (x+y)) ∧
    Tendsto (fun i => u i-v i) atTop (𝓝 (x-y)) ∧
    Tendsto (fun i => c • u i) atTop (𝓝 (c • x)) ∧
    ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (u ∘ φ) atTop (𝓝 x) :=
  ⟨h.cauchySeq.isBounded_range,h.add k,h.sub k,h.const_smul c,fun _ e => h.comp e.tendsto_atTop⟩

theorem exercise_5_1_13 (hr : 0 < r) : closure (ball x r) = closedBall x r :=
  closure_ball x hr.ne'

theorem exercise_5_1_14 (s : IsOpen S) (t : IsOpen T) (h : Disjoint S T) :
    Disjoint S (closure T) ∧ Disjoint (closure S) T :=
  ⟨h.closure_right s,h.closure_left t⟩

abbrev exercise_5_1_15 := @tendsto_nhds_unique

abbrev exercise_5_1_16 := @theorem_5_1_14

abbrev exercise_5_1_17 := @theorem_5_1_15

private theorem trigTail : Tendsto
    (fun i : ℕ => (!₂[i*sin (π/i),cos (π/i),exp (-(i:ℝ))] : E 3))
    atTop (𝓝 !₂[π,1,0]) := by
  have p := tendsto_const_div_atTop_nhds_zero_nat π
  rw [theorem_5_1_14]; intro j; fin_cases j
  · have h := ((continuous_sinc.tendsto 0).comp p).const_mul π
    rw [sinc_zero,mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
    change π*sinc (π/i) = i*sin (π/i)
    rw [sinc_of_ne_zero (by positivity)]; field_simp
  · simpa [Function.comp_def] using (Real.continuous_cos.tendsto 0).comp p
  · exact tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop

private theorem expTail : Tendsto
    (fun i : ℕ => (!₂[1-1/(i:ℝ)^2,log (((i:ℝ)+1)/(i+2)),(1+1/(i:ℝ))^i] : E 3))
    atTop (𝓝 !₂[1,0,exp 1]) := by
  have t : Tendsto (fun i : ℕ => (i:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  rw [theorem_5_1_14]; intro j; fin_cases j
  · simpa [div_pow] using ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).pow 2).const_sub 1
  · have q : Tendsto (fun i : ℕ => ((i:ℝ)+1)/(i+2)) atTop (𝓝 1) := by
      have u := (tendsto_const_nhds (x := (1:ℝ))).div_atTop (tendsto_atTop_add_const_right _ 2 t)
      convert u.const_sub 1 using 1
      · ext i; field_simp; ring
      · norm_num
    simpa using q.log one_ne_zero
  · exact Real.tendsto_one_add_div_pow_exp 1

theorem exercise_5_1_18_a : Tendsto
    (fun k : ℕ => let i := k+1; (!₂[i*sin (π/i),cos (π/i),exp (-(i:ℝ))] : E 3))
    atTop (𝓝 !₂[π,1,0]) := trigTail.comp (tendsto_add_atTop_nat 1)

theorem exercise_5_1_18_b : Tendsto
    (fun k : ℕ => let i := k+1;
      (!₂[1-1/(i:ℝ)^2,log (((i:ℝ)+1)/(i+2)),(1+1/(i:ℝ))^i] : E 3))
    atTop (𝓝 !₂[1,0,exp 1]) := expTail.comp (tendsto_add_atTop_nat 1)

abbrev exercise_5_1_20 := @Metric.ediam_closure

theorem exercise_5_1_21 (s : S.Nonempty) (h : IsClopen S) : S = univ :=
  h.eq_univ s

theorem exercise_5_1_32 (h : IsBounded (range u)) :
    ∃ x : E n, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 x) := by
  obtain ⟨x,_,φ,p,t⟩ := tendsto_subseq_of_bounded h fun k => mem_range_self k
  exact ⟨x,φ,p,t⟩

theorem exercise_5_1_33 : Tendsto (fun k => ‖u k‖) atTop atTop ↔
    ∀ A : ℝ, ∃ R, ∀ k ≥ R, A < ‖u k‖ := by
  exact ⟨fun h A => eventually_atTop.mp (h.eventually (eventually_gt_atTop A)),
    fun h => tendsto_atTop.2 fun A => (eventually_atTop.mpr (h A)).mono fun _ e => e.le⟩

abbrev NeighborhoodAndRadius := @definition_5_1_11 -- 299:24-34
abbrev EuclideanTopologyByNeighborhoods := @p299_l30 -- 299:30-34
abbrev OpenBallLocalRadius := @example_5_1_7 -- 300:24-301:4
abbrev VariableRadiusAndItsUniformReplacement := @p300_l31 -- 300:31-34
abbrev TheClosedBallDoesNotHaveThisProperty := @p300_l34_counterexample -- 300:31-34
abbrev CenterBothEndpointsBeforeCombining := @p301_l25_corrected -- 301:24-26
abbrev MissingBracketsChangeTheDistance := @p301_l25_counterexample -- 301:24-26
abbrev IntervalsAsOneDimensionalBalls := @p301_l11 -- 301:11-11
abbrev SegmentsInsideOpenBalls := @p301_l20 -- 301:14-27
abbrev SegmentsInsideClosedBalls := @lemma_5_1_12 -- 301:14-27
abbrev ExcludedEndpointOfStrictParametrization := @p301_l19_counterexample -- 301:17-19
abbrev OpenUnionsClosedIntersectionsAndAccumulation := @p301_l27 -- 301:28-30
abbrev VectorConvergence := @definition_5_1_13 -- 302:6-11
abbrev CoordinateCriterion := @theorem_5_1_14 -- 302:15-25
abbrev CompleteCoordinateSpace := @theorem_5_1_15 -- 302:26-30
abbrev ExtendedEuclideanDiameter := @definition_5_1_16 -- 302:32-35
abbrev ShrinkingClosedSets := @theorem_5_1_17 -- 302:36-303:14
abbrev SingletonObstructsStrictDiameter := @p303_l04_counterexample -- 303:4-10
abbrev UseWeakDiameterAndClosedness := @p303_l04_corrected -- 303:4-10
abbrev DyadicSubdivisionOfACube := @p304_l34 -- 304:30-40
abbrev EuclideanCompactness := @p303_l15 -- 303:15-23
abbrev EuclideanFiniteSubcover := @theorem_5_1_18 -- 303:24-304:40
abbrev EuclideanBolzanoWeierstrass := @p304_l41 -- 304:41-41
abbrev EventualTolerance := @p307_l48 -- 307:48-51
abbrev VectorLimitAlgebra := @p308_l03 -- 308:3-29
abbrev ClosureOfPositiveBall := @exercise_5_1_13 -- 310:43-52
abbrev DisjointOpenTraces := @exercise_5_1_14 -- 310:53-54
abbrev VectorLimitUniqueness := @exercise_5_1_15 -- 310:55-56
abbrev CoordinateCriterionProof := @exercise_5_1_16 -- 310:57-58
abbrev CauchyCriterionProof := @exercise_5_1_17 -- 310:59-60
abbrev TrigonometricVectorLimit := @exercise_5_1_18_a -- 310:63-68
abbrev ExponentialVectorLimit := @exercise_5_1_18_b -- 310:69-78
abbrev DiameterUnchangedByClosure := @exercise_5_1_20 -- 310:102-103
abbrev ClopenEuclideanSet := @exercise_5_1_21 -- 310:104-105
abbrev SuccessiveCoordinateSelection := @exercise_5_1_32 -- 312:18-20
abbrev RadialSequenceEscape := @exercise_5_1_33 -- 312:21-22

end Trench.IntroductionToRealAnalysis.Chapter05
