import Lebl.BasicAnalysis1.Chapter07.Continuity
import Mathlib.Topology.Connected.TotallyDisconnected

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter07
open Set Filter Metric
open scoped Topology
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : X → Y}

theorem exercise_7_5_1_a [ConnectedSpace X] {g : X → ℕ} (h : Continuous g) :
    ∃ n, range g = {n} := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  exact ⟨_,(subsingleton_iff_singleton (mem_range_self x)).mp
    (isConnected_range h).isPreconnected.subsingleton⟩
abbrev CountingValuesAreConstant := @exercise_7_5_1_a -- 293:41-43 The discrete counting target forces singleton image from a connected source.

theorem exercise_7_5_1_b : p268_l11 (univ : Set ℕ) ∧ Continuous (id : ℕ → ℕ) ∧
    (range (id : ℕ → ℕ)).Nontrivial := by
  refine ⟨⟨univ_nonempty,fun k => ?_⟩,continuous_id,⟨0,mem_range_self 0,1,mem_range_self 1,zero_ne_one⟩⟩
  exact zero_ne_one (k.isPreconnected.subsingleton (mem_univ (0:ℕ)) (mem_univ 1))
abbrev DisconnectedCountingDomain := exercise_7_5_1_b -- 293:44-44 The identity on counting numbers is a nonconstant continuous map.

def diagonalRatio (x y : ℝ) := x*y/(x^2+y^2)
theorem exercise_7_5_2_a :
    (∀ x, Continuous (diagonalRatio x)) ∧ ∀ y, Continuous (fun x => diagonalRatio x y) := by
  constructor
  · intro x
    by_cases i : x = 0
    · unfold diagonalRatio; simp [i]; exact continuous_const
    · exact (continuous_const.mul continuous_id).div
        (continuous_const.add (continuous_id.pow 2)) fun y =>
          ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero i) (sq_nonneg y))
  · intro y
    by_cases i : y = 0
    · unfold diagonalRatio; simp [i]; exact continuous_const
    · exact (continuous_id.mul continuous_const).div
        ((continuous_id.pow 2).add continuous_const) fun x =>
          ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero i))
abbrev RatioContinuousSlices := exercise_7_5_2_a -- 293:45-50 Each coordinate slice is rational with positive denominator or identically zero.

theorem exercise_7_5_2_b : ¬ContinuousAt (fun z : ℝ × ℝ => diagonalRatio z.1 z.2) (0,0) := by
  intro h
  have a := proposition_7_5_2.mp h _ (recipNull.prodMk_nhds recipNull)
  have b : SeqLim (fun n => diagonalRatio (recip n) (recip n)) (1/2) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
    have := recipPos n
    unfold diagonalRatio; field_simp; ring
  have e : (0:ℝ) = 1/2 := by simpa [diagonalRatio] using tendsto_nhds_unique a b
  norm_num at e
abbrev RatioDiagonalObstruction := exercise_7_5_2_b -- 293:51-51 The diagonal approaches a nonzero value at the origin.

theorem p288_l87 : diagonalRatio 0 0 = 0 ∧ (∀ x, Continuous (diagonalRatio x)) ∧
    (∀ y, Continuous (fun x => diagonalRatio x y)) ∧
    ¬Continuous (fun z : ℝ × ℝ => diagonalRatio z.1 z.2) :=
  ⟨by simp [diagonalRatio],exercise_7_5_2_a.1,exercise_7_5_2_a.2,
    fun h => exercise_7_5_2_b h.continuousAt⟩
abbrev SeparateNotJoint := p288_l87 -- 288:87-289:8 Continuous horizontal and vertical slices do not ensure joint continuity.

theorem exercise_7_5_3_a (h : Continuous f) (s : Set X) :
    f '' closure s ⊆ closure (f '' s) := image_closure_subset_closure_image h
abbrev ImageClosureInclusion := @exercise_7_5_3_a -- 294:3-4 Images of adherent points are adherent to the image.

theorem exercise_7_5_3_b : Continuous (Subtype.val : Gap → ℝ) ∧
    (Subtype.val '' closure (univ : Set Gap) : Set ℝ) ⊂ closure (Subtype.val '' (univ : Set Gap)) := by
  refine ⟨continuous_subtype_val,exercise_7_5_3_a continuous_subtype_val _,?_⟩
  rw [closure_univ]
  exact fun h => p289_l28.2.2 (isClosed_of_closure_subset h)
abbrev StrictImageClosure := exercise_7_5_3_b -- 294:5-5 The unit open interval inclusion misses endpoints of the ambient closure.

abbrev exercise_7_5_4 := @theorem_7_5_8
abbrev ProveOpenPreimageCriterion := @exercise_7_5_4 -- 294:6-8 Assemble local neighborhoods using the preceding lemma.

theorem exercise_7_5_5 [ConnectedSpace X] (h : Continuous f) : IsConnected (range f) :=
  isConnected_range h
abbrev ConnectedImage := @exercise_7_5_5 -- 294:9-10 Connectedness passes to a continuous image.

theorem exercise_7_5_6 [ConnectedSpace X] {g : X → ℝ} (h : Continuous g)
    {x z : X} {y : ℝ} (i : g x < y) (j : y < g z) : ∃ w, g w = y := by
  have c := exercise_7_5_5 h
  exact (isPreconnected_iff_ordConnected.mp c.isPreconnected).out
    (mem_range_self x) (mem_range_self z) ⟨i.le,j.le⟩
abbrev ConnectedIntermediateValue := @exercise_7_5_6 -- 294:11-15 A connected real image contains every intermediate value.

def p294_l16 (f : X → Y) := Continuous f ∧ ∀ K, IsCompact K → IsCompact (f ⁻¹' K)
abbrev ProperMap := @p294_l16 -- 294:16-17 A continuous map is proper when compact preimages are compact.

theorem exercise_7_5_7 {g : Gap → Gap} (h : ProperMap g) (u : ℕ → Gap)
    (t : SeqLim (fun n => (u n).val) 0) (φ : ℕ → ℕ) (m : StrictMono φ) (p : Gap) :
    ¬SeqLim (g ∘ u ∘ φ) p := by
  intro i
  have c := h.2 _ i.isCompact_insert_range
  obtain ⟨x,_,ψ,k,b⟩ := c.tendsto_subseq (x := u ∘ φ) fun n => Or.inr (mem_range_self n)
  exact x.property.1.ne (tendsto_nhds_unique ((t.comp m.tendsto_atTop).comp k.tendsto_atTop)
    ((continuous_subtype_val.tendsto x).comp b))
abbrev ProperMapsPreserveEscape := @exercise_7_5_7 -- 294:16-24 A subsequential limit in the open interval would give a compact preimage trapping an escaping subsequence.

theorem exercise_7_5_8 [CompactSpace X] (e : X ≃ Y) (h : Continuous e) : Continuous e.symm :=
  h.continuous_symm_of_equiv_compact_to_t2
abbrev CompactBijectionInverse := @exercise_7_5_8 -- 294:25-26 The inverse of a continuous bijection from a compact domain is continuous.

theorem exercise_7_5_10_a (p : X) : Continuous fun x => dist x p :=
  continuous_id.dist continuous_const
abbrev FixedPointDistance := @exercise_7_5_10_a -- 294:40-41 Distance to a point is continuous.

theorem exercise_7_5_10_b (X : Type*) [MetricSpace X] :
    definition_7_1_1 (fun x y : X × X => max (dist x.1 y.1) (dist x.2 y.2)) ∧
    Continuous (fun z : X × X => dist z.1 z.2) :=
  ⟨exercise_7_1_6_b X X,continuous_fst.dist continuous_snd⟩
abbrev JointDistance := exercise_7_5_10_b -- 294:42-44 Distance is jointly continuous for the maximum product metric.

theorem exercise_7_5_10_c_corrected {K L : Set X} (c : IsCompact K) (d : IsCompact L)
    (i : K.Nonempty) (j : L.Nonempty) :
    ∃ p ∈ K, ∃ q ∈ L, dist p q = sInf ((fun z : X × X => dist z.1 z.2) '' (K ×ˢ L)) := by
  have h := (c.prod d).image (exercise_7_5_10_b X).2
  obtain ⟨x,k⟩ := h.exists_isLeast ((i.prod j).image _)
  obtain ⟨⟨p,q⟩,a,rfl⟩ := k.1
  exact ⟨p,a.1,q,a.2,k.csInf_eq.symm⟩
abbrev ClosestCompactPair := @exercise_7_5_10_c_corrected -- 294:45-46 Nonempty compact factors contain a pair realizing the distance infimum.

theorem exercise_7_5_10_c_counterexample : IsCompact (∅ : Set ℝ) ∧ IsCompact ({0} : Set ℝ) ∧
    ¬∃ p ∈ (∅ : Set ℝ), ∃ q ∈ ({0} : Set ℝ),
      dist p q = sInf ((fun z : ℝ × ℝ => dist z.1 z.2) '' ((∅ : Set ℝ) ×ˢ {0})) := by simp
abbrev EmptyFactorHasNoPair := exercise_7_5_10_c_counterexample -- 294:45-46 The empty compact factor supplies no minimizing pair.

theorem exercise_7_5_11_a (X : Type*) [MetricSpace X] [CompactSpace X] :
    definition_7_1_1 (dist (α := C(X,ℝ))) ∧
    ∀ u v : C(X,ℝ), dist u v = ‖u-v‖ ∧ dist u v = ⨆ x, |u x-v x| :=
  ⟨laws _,fun u v => ⟨dist_eq_norm ..,by simp only [ContinuousMap.dist_eq_iSup,Real.dist_eq]⟩⟩
abbrev CompactUniformMetric := exercise_7_5_11_a -- 294:47-57 The supremum norm difference gives the metric on real continuous maps.

theorem exercise_7_5_11_b [CompactSpace X] (x : X) : Continuous (fun f : C(X,ℝ) => f x) :=
  (example_7_5_13 ⟨1,fun f g => by rw [one_mul]; exact ContinuousMap.dist_apply_le_dist x⟩).continuous
abbrev ContinuousEvaluation := @exercise_7_5_11_b -- 294:58-59 Evaluation is nonexpanding in the uniform distance.

end Lebl.BasicAnalysis1.Chapter07
