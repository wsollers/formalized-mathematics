import Wilansky.TopologyForAnalysis.Chapter07.Countable
import Wilansky.TopologyForAnalysis.Chapter06.Graphs

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Filter Set Topology Chapter03 Chapter04 Chapter05 Chapter06
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  {F : Filter X} {x : X} {S : Set X}

theorem problem_7_1_9_filter (regular : Continuous f) (cluster : ClusterPt x F) :
    ClusterPt (f x) (map f F) := regular.continuousAt.mapClusterPt cluster
abbrev ContinuousFilterClusterImage := @problem_7_1_9_filter

theorem problem_7_1_9_net {D : Type*} [Preorder D] [IsDirectedOrder D] [Nonempty D]
    {net : D → X} (regular : Continuous f) (cluster : NetCluster net x) :
    NetCluster (f ∘ net) (f x) := MapClusterPt.continuousAt_comp regular.continuousAt cluster
abbrev ContinuousNetClusterImage := @problem_7_1_9_net

theorem problem_7_1_10_hint (cluster : ClusterPt x F) :
    IsFilterBase {C | ∃ U ∈ 𝓝 x, ∃ A ∈ F, C = U ∩ A} := by
  refine ⟨⟨_, univ, univ_mem, univ, univ_mem, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨U, near, A, member, rfl⟩
    exact clusterPt_iff_nonempty.1 cluster near member
  rintro _ ⟨U, near, A, first, rfl⟩ _ ⟨V, around, B, second, rfl⟩
  exact ⟨_, ⟨U ∩ V, inter_mem near around, A ∩ B, inter_mem first second, rfl⟩,
    fun _ both => ⟨⟨both.1.1, both.2.1⟩, both.1.2, both.2.2⟩⟩
abbrev ClusterIntersectionsFormBase := @problem_7_1_10_hint

theorem problem_7_1_10 : ClusterPt x F ↔ ∃ G : Filter X, G.NeBot ∧ G ≤ F ∧ G ≤ 𝓝 x := by
  constructor
  · exact fun cluster => ⟨_, cluster.neBot, inf_le_right, inf_le_left⟩
  · rintro ⟨G, proper, refines, limit⟩
    exact (ClusterPt.of_le_nhds' limit proper).mono refines
abbrev ClusterByConvergentRefinement := @problem_7_1_10

theorem problem_7_1_11 : IsCompact S ↔ ∀ F : Filter X, F.NeBot → F ≤ 𝓟 S →
    ∃ x ∈ S, ∃ G : Filter X, G.NeBot ∧ G ≤ F ∧ G ≤ 𝓝 x := by
  simp only [IsCompact, problem_7_1_10]
abbrev CompactByConvergentRefinements := @problem_7_1_11

theorem problem_7_1_13_hint [CompactSpace X] {U : Set X} (opened : IsOpen U) (absent : U ∉ F) :
    IsCompact Uᶜ ∧ (F ⊓ 𝓟 Uᶜ).NeBot ∧
      ∀ A ∈ F, A \ U ∈ F ⊓ 𝓟 Uᶜ := by
  refine ⟨opened.isClosed_compl.isCompact, ?_, fun _ member =>
    inter_mem_inf member (mem_principal_self _)⟩
  rw [inf_principal_neBot_iff]
  intro A member
  by_contra empty
  exact absent (mem_of_superset member fun x inside =>
    Classical.byContradiction fun outside => empty ⟨x, inside, outside⟩)
abbrev ProperRestrictionOutsideMissedOpenSet := @problem_7_1_13_hint

theorem problem_7_1_13_a [CompactSpace X] (unique : ∀ y, ClusterPt y F → y = x) :
    F ≤ 𝓝 x := le_nhds_of_unique_clusterPt unique
abbrev UniqueClusterForcesConvergence := @problem_7_1_13_a

theorem problem_7_1_101 :
    ∃ F : Filter unitInterval, F.NeBot ∧ FreeFamily (fun U : F.sets => U.val) := by
  haveI : Infinite unitInterval := infinite_coe_iff.mpr (Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one))
  refine ⟨cofinite, inferInstance, eq_empty_of_forall_notMem fun point inside => ?_⟩
  exact (mem_iInter.1 inside ⟨{point}ᶜ, (finite_singleton point).compl_mem_cofinite⟩) rfl
abbrev FreeIntervalFilter := problem_7_1_101

def alternatingEscape (n : ℕ) : ℝ := (1 - (-1 : ℝ) ^ (n + 1)) * (n + 1)

theorem problem_7_1_102 :
    (∀ x, ClusterPt x (map alternatingEscape atTop) ↔ x = 0) ∧
      ¬ ∃ x, map alternatingEscape atTop ≤ 𝓝 x := by
  have zeros : Tendsto (alternatingEscape ∘ (fun n : ℕ => 2*n + 1)) atTop (𝓝 0) := by
    have same : alternatingEscape ∘ (fun n : ℕ => 2*n + 1) = fun _ => (0 : ℝ) := by
      ext n
      simp [alternatingEscape, show 2*n+1+1 = 2*(n+1) by omega, pow_mul]
    rw [same]
    exact tendsto_const_nhds
  have clusters : ∀ x, ClusterPt x (map alternatingEscape atTop) ↔ x = 0 := by
    intro point
    refine ⟨fun cluster => ?_, fun same => same.symm ▸
      problem_7_1_2_subsequence (show StrictMono (fun n : ℕ => 2*n+1) by
        intro i j less; change 2*i + 1 < 2*j + 1; omega) zeros⟩
    by_contra away
    have near := (isOpen_ne_fun continuous_id (continuous_const (y := (0 : ℝ)))).mem_nhds away
    obtain ⟨bound, above⟩ := exists_nat_gt (point + 1)
    obtain ⟨n, late, nonzero, below⟩ := frequently_atTop.1
      (mapClusterPt_iff_frequently.1 (show NetCluster alternatingEscape point from cluster)
        _ (inter_mem near (Iio_mem_nhds (show point < point + 1 by linarith)))) bound
    change alternatingEscape n ≠ 0 at nonzero
    change alternatingEscape n < point + 1 at below
    have larger : (bound : ℝ) ≤ n := by exact_mod_cast late
    rcases Nat.even_or_odd (n+1) with even | odd
    · exact nonzero (by simp [alternatingEscape, even.neg_one_pow])
    · rw [alternatingEscape, odd.neg_one_pow] at below
      linarith [(show (0 : ℝ) ≤ n by positivity)]
  refine ⟨clusters, ?_⟩
  rintro ⟨point, limit⟩
  obtain rfl := (clusters point).1 (ClusterPt.of_le_nhds limit)
  obtain ⟨start, small⟩ := eventually_atTop.1
    (show ∀ᶠ n in atTop, alternatingEscape n < 1 from limit (Iio_mem_nhds zero_lt_one))
  have impossible := small (2 * start) (by omega)
  simp [alternatingEscape, pow_succ, pow_mul] at impossible
  linarith [(show (0 : ℝ) ≤ start by positivity)]
abbrev UniqueClusterWithoutLimit := problem_7_1_102

theorem problem_7_1_105_b : ∃ (F : Filter Bool) (proper : F.NeBot) (net : F.setsᵒᵈ → Bool),
    Associated (p052_l50 F) net ∧ ClusterPt true F ∧ ¬ MapClusterPt true atTop net := by
  let F := (⊤ : Filter Bool)
  haveI : F.NeBot := by unfold F; infer_instance
  letI : Nonempty F.setsᵒᵈ := (p052_l50 F).inhabited.to_subtype
  letI : IsDirectedOrder F.setsᵒᵈ := example_3_3_5 (p052_l50 F)
  refine ⟨F, inferInstance, fun _ => false, fun i => ?_, ClusterPt.top, ?_⟩
  · have full : i.val = univ := Filter.mem_top.mp i.property
    rw [full]; trivial
  · simp [mapClusterPt_def, Filter.map_const, ClusterPt, nhds_discrete, ← principal_singleton]
abbrev SelectionCanLoseCluster := problem_7_1_105_b

theorem problem_7_1_106 (closed : ClosedGraph f) : KCFunction f := by
  intro K compact
  apply isClosed_iff_forall_filter.2
  intro y imageFilter proper supported limit
  let source := 𝓟 K ⊓ comap f imageFilter
  have equality : map f source = imageFilter := by
    unfold source
    rw [Filter.push_pull, map_principal, inf_eq_right.2 supported]
  have sourceProper : source.NeBot := by
    exact ⟨fun collapse => proper.ne (by rw [← equality, collapse, map_bot])⟩
  obtain ⟨point, member, G, good, finer, converges⟩ :=
    problem_7_1_11.1 compact source sourceProper inf_le_left
  have imageLimit : Tendsto f G (𝓝 y) := (map_mono finer).trans (equality.le.trans limit)
  have pointLimit : Tendsto id G (𝓝 point) := tendsto_id.mono_right converges
  have same : y = f point := by
    change (point,y) ∈ Graph f
    exact IsClosed.mem_of_tendsto closed (pointLimit.prodMk_nhds imageLimit)
      (Eventually.of_forall fun _ => rfl)
  exact ⟨point, member, same.symm⟩
abbrev ClosedGraphCompactImageByFilters := @problem_7_1_106

theorem problem_7_1_107 (closed : ClosedGraph f) {K : Set Y} (compact : IsCompact K) :
    IsClosed (f ⁻¹' K) := by
  apply isClosed_iff_forall_filter.2
  intro point source proper supported limit
  obtain ⟨y, member, G, good, finer, converges⟩ :=
    problem_7_1_11.1 compact (map f source) inferInstance
      (le_principal_iff.2 (mem_map.2 (le_principal_iff.1 supported)))
  let lift := source ⊓ comap f G
  have equality : map f lift = G := by
    unfold lift
    rw [Filter.push_pull, inf_eq_right.2 finer]
  haveI : lift.NeBot := ⟨fun collapse => good.ne (by rw [← equality, collapse, map_bot])⟩
  have imageLimit : Tendsto f lift (𝓝 y) := equality.le.trans converges
  have pointLimit : Tendsto id lift (𝓝 point) :=
    tendsto_id.mono_right (inf_le_left.trans limit)
  have same : y = f point := by
    change (point,y) ∈ Graph f
    exact IsClosed.mem_of_tendsto closed (pointLimit.prodMk_nhds imageLimit)
      (Eventually.of_forall fun _ => rfl)
  change f point ∈ K
  rwa [← same]
abbrev ClosedGraphCompactPreimage := @problem_7_1_107

theorem problem_7_1_108 [CompactSpace Y] (closed : ClosedGraph f) : Continuous f :=
  continuous_iff_isClosed.2 fun _ closedSet => problem_7_1_107 closed closedSet.isCompact
abbrev CompactTargetClosedGraph := @problem_7_1_108

theorem problem_7_1_109 [CompactSpace X] [T2Space Y] (regular : Continuous f)
    (distinct : Function.Injective f) : IsEmbedding f := by
  let bijection := Equiv.ofInjective f distinct
  have forward : Continuous bijection := regular.subtype_mk _
  have backward := problem_7_1_108 (problem_6_7_7 bijection (problem_6_7_6 forward))
  let homeo : X ≃ₜ range f := ⟨bijection, forward, backward⟩
  exact IsEmbedding.subtypeVal.comp homeo.isEmbedding
abbrev CompactInjectionViaClosedGraph := @problem_7_1_109

theorem problem_7_1_110 [T2Space X] (compact : IsCompact S) : IsClosed S := by
  apply isClosed_iff_forall_filter.2
  intro x F proper supported limit
  obtain ⟨y, inside, G, good, finer, converges⟩ :=
    problem_7_1_11.1 compact F proper supported
  have same := theorem_4_1_2.2.1 (theorem_4_1_2.1.1 (inferInstance : T2Space X))
    G y x converges (finer.trans limit)
  exact same ▸ inside
abbrev CompactClosedByRefinement := @problem_7_1_110

end Wilansky.TopologyForAnalysis.Chapter07
