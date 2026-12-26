import Wilansky.TopologyForAnalysis.Chapter13.PointExamples
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
open scoped unitInterval

private def peaks : Set (PointwiseMaps I I) :=
  {f | ∀ x : I, ∃ y : I, dist x y < (f.val 0 : ℝ) ∧ 1/2 < (f.val y : ℝ)}

private lemma awayFromFinite {K : Set I} (finite : K.Finite) {r : ℝ} (positive : 0 < r) :
    ∃ B : Set I, B.Finite ∧ Disjoint K B ∧ ∀ x, ∃ y ∈ B, dist x y < r := by
  let cover (y : ↥Kᶜ) := Metric.ball y.val r
  have full : (univ : Set I) ⊆ ⋃ y, cover y := by
    intro x _
    by_contra misses
    have subset : Metric.ball x r ⊆ K := by
      intro y near
      by_contra outside
      exact misses (mem_iUnion.mpr ⟨⟨y,outside⟩,by
        change dist x y < r; rw [dist_comm]; exact near⟩)
    haveI : Infinite I := infinite_coe_iff.mpr (Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one))
    have equal := IsClopen.eq_univ ⟨(finite.subset subset).isClosed,Metric.isOpen_ball⟩
      (Metric.nonempty_ball.mpr positive)
    exact infinite_univ (by rw [← equal]; exact finite.subset subset)
  obtain ⟨indices,covering⟩ := isCompact_univ.elim_finite_subcover cover
    (fun _ => Metric.isOpen_ball) full
  refine ⟨Subtype.val '' (indices : Set ↥Kᶜ),indices.finite_toSet.image _,
    disjoint_left.mpr ?_,fun x => ?_⟩
  · rintro _ member ⟨y,_,rfl⟩
    exact y.property member
  obtain ⟨y,chosen,near⟩ := mem_iUnion₂.mp (covering (mem_univ x))
  exact ⟨y.val,mem_image_of_mem _ chosen,near⟩

private lemma zeroAdherent :
    (⟨fun _ => 0,continuous_const⟩ : PointwiseMaps I I) ∈ closure peaks := by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  apply mem_closure_iff_nhds.mpr
  intro U near
  obtain ⟨K,finite,ε,positive,sufficient⟩ := finiteSupport near
  obtain ⟨r,lower,upper⟩ := exists_between (lt_min positive (by norm_num : (0:ℝ) < 1))
  obtain ⟨B,small,apart,net⟩ := awayFromFinite (finite.insert 0) lower
  obtain ⟨g,zero,one,bounds⟩ := Chapter04.theorem_4_2_11
    (finite.insert 0).isClosed small.isClosed apart
  let f : I → I := fun x => ⟨max r (g x),lower.le.trans (le_max_left _ _),
    max_le (lt_min_iff.mp upper).2.le (bounds x).2⟩
  have regular : Continuous f := (continuous_const.max g.continuous).subtype_mk _
  have low (x : I) (member : x ∈ insert (0 : I) K) : (f x : ℝ) = r := by
    change max r (g x) = r
    rw [show g x = 0 from zero member,max_eq_left lower.le]
  refine ⟨f,sufficient f ?_,⟨⟨f,regular⟩,?_,rfl⟩⟩
  · intro x member
    change dist (f x) (0 : I) < ε
    rw [Subtype.dist_eq,Real.dist_eq,low x (Or.inr member)]
    simpa [abs_of_pos lower] using (lt_min_iff.mp upper).1
  · intro x
    obtain ⟨y,chosen,near⟩ := net x
    refine ⟨y,by simpa [low 0 (Or.inl rfl)] using near,?_⟩
    change (1:ℝ)/2 < max r (g y)
    rw [show g y = 1 from one chosen]
    exact lt_of_lt_of_le (by norm_num : (1:ℝ)/2 < 1) (le_max_right _ _)

theorem problem_13_4_201 : ¬ FrechetUrysohnSpace (PointwiseMaps I I) := by
  intro frechet
  obtain ⟨u,chosen,limit⟩ := mem_closure_iff_seq_limit.mp zeroAdherent
  have point (x : I) : Tendsto (fun n => (u n).val x) atTop (𝓝 0) :=
    tendsto_pi_nhds.mp (tendsto_subtype_rng.mp limit) x
  let high (n : ℕ) := {x | (1:ℝ)/2 < ((u n).val x : ℝ)}
  let tail (k : ℕ) := ⋃ n ≥ k, high n
  have opened (k : ℕ) : IsOpen (tail k) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => isOpen_lt continuous_const
      (continuous_subtype_val.comp (show Continuous (u n).val from (u n).property))
  have dense (k : ℕ) : Dense (tail k) := by
    intro x
    apply mem_closure_iff_nhds.mpr
    intro U near
    obtain ⟨r,positive,inside⟩ := Metric.mem_nhds_iff.mp near
    obtain ⟨n,late,small⟩ := ((eventually_ge_atTop k).and
      ((tendsto_subtype_rng.mp (point 0)).eventually (gt_mem_nhds positive))).exists
    obtain ⟨y,close,large⟩ := chosen n x
    exact ⟨y,inside (by rw [Metric.mem_ball,dist_comm]; exact close.trans small),
      mem_iUnion₂.mpr ⟨n,late,large⟩⟩
  obtain ⟨x,all⟩ := (dense_iInter_of_isOpen_nat opened dense).nonempty
  obtain ⟨k,late⟩ := eventually_atTop.mp ((tendsto_subtype_rng.mp (point x)).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)))
  obtain ⟨n,bound,large⟩ := mem_iUnion₂.mp (mem_iInter.mp all k)
  exact (late n bound).not_ge (le_of_lt large)
abbrev IntervalPointSpaceNotFrechet := problem_13_4_201 -- 318:58 | Finite constraints allow dense peaks at a scale recorded at zero; Baire category rules out a pointwise null sequence of such maps. | dense_iInter_of_isOpen_nat

theorem problem_13_4_116 : ¬ FirstCountableTopology (PointwiseMaps I I) :=
  fun first => problem_13_4_201 p312_l22_a
abbrev IntervalPointSpaceNotFirstCountable := problem_13_4_116 -- 318:53-56 | Even the pointwise interval-to-interval space fails first countability.
theorem p312_l23_b : CountableTightness (PointwiseMaps I I) ∧
    ¬ FrechetUrysohnSpace (PointwiseMaps I I) := ⟨theorem_13_4_1,problem_13_4_201⟩
abbrev TightnessDoesNotGiveSequenceClosure := p312_l23_b -- 312:23-25 | The interval function space separates countable tightness from closure by sequences.

end Wilansky.TopologyForAnalysis.Chapter13
