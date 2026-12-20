import Wilansky.TopologyForAnalysis.Chapter07.UniversalNets
import Wilansky.TopologyForAnalysis.Chapter06.FactorProperties
import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Mathlib.Analysis.Real.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07
open Set Function Filter Topology TopologicalSpace Chapter05 Chapter06
variable {ι : Type*} {spaces : ι → Type*} [∀ i, TopologicalSpace (spaces i)]

theorem theorem_7_4_1 [∀ i, CompactSpace (spaces i)] : CompactSpace (∀ i, spaces i) := by
  apply theorem_7_3_6.2
  intro ultra
  choose point converges using fun i => theorem_7_3_6.1 (inferInstance : CompactSpace (spaces i))
    (ultra.map (eval i))
  refine ⟨point, ?_⟩
  simpa using (tendsto_pi_nhds.2 converges :
    Tendsto id (ultra : Filter (∀ i, spaces i)) (𝓝 point))
abbrev TychonoffViaUltrafilters := @theorem_7_4_1

theorem problem_7_4_101 [∀ i, CompactSpace (spaces i)] : CompactSpace (∀ i, spaces i) := by
  apply problem_7_3_211.2
  intro D order directed inhabited net
  obtain ⟨I, preorder, directedI, inhabitedI, subnet, sub, universal⟩ := problem_7_3_210 net
  have coordinate (i : ι) : ∃ x, Tendsto (fun j => subnet j i) atTop (𝓝 x) := by
    have decides : UniversalNet (fun j => subnet j i) := fun S => universal (eval i ⁻¹' S)
    obtain ⟨x, cluster⟩ := exists_clusterPt_of_compactSpace
      (map (fun j => subnet j i) atTop)
    exact ⟨x, problem_7_3_208_b decides cluster⟩
  choose point converges using coordinate
  exact ⟨I, preorder, directedI, inhabitedI, subnet, point, sub, tendsto_pi_nhds.2 converges⟩
abbrev TychonoffViaUniversalNets := @problem_7_4_101

theorem example_7_4_1 (n : ℕ) :
    IsCompact {x : Fin (n+1) → ℝ | ∑ i, |x i| ^ 2 = 1} := by
  have regular : Continuous (fun x : Fin (n+1) → ℝ => ∑ i, |x i| ^ 2) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).abs.pow 2
  apply (isCompact_univ_pi (fun _ : Fin (n+1) => isCompact_Icc (a := (-1:ℝ)) (b := 1))).of_isClosed_subset
    (isClosed_eq regular continuous_const)
  intro x onSphere i _
  have estimate := Finset.single_le_sum (f := fun j => |x j| ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  change ∑ j, |x j| ^ 2 = (1:ℝ) at onSphere
  rw [onSphere, sq_abs] at estimate
  exact ⟨by nlinarith, by nlinarith⟩
abbrev FiniteDimensionalUnitSphereCompact := example_7_4_1

theorem problem_7_4_1 : ∃ S : Set (ℝ × ℝ), ¬ IsCompact S ∧
    IsCompact (Prod.fst '' S) ∧ IsCompact (Prod.snd '' S) := by
  let S := {p : ℝ × ℝ | p.1 ∈ Icc (0:ℝ) 1 ∧ p.2 ∈ Icc (0:ℝ) 1 ∧ p ≠ (0,0)}
  refine ⟨S, fun compact => ?_, ?_, ?_⟩
  · let seq := fun n : ℕ => (1 / (n+1 : ℝ), (0:ℝ))
    have converges : Tendsto seq atTop (𝓝 (0,0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have member : (0,0) ∈ S := compact.isClosed.mem_of_tendsto converges (.of_forall fun n => by
      have positive : 0 < 1 / (n+1:ℝ) := by positivity
      exact ⟨⟨positive.le, (div_le_iff₀ (by positivity)).2 (by simp)⟩, ⟨le_rfl, zero_le_one⟩,
        fun same => positive.ne' (congrArg Prod.fst same)⟩)
    exact member.2.2 rfl
  · have full : Prod.fst '' S = Icc (0:ℝ) 1 :=
      Subset.antisymm (image_subset_iff.2 fun _ member => member.1)
        fun x inside => ⟨(x,1), ⟨inside, by norm_num, by simp⟩, rfl⟩
    rw [full]; exact isCompact_Icc
  · have full : Prod.snd '' S = Icc (0:ℝ) 1 :=
      Subset.antisymm (image_subset_iff.2 fun _ member => member.2.1)
        fun x inside => ⟨(1,x), ⟨by norm_num, inside, by simp⟩, rfl⟩
    rw [full]; exact isCompact_Icc
abbrev PuncturedSquareHasCompactProjections := problem_7_4_1

theorem problem_7_4_2 {S : Set (∀ i, spaces i)} (closed : IsClosed S)
    (compact : ∀ i, IsCompact (eval i '' S)) : IsCompact S :=
  (isCompact_univ_pi compact).of_isClosed_subset closed fun x member i _ =>
    mem_image_of_mem _ member
abbrev ClosedSetWithCompactProjections := @problem_7_4_2

theorem problem_7_4_104 : CompactSpace Bool ∧
    ¬ @CompactSpace (ℕ → Bool) (BoxTopology fun _ => Bool) := by
  refine ⟨inferInstance, ?_⟩
  letI := BoxTopology (fun _ : ℕ => Bool)
  letI := problem_6_4_102 (A := fun _ : ℕ => Bool)
  intro compact
  haveI : Finite (ℕ → Bool) := finite_of_compact_of_discrete
  exact not_finite (ℕ → Bool)
abbrev InfiniteDiscreteBoxNotCompact := problem_7_4_104

theorem problem_7_4_105 : IsCompact cantorSet := by
  haveI : CompactSpace (ℕ → Bool) := theorem_7_4_1
  exact isCompact_iff_compactSpace.2
    (problem_6_4_103.surjective.compactSpace problem_6_4_103.continuous)
abbrev CantorCompactByBinaryProduct := problem_7_4_105

open Cardinal in
theorem problem_7_4_106 : CompactSpace (Set ℝ → Bool) ∧ T2Space (Set ℝ → Bool) ∧
    ¬ SeparableSpace (Set ℝ → Bool) := by
  refine ⟨inferInstance, inferInstance, fun separable => ?_⟩
  have estimate := problem_5_3_104 (X := Set ℝ → Bool)
  rw [← power_def, mk_bool, mk_set, mk_real] at estimate
  exact (cantor (2 ^ 𝔠)).not_ge estimate
abbrev NonseparableCompactHausdorffCube := problem_7_4_106

end Wilansky.TopologyForAnalysis.Chapter07
