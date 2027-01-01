import Wilansky.TopologyForAnalysis.Chapter13.JointObstructions
import Wilansky.TopologyForAnalysis.Chapter06.NonnormalPowers
import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter06.SorgenfreyPlane

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter13
open Set Topology TopologicalSpace Filter
variable {X Y F : Type*} [TopologicalSpace Y] {read : F → X → Y}

-- The family contains every constant function because of Errata Wilansky-082.
theorem problem_13_1_102_corrected [Nonempty X] (contains : ∀ y, ∃ f, read f = fun _ => y) :
    @Dense F (SetOpen read {univ}) {f | ∀ x y, read f x = read f y} := by
  letI := SetOpen read {univ}
  intro f
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨g,equal⟩ := contains (read f x)
  have limit : Tendsto (fun _ : Unit => g) (pure ()) (𝓝 f) := by
    apply setOpenLimit.mpr
    rintro S member G opened maps
    obtain rfl := mem_singleton_iff.mp member
    exact Eventually.of_forall fun _ _ _ => by rw [equal]; exact maps (mem_univ x)
  exact mem_closure_of_tendsto limit (Eventually.of_forall fun _ _ _ => by rw [equal])
abbrev WholeTestMakesAllConstantsDense := @problem_13_1_102_corrected -- 302:26-27 | Every map lies in the closure of constants when the family includes them all.
theorem problem_13_1_102_counterexample :
    ¬ @Dense Unit (SetOpen (fun _ : Unit => id : Unit → ℕ → ℕ) {univ})
      {f | ∀ x y : ℕ, (fun _ : Unit => id) f x = (fun _ : Unit => id) f y} := by
  letI := SetOpen (fun _ : Unit => id : Unit → ℕ → ℕ) {univ}
  have empty : {f | ∀ x y : ℕ, (fun _ : Unit => id) f x = (fun _ : Unit => id) f y} = ∅ :=
    eq_empty_iff_forall_notMem.mpr fun _ constant => Nat.zero_ne_one (constant 0 1)
  rw [empty]
  exact fun dense => by simpa using dense ()
abbrev RestrictedFamilyMayLackConstants := problem_13_1_102_counterexample -- 302:26-27 | The family consisting only of the identity on naturals contains no constants.

def Subtests (tests : Set (Set X)) := {S | ∃ A ∈ tests, S ⊆ A}
theorem problem_13_1_103_a (read : F → X → Y) (tests : Set (Set X)) :
    SetOpen read (Subtests tests) ≤ SetOpen read tests :=
  setOpenMono _ fun A member => ⟨A,member,Subset.rfl⟩
abbrev SubsetsGiveFinerWindowTopology := @problem_13_1_103_a -- 302:28-30 | Adjoining all smaller tests refines the generated topology.
private abbrev naturalRead := id (α := ℕ → ℕ)
private lemma notDetecting : ¬ SetOpen naturalRead {univ} ≤ PointTopology naturalRead := by
  intro step
  have limit : Tendsto (fun _ : Unit => fun _ : ℕ => 0) (pure ())
      (@nhds _ (SetOpen naturalRead {univ}) id) := by
    apply setOpenLimit.mpr
    rintro S member G opened maps
    obtain rfl := mem_singleton_iff.mp member
    exact Eventually.of_forall fun _ _ _ => maps (mem_univ 0)
  have pointwise := limit.mono_right (nhds_mono step)
  rw [PointTopology,naturalRead,induced_id,tendsto_pi_nhds] at pointwise
  exact Nat.zero_ne_one (tendsto_nhds_unique tendsto_const_nhds (pointwise 1))
theorem problem_13_1_103_b :
    SetOpen naturalRead (Subtests {univ}) < SetOpen naturalRead {univ} :=
  lt_of_le_not_ge (problem_13_1_103_a _ _) fun reverse =>
    notDetecting (reverse.trans (problem_13_1_4 _ fun x => ⟨univ,rfl,subset_univ _⟩))
abbrev SubsetRefinementCanBeStrict := problem_13_1_103_b -- 302:30-31 | Taking subsets of the whole changes the topology on natural-valued sequences.

def spike (n x : ℕ) : ℕ := if x = n then 1 else 0
lemma spikeLimit : Tendsto spike atTop (𝓝 (fun _ => 0)) := by
  rw [tendsto_pi_nhds]
  intro x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop x] with n after
  simp [spike,after.ne]
theorem problem_13_1_104 :
    (∀ S ∈ (range fun x : ℕ => {x}), ∃ A ∈ ({univ} : Set (Set ℕ)), S ⊆ A) ∧
    ¬ SetOpen naturalRead {univ} ≤ SetOpen naturalRead (range fun x => {x}) ∧
    ¬ SetOpen naturalRead (range fun x => {x}) ≤ SetOpen naturalRead {univ} := by
  refine ⟨fun _ _ => ⟨univ,rfl,subset_univ _⟩,fun step =>
    notDetecting (step.trans (problem_13_1_4 _ fun x => mem_range_self _)),fun reverse => ?_⟩
  have pointwise := (example_13_1_1_limit (read := naturalRead)).mpr
    (tendsto_pi_nhds.mp spikeLimit)
  have all := setOpenLimit.mp (pointwise.mono_right (nhds_mono reverse)) univ rfl {0}
    (isOpen_discrete _) (fun _ _ => rfl)
  obtain ⟨n,small⟩ := all.exists
  simpa [spike,naturalRead] using small (mem_univ n)
abbrev RefinementWithIncomparableWindowTopologies := problem_13_1_104 -- 302:32-35 | Singleton tests refine the whole but constant and moving spike limits distinguish both directions.

private lemma discretePower {X Y : Type*} [TopologicalSpace Y] :
    @CompactTests X Y (X → Y) _ ⊥ id = (inferInstance : TopologicalSpace (X → Y)) := by
  letI : TopologicalSpace X := ⊥
  letI : DiscreteTopology X := ⟨rfl⟩
  exact (example_13_1_2 id).trans induced_id
theorem problem_13_1_105_real : NormalSpace ℝ ∧
    ¬ @NormalSpace (ℝ → ℝ) (@CompactTests ℝ ℝ (ℝ → ℝ) _ ⊥ id) := by
  rw [discretePower]
  exact ⟨inferInstance,Chapter06.problem_6_7_203_b⟩
abbrev RealTargetNotEnoughForNormality := problem_13_1_105_real -- 302:36-37 | A discrete continuum of arguments and real values give a nonnormal power.
theorem problem_13_1_105_discrete : NormalSpace ℕ ∧
    ¬ @NormalSpace (ℝ → ℕ) (@CompactTests ℝ ℕ (ℝ → ℕ) _ ⊥ id) := by
  rw [discretePower]
  exact ⟨inferInstance,Chapter06.problem_6_7_202⟩
abbrev DiscreteTargetNotEnoughForNormality := problem_13_1_105_discrete -- 302:37-38 | A countably infinite discrete target already works.
theorem problem_13_1_105_pair :
    letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
    NormalSpace ℝ ∧ ¬ @NormalSpace (ℝ × ℝ) (CompactTests
      (fun p : ℝ × ℝ => fun i : Bool => if i then p.1 else p.2)) := by
  letI : TopologicalSpace ℝ := Chapter02.RightHalfOpenTopology
  letI := Chapter06.example_6_7_3_a.1
  rw [example_13_1_2]
  refine ⟨inferInstance,fun normal => Chapter06.example_6_7_3_c ?_⟩
  let read := fun p : ℝ × ℝ => fun i : Bool => if i then p.1 else p.2
  have same : PointTopology read = Chapter06.lowerPlane := by
    refine le_antisymm ?_ (Continuous.le_induced (show Continuous read by
      apply continuous_pi; intro i; cases i; exact continuous_snd; exact continuous_fst))
    letI : TopologicalSpace (ℝ × ℝ) := PointTopology read
    have evaluate : Continuous read := continuous_induced_dom
    apply continuous_id_iff_le.mp
    exact ((continuous_apply true).comp evaluate).prodMk ((continuous_apply false).comp evaluate)
  exact same ▸ normal
abbrev TwoArgumentsGiveSorgenfreyPlane := problem_13_1_105_pair -- 302:37-38 | Two discrete arguments recover the nonnormal square of a normal line.
theorem problem_13_1_106 :
    SecondCountableTopology ℕ ∧ FirstCountableTopology ℕ ∧
      letI := @CompactTests ℝ ℕ (ℝ → ℕ) _ ⊥ id
      ¬ FirstCountableTopology (ℝ → ℕ) ∧ ¬ SecondCountableTopology (ℝ → ℕ) := by
  rw [discretePower]
  have failure : ¬ FirstCountableTopology (ℝ → ℕ) := by
    intro first
    have count : Countable ℝ := Chapter06.problem_6_4_6_a (A := fun _ : ℝ => ℕ)
      fun _ => ⟨{0},isOpen_discrete _,singleton_nonempty _,fun equal =>
        Nat.one_ne_zero (show 1 ∈ ({0} : Set ℕ) by rw [equal]; trivial)⟩
    exact not_countable count
  exact ⟨inferInstance,inferInstance,failure,fun second => failure inferInstance⟩
abbrev BothCountabilityPropertiesCanFail := problem_13_1_106 -- 302:39-40 | A second-countable discrete target can yield a space without even first countability.

theorem problem_13_1_108 {tests : Set (Set X)} (singles : ∀ x, {x} ∈ tests)
    (shrink : ∀ f S, S ∈ tests → ∀ G, IsOpen G → MapsTo (read f) S G →
      ∃ H, IsClosed H ∧ H ∈ 𝓝ˢ (read f '' S) ∧ H ⊆ G) :
    @RegularSpace F (SetOpen read tests) := by
  letI := SetOpen read tests
  apply (regularSpace_generateFrom (show SetOpen read tests = generateFrom _ from rfl)).mpr
  rintro _ ⟨S,member,G,opened,rfl⟩ f maps
  obtain ⟨H,closed,near,inside⟩ := shrink f S member G opened maps
  have smaller : Window read S H ⊆ Window read S G := fun _ accepted => accepted.mono_right inside
  apply Filter.disjoint_of_disjoint_of_mem (disjoint_compl_left (a := Window read S H))
    ((problem_13_1_5 singles S closed).isOpen_compl.mem_nhdsSet.mpr
      (compl_subset_compl.mpr smaller))
  exact mem_of_superset ((openWindow member isOpen_interior).mem_nhds
    (mapsTo_iff_image_subset.mpr (subset_interior_iff_mem_nhdsSet.mpr near)))
      (fun _ accepted => accepted.mono_right interior_subset)
abbrev ClosedEnlargementsGiveRegularity := @problem_13_1_108 -- 302:43-48 | Closed neighborhoods of each tested image shrink the open windows. | regularSpace_generateFrom
theorem problem_13_1_109 [TopologicalSpace X] [RegularSpace Y]
    (members : ∀ f, Continuous (read f)) : @RegularSpace F (CompactTests read) := by
  apply problem_13_1_108 (fun _ => isCompact_singleton)
  intro f K compact G opened maps
  obtain ⟨U,openU,inside,small⟩ := (IsCompact.image compact (members f)).exists_isOpen_closure_subset
    (opened.mem_nhdsSet.mpr maps.image_subset)
  exact ⟨closure U,isClosed_closure,mem_of_superset (openU.mem_nhdsSet.mpr inside) subset_closure,small⟩
abbrev RegularTargetRegularCompactOpen := @problem_13_1_109 -- 302:49-51 | Regular targets give regular compact-open spaces of continuous maps. | IsCompact.exists_isOpen_closure_subset

end Wilansky.TopologyForAnalysis.Chapter13
