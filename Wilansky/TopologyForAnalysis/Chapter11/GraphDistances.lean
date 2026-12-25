import Wilansky.TopologyForAnalysis.Chapter11.Initial
import Wilansky.TopologyForAnalysis.Chapter04.Retractions

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace
open scoped Uniformity
variable {X Y : Type*}

section
variable [d : PseudoMetricSpace X] [PseudoMetricSpace Y]

def problem_11_4_11_def (f : X → Y) : PseudoMetricSpace X :=
  Chapter02.asSpace (d := fun x y => dist x y + dist (f x) (f y))
    ⟨fun _ _ => add_nonneg dist_nonneg dist_nonneg,
     fun x y => by rw [dist_comm x y,dist_comm (f x) (f y)],
     fun x => by simp,
     fun x y z => by linarith [dist_triangle x y z,dist_triangle (f x) (f y) (f z)]⟩
abbrev GraphSumDistance := @problem_11_4_11_def -- 245:30-32

theorem graphUniformity (f : X → Y) :
    (GraphSumDistance f).toUniformSpace = d.toUniformSpace ⊓ WeakUniformity f := by
  refine le_antisymm (le_inf ?_ ?_) ?_
  · exact problem_11_1_9 _ _ fun x y => le_add_of_nonneg_right dist_nonneg
  · apply uniformContinuous_iff_le_comap.mp
    apply (@Metric.uniformContinuous_iff X Y (GraphSumDistance f) _ f).mpr
    intro ε positive
    refine ⟨ε,positive,?_⟩
    intro x y close
    change dist x y + dist (f x) (f y) < ε at close
    exact lt_of_le_of_lt (le_add_of_nonneg_left dist_nonneg) close
  · apply UniformSpace.le_def.mpr
    apply (@Metric.uniformity_basis_dist X (GraphSumDistance f)).ge_iff.mpr
    intro ε positive
    have half := half_pos positive
    have first : DistanceStrip (X := X) (ε/2) ∈ 𝓤[d.toUniformSpace ⊓ WeakUniformity f] :=
      UniformSpace.le_def.mp inf_le_left (Metric.uniformity_basis_dist.mem_of_mem half)
    have second : Prod.map f f ⁻¹' DistanceStrip (ε/2) ∈ 𝓤[d.toUniformSpace ⊓ WeakUniformity f] :=
      UniformSpace.le_def.mp inf_le_right
        (preimage_mem_comap (Metric.uniformity_basis_dist.mem_of_mem half))
    apply mem_of_superset (inter_mem first second)
    rintro ⟨x,y⟩ ⟨(one : dist x y < ε/2),(two : dist (f x) (f y) < ε/2)⟩
    change dist x y + dist (f x) (f y) < ε
    linarith

theorem problem_11_4_11 [CompleteSpace X] {f : X → Y} (regular : Continuous f) :
    @CompleteSpace X (GraphSumDistance f).toUniformSpace := by
  rw [graphUniformity]
  exact problem_11_4_10 regular
abbrev ContinuousGraphSumComplete := @problem_11_4_11 -- 245:30-34
theorem problem_11_4_12_b [CompleteSpace X] [CompleteSpace Y] {f : X → Y}
    (closed : IsClosed (range fun x => (x,f x))) :
    @CompleteSpace X (GraphSumDistance f).toUniformSpace := by
  rw [graphUniformity]
  exact problem_11_4_12_a _ closed
abbrev ClosedGraphSumComplete := @problem_11_4_12_b -- 245:35-36
end

theorem completeBySection [UniformSpace X] [UniformSpace Y] [CompleteSpace X]
    {r : X → Y} {s : Y → X} (regular : Continuous r) (uniform : UniformContinuous s)
    (splits : Function.RightInverse s r) : CompleteSpace Y := by
  refine ⟨fun {F} small => ?_⟩
  obtain ⟨x,limit⟩ := CompleteSpace.complete (small.map uniform)
  refine ⟨r x,?_⟩
  simpa only [Tendsto,map_map,show r ∘ s = id from funext splits,map_id] using
    (regular.tendsto x).mono_left limit

theorem problem_11_4_119_a [UniformSpace X] [CompleteSpace X] {S : Set X}
    (retract : Chapter04.Retract S) : CompleteSpace S := by
  obtain ⟨r,regular,splits⟩ := retract
  exact completeBySection regular uniformContinuous_subtype_val splits
abbrev CompleteUniformSpaceRetractComplete := @problem_11_4_119_a -- 247:3-5

variable {ι : Type*} {Z : ι → Type*} [∀ i, UniformSpace (Z i)]

theorem problem_11_4_119_b (anchor : ∀ i, Z i) (i : ι) :
    ∃ s : Z i → ∀ j, Z j, UniformContinuous s ∧ ∀ x, s x i = x := by
  classical
  refine ⟨Function.update anchor i,uniformContinuous_pi.mpr ?_,fun x => Function.update_self _ _ _⟩
  intro j
  by_cases same : j = i
  · subst j
    simp only [Function.update_self]
    exact uniformContinuous_id
  · simpa [Function.update_of_ne same] using
      (uniformContinuous_const : UniformContinuous (fun _ : Z i => anchor j))
abbrev UniformSectionOfProductProjection := @problem_11_4_119_b -- 247:3-5
theorem problem_11_4_119_c [CompleteSpace (∀ i, Z i)] (anchor : ∀ i, Z i) (i : ι) :
    CompleteSpace (Z i) := by
  obtain ⟨s,uniform,splits⟩ := problem_11_4_119_b anchor i
  exact completeBySection (continuous_apply i) uniform splits
abbrev CompleteInhabitedUniformProductHasCompleteFactors := @problem_11_4_119_c -- 247:3-5
theorem problem_11_4_119_d (small : TotallyBounded (univ : Set (∀ i, Z i)))
    (anchor : ∀ i, Z i) (i : ι) : TotallyBounded (univ : Set (Z i)) := by
  obtain ⟨s,_,splits⟩ := problem_11_4_119_b anchor i
  apply (small.image (Pi.uniformContinuous_proj Z i)).subset
  intro x _
  exact ⟨s x,mem_univ _,splits x⟩
abbrev PrecompactInhabitedUniformProductHasPrecompactFactors := @problem_11_4_119_d -- 247:5-6
end Wilansky.TopologyForAnalysis.Chapter11
