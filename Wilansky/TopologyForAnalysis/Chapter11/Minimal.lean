import Wilansky.TopologyForAnalysis.Chapter11.Precompact

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter11
open Set Filter Topology UniformSpace Chapter03
open scoped Uniformity SetRel
variable {X : Type*} [UniformSpace X]

def problem_11_3_105_def (F : Filter X) :=
  {A : Set X | ∃ U ∈ 𝓤 X, ∃ S ∈ F, Expansion U S = A}
abbrev ExpandedFamily := @problem_11_3_105_def -- 238:43-44

variable (F : Filter X) [F.NeBot]

theorem problem_11_3_105_a : IsFilterBase (ExpandedFamily F) := by
  refine ⟨⟨_,univ,univ_mem,univ,univ_mem,rfl⟩,?_,?_⟩
  · rintro _ ⟨U,member,A,large,rfl⟩
    obtain ⟨x,hit⟩ := Filter.nonempty_of_mem large
    exact ⟨x,expanded.mpr ⟨x,hit,refl_mem_uniformity member⟩⟩
  · rintro _ ⟨U,first,A,left,rfl⟩ _ ⟨V,second,B,right,rfl⟩
    refine ⟨_,⟨U ∩ V,inter_mem first second,A ∩ B,inter_mem left right,rfl⟩,?_⟩
    intro x here
    obtain ⟨y,⟨a,b⟩,one,two⟩ := expanded.mp here
    exact ⟨expanded.mpr ⟨y,a,one⟩,expanded.mpr ⟨y,b,two⟩⟩
abbrev ExpansionsFormFilterBase := @problem_11_3_105_a -- 238:44-45

def rounded := BaseFilter (problem_11_3_105_a F)

theorem belowRounded : F ≤ rounded F := by
  rintro _ ⟨_,⟨U,member,A,large,rfl⟩,inside⟩
  exact mem_of_superset large fun x hit => inside (expanded.mpr ⟨x,hit,refl_mem_uniformity member⟩)

theorem problem_11_3_105_b (x : X) : rounded F ≤ 𝓝 x ↔ F ≤ 𝓝 x := by
  refine ⟨fun limit => (belowRounded F).trans limit,fun limit A near => ?_⟩
  obtain ⟨U,member,inside⟩ := UniformSpace.mem_nhds_iff.mp near
  obtain ⟨V,known,small⟩ := comp_mem_uniformity_sets member
  refine ⟨_,⟨V,known,ball x V,limit (ball_mem_nhds _ known),rfl⟩,?_⟩
  intro y hit
  obtain ⟨z,first,second⟩ := expanded.mp hit
  exact inside (small ⟨z,first,second⟩)
abbrev RoundingPreservesEveryLimit := @problem_11_3_105_b -- 238:45-46

theorem problem_11_3_105_c : Cauchy (rounded F) ↔ Cauchy F := by
  refine ⟨fun small => small.mono (belowRounded F),fun small => ?_⟩
  apply (p233_l16 (problem_11_3_105_a F)).mp
  intro U member
  obtain ⟨V,known,short⟩ := comp3_mem_uniformity member
  obtain ⟨A,large,inside⟩ := (cauchy_iff.mp small).2 V known
  refine ⟨_,⟨V ∩ ConverseRelation V,inter_mem known (symm_le_uniformity known),A,large,rfl⟩,?_⟩
  rintro ⟨x,y⟩ ⟨first,second⟩
  obtain ⟨a,left,_,back⟩ := expanded.mp first
  obtain ⟨b,right,forward,_⟩ := expanded.mp second
  exact short ⟨a,back,b,inside ⟨left,right⟩,forward⟩
abbrev RoundingPreservesCauchyStatus := @problem_11_3_105_c -- 238:45-46

theorem problem_11_3_201_a (small : Cauchy F) :
    Cauchy (rounded F) ∧ ∀ G : Filter X, Cauchy G → rounded F ≤ G → G = rounded F := by
  refine ⟨(problem_11_3_105_c F).mpr small,fun G cauchy coarser => le_antisymm ?_ coarser⟩
  rintro _ ⟨_,⟨U,member,A,large,rfl⟩,inside⟩
  obtain ⟨B,frequent,close⟩ := (cauchy_iff.mp cauchy).2 U member
  obtain ⟨a,here,also⟩ := Filter.nonempty_of_mem (inter_mem large (belowRounded F (coarser frequent)))
  exact mem_of_superset frequent fun b hit => inside (expanded.mpr ⟨a,here,close ⟨also,hit⟩⟩)
abbrev RoundingGivesMinimalCauchyFilter := @problem_11_3_201_a -- 239:16-18

theorem problem_11_3_201_b (x : X) :
    Cauchy (𝓝 x) ∧ ∀ G : Filter X, Cauchy G → 𝓝 x ≤ G → G = 𝓝 x := by
  have equal := le_antisymm ((problem_11_3_105_b (𝓝 x) x).mpr le_rfl) (belowRounded (𝓝 x))
  simpa only [equal] using problem_11_3_201_a (𝓝 x) cauchy_nhds
abbrev NeighborhoodFilterMinimalCauchy := @problem_11_3_201_b -- 239:17-18

theorem problem_11_3_106 {S : Set X} (complete : IsComplete S) : IsComplete (closure S) := by
  haveI := complete.completeSpace_coe
  let embed := inclusion (subset_closure (s := S))
  have induced : IsUniformInducing embed := by
    apply isUniformInducing_iff_uniformSpace.mpr
    change UniformSpace.comap embed (UniformSpace.comap Subtype.val _) = _
    rw [← UniformSpace.comap_comap]
    rfl
  have dense : DenseRange embed := (denseRange_inclusion_iff _).mpr Subset.rfl
  apply completeSpace_coe_iff_isComplete.mp
  apply completeSpace_extension induced dense
  intro G small
  obtain ⟨x,limit⟩ := CompleteSpace.complete small
  exact ⟨embed x,(induced.uniformContinuous.continuous.tendsto x).mono_left limit⟩
abbrev CompleteClosureWithoutSeparation := @problem_11_3_106 -- 238:47-50 completeSpace_extension

theorem problem_11_3_106_note {S : Set X} (compact : IsCompact S) : IsComplete (closure S) :=
  problem_11_3_106 compact.isComplete
abbrev CompactClosureComplete := @problem_11_3_106_note -- 238:48-50

theorem problem_11_3_108 :
    ∃ B : Set (SetRel ℕ ℕ), UniformSubbase B ∧
      (∀ U ∈ B, ∃ F : Set ℕ, F.Finite ∧ Expansion U F = univ) ∧
      ¬ TotallyBounded (univ : Set ℕ) := by
  let star := fun n : ℕ => {p : ℕ × ℕ | p.1 = p.2 ∨ p.1 = n}
  let B := star '' {0,1}
  refine ⟨B,⟨?_,?_⟩,?_,?_⟩
  · rintro _ ⟨n,_,rfl⟩
    exact fun _ same => Or.inl same
  · intro U member
    refine ⟨B,Subset.rfl,((finite_singleton _).insert _).image _,?_⟩
    rintro ⟨x,y⟩ hit
    have first : x = y ∨ x = 0 := mem_sInter.mp hit _ ⟨0,by simp,rfl⟩
    have second : x = y ∨ x = 1 := mem_sInter.mp hit _ ⟨1,by simp,rfl⟩
    exact (show diagonal ℕ ⊆ U from member) (show x = y by omega)
  · rintro _ ⟨n,_,rfl⟩
    exact ⟨{n},finite_singleton _,eq_univ_of_forall fun x =>
      expanded.mpr ⟨n,rfl,Or.inr rfl⟩⟩
  · intro small
    exact infinite_univ (isCompact_iff_finite.mp (small.isCompact_of_isClosed isClosed_univ))
abbrev SubbasicFiniteNetsDoNotSuffice := problem_11_3_108 -- 238:59-64
end Wilansky.TopologyForAnalysis.Chapter11
