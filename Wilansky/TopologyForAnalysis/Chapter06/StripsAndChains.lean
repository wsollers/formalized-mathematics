import Wilansky.TopologyForAnalysis.Chapter06.SimpleExtensions
import Wilansky.TopologyForAnalysis.Chapter02.RightHalfOpen

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter TopologicalSpace Chapter02

abbrev vertical := induced (Prod.fst : ℝ × ℝ → ℝ) inferInstance
abbrev horizontal := induced (Prod.snd : ℝ × ℝ → ℝ) inferInstance

theorem problem_6_2_101_a :
    @Dense _ vertical (diagonal ℝ) ∧ @Dense _ horizontal (diagonal ℝ) ∧
    ¬ @Dense _ (vertical ⊓ horizontal) (diagonal ℝ) := by
  refine ⟨?_,?_,problem_2_6_7_b.2⟩
  · apply (@dense_iff_inter_open _ vertical _).mpr
    rintro _ ⟨U,_,rfl⟩ ⟨point,member⟩
    exact ⟨(point.1,point.1),member,rfl⟩
  · apply (@dense_iff_inter_open _ horizontal _).mpr
    rintro _ ⟨U,_,rfl⟩ ⟨point,member⟩
    exact ⟨(point.2,point.2),member,rfl⟩
abbrev DiagonalDenseOnlyInIndividualStripTopologies := problem_6_2_101_a

theorem problem_6_2_101_b {X : Type*} (t u : TopologicalSpace X) {S : Set X}
    (dense : @Dense X t S) : @Dense X (t ⊔ u) S :=
  (@dense_iff_inter_open X (t ⊔ u) S).mpr fun U opened inhabited =>
    (@dense_iff_inter_open X t S).mp dense U (isOpen_sup.mp opened).1 inhabited
abbrev InfInheritsDensity := @problem_6_2_101_b

theorem problem_6_2_109 : let cross := {p : ℝ × ℝ | |p.1| < 1 ∨ |p.2| < 1}
    cross ∈ @nhds _ vertical (0,0) ∧ cross ∈ @nhds _ horizontal (0,0) ∧
    cross ∉ @nhds _ (vertical ⊔ horizontal) (0,0) := by
  have opened : IsOpen {x : ℝ | |x| < 1} := isOpen_lt continuous_abs continuous_const
  have first : IsOpen[vertical] {p : ℝ × ℝ | |p.1| < 1} := ⟨_,opened,rfl⟩
  have second : IsOpen[horizontal] {p : ℝ × ℝ | |p.2| < 1} := ⟨_,opened,rfl⟩
  refine ⟨mem_of_superset (@IsOpen.mem_nhds _ vertical (0,0) _ first (by simp))
      (fun _ h => .inl h),
    mem_of_superset (@IsOpen.mem_nhds _ horizontal (0,0) _ second (by simp))
      (fun _ h => .inr h),?_⟩
  intro near
  obtain ⟨W,inside,⟨⟨A,_,eqA⟩,⟨B,_,eqB⟩⟩,member⟩ :=
    (@mem_nhds_iff _ (vertical ⊔ horizontal) _ _).mp near
  have next : (0,1) ∈ W := by rw [← eqA] at member ⊢; exact member
  have corner : (1,1) ∈ W := by rw [← eqB] at next ⊢; exact next
  have bad : |(1:ℝ)| < 1 ∨ |(1:ℝ)| < 1 := inside corner
  norm_num at bad
abbrev CrossNotNeighborhoodInInf := problem_6_2_109

abbrev leftHalfOpen := induced (fun x : ℝ => -x) RightHalfOpenTopology

theorem problem_6_2_103_a : RightHalfOpenTopology ⊓ leftHalfOpen = ⊥ := by
  letI := RightHalfOpenTopology ⊓ leftHalfOpen
  suffices h : DiscreteTopology ℝ from h.eq_bot
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have right : IsOpen (Ico x (x+1)) :=
    (inf_le_left : RightHalfOpenTopology ⊓ leftHalfOpen ≤ RightHalfOpenTopology) _
      (p044_l09 _ _).2
  have left : IsOpen ((fun x : ℝ => -x) ⁻¹' Ico (-x) (-x+1)) :=
    (inf_le_right : RightHalfOpenTopology ⊓ leftHalfOpen ≤ leftHalfOpen) _
      ⟨_,(p044_l09 _ _).2,rfl⟩
  convert right.inter left using 1
  ext y
  simp only [mem_singleton_iff,mem_inter_iff,mem_Ico,mem_preimage]
  constructor
  · rintro rfl; exact ⟨⟨le_rfl,lt_add_one _⟩,le_rfl,lt_add_one _⟩
  rintro ⟨⟨lower,_⟩,upper,_⟩
  exact le_antisymm (neg_le_neg_iff.mp upper) lower
abbrev OppositeHalfOpenSupDiscrete := problem_6_2_103_a

theorem problem_6_2_103_b :
    RightHalfOpenTopology ⊔ leftHalfOpen = (inferInstance : TopologicalSpace ℝ) := by
  apply le_antisymm
  · exact sup_le p044_l13.le (fun _ opened =>
      ⟨_,p044_l13.le _ (opened.preimage continuous_neg),by ext; simp⟩)
  intro U common
  apply isOpen_iff_mem_nhds.mpr
  intro x member
  obtain ⟨V,opened,rfl⟩ := (isOpen_sup.mp common).2
  obtain ⟨b,above,right⟩ := (rightNeighborhood x _).mp
    (@IsOpen.mem_nhds ℝ RightHalfOpenTopology _ _ (isOpen_sup.mp common).1 member)
  obtain ⟨c,leftBound,left⟩ := (rightNeighborhood (-x) V).mp
    (@IsOpen.mem_nhds ℝ RightHalfOpenTopology _ _ opened member)
  refine mem_of_superset (Ioo_mem_nhds (show -c < x by linarith) above) ?_
  intro y hy
  rcases le_total x y with lower | upper
  · exact right ⟨lower,hy.2⟩
  exact left ⟨neg_le_neg upper,by linarith [hy.1]⟩
abbrev OppositeHalfOpenInfEuclidean := problem_6_2_103_b

private def stage (n : ℕ) := nhdsAdjoint 0 (𝓟 (Ici (n+1)))
private theorem stageStrict : StrictAnti stage := by
  intro n m less
  refine lt_of_le_not_ge (fun U opened zero => (Ici_subset_Ici.mpr
    (Nat.succ_le_succ less.le)).trans (opened zero)) ?_
  intro reverse
  have seen : IsOpen[stage m] (insert 0 (Ici (m+1))) :=
    fun _ => subset_insert _ _
  have bad : n+1 ∈ insert 0 (Ici (m+1)) :=
    reverse _ seen (mem_insert _ _) (mem_Ici.mpr le_rfl)
  simp at bad
  omega

theorem problem_6_3_103 : ∃ stages : ℕ → TopologicalSpace ℕ, StrictAnti stages ∧
    ¬ IsOpen[stages 0] {0} ∧ ∀ n, SimpleExtension (stages 0) {0} < stages n := by
  have missing (n : ℕ) : ¬ IsOpen[stage n] {0} := by
    intro opened
    have bad : n+1 ∈ ({0} : Set ℕ) := opened rfl (mem_Ici.mpr le_rfl)
    simp at bad
  refine ⟨stage,stageStrict,missing 0,fun n => lt_of_le_not_ge ?_
    (fun reverse => missing n (reverse _ (extraOpen _ _)))⟩
  intro U _
  apply (@isOpen_iff_forall_mem_open ℕ (SimpleExtension (stage 0) {0}) U).mpr
  intro x member
  refine ⟨{x},singleton_subset_iff.mpr member,?_,rfl⟩
  by_cases zero : x = 0
  · subst x; exact extraOpen _ _
  exact (inf_le_left : SimpleExtension (stage 0) {0} ≤ stage 0) _
    (isOpen_singleton_nhdsAdjoint _ zero)
abbrev IncreasingSequenceBelowSimpleExtension := problem_6_3_103

private def initialOpens (n : ℕ) : TopologicalSpace ℕ where
  IsOpen U := U = univ ∨ U ⊆ Iio n
  isOpen_univ := .inl rfl
  isOpen_inter := by
    rintro U V (rfl|smallU) (rfl|smallV)
    · simp
    · exact .inr (inter_subset_right.trans smallV)
    all_goals exact .inr (inter_subset_left.trans smallU)
  isOpen_sUnion := by
    intro family members
    by_cases whole : univ ∈ family
    · exact .inl (eq_univ_of_univ_subset (subset_sUnion_of_mem whole))
    exact .inr (sUnion_subset fun U member =>
      (members U member).resolve_left (fun same => whole (same ▸ member)))

theorem problem_6_2_104_b : ∃ stages : ℕ → TopologicalSpace ℕ, Antitone stages ∧
    ∃ U, IsOpen[SupTopology stages] U ∧ ∀ n, ¬ IsOpen[stages n] U := by
  refine ⟨initialOpens,?_,Ioi 0,?_,?_⟩
  · intro n m le U opened
    exact Or.imp_right (fun small => small.trans (Iio_subset_Iio le)) opened
  · apply (@isOpen_iff_forall_mem_open ℕ (SupTopology initialOpens) _).mpr
    intro x member
    exact ⟨{x},singleton_subset_iff.mpr member,iInf_le initialOpens (x+1) _
      (.inr (singleton_subset_iff.mpr (Nat.lt_succ_self x))),rfl⟩
  intro n opened
  rcases opened with whole | small
  · exact lt_irrefl 0 (show 0 ∈ Ioi (0:ℕ) by rw [whole]; trivial)
  exact (Nat.not_lt_of_ge (Nat.le_succ n)) (small (show n+1 ∈ Ioi 0 by simp))
abbrev ChainUnionCanMissSupOpen := problem_6_2_104_b

end Wilansky.TopologyForAnalysis.Chapter06
