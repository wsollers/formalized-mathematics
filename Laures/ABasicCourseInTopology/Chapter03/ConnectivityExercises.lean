import Laures.ABasicCourseInTopology.Chapter03.Components

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter03
open Set Topology
variable {X : Type*} [TopologicalSpace X]

theorem exercise_3_1_49 {A Z : Set X} (hZ : IsConnected Z)
    (ha : (Z ∩ A).Nonempty) (hb : (Z ∩ Aᶜ).Nonempty) :
    (Z ∩ frontier A).Nonempty := by
  haveI := Subtype.connectedSpace hZ
  obtain ⟨x,hx,xa⟩ := ha
  obtain ⟨y,hy,ya⟩ := hb
  let U := (Subtype.val : Z → X) ⁻¹' A
  have h : U ≠ univ := fun e => ya (show (⟨y,hy⟩ : Z) ∈ U from e.symm ▸ mem_univ _)
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨⟨⟨x,hx⟩,xa⟩,h⟩
  exact ⟨z.val,z.property,continuous_subtype_val.frontier_preimage_subset A hz⟩
abbrev CuttingMeetsBoundary := @exercise_3_1_49

theorem exercise_3_1_50 {M N : Set X} (h : IsConnected M) (h₁ : M ⊆ N) (h₂ : N ⊆ closure M) :
    IsConnected N := h.subset_closure h₁ h₂
abbrev IntermediateConnectedSet := @exercise_3_1_50

theorem exercise_3_1_51_inter :
    ∃ M N : Set (ℝ × ℝ), IsConnected M ∧ IsConnected N ∧ (M ∩ N).Nonempty ∧
      ¬ IsConnected (M ∩ N) := by
  let M := range (fun x : ℝ => (x,(0 : ℝ)))
  let N := range (fun x : ℝ => (x,x^2 - 1))
  have a : ((-1,0) : ℝ × ℝ) ∈ M ∩ N := ⟨⟨_,rfl⟩,⟨-1,by norm_num⟩⟩
  have b : ((1,0) : ℝ × ℝ) ∈ M ∩ N := ⟨⟨_,rfl⟩,⟨1,by norm_num⟩⟩
  refine ⟨M,N,isConnected_range (by fun_prop),isConnected_range (by fun_prop),⟨_,a⟩,fun h => ?_⟩
  obtain ⟨p,⟨⟨u,hu⟩,⟨v,hv⟩⟩,hp⟩ := (h.2.image Prod.fst continuous_fst.continuousOn).Icc_subset
    (mem_image_of_mem _ a) (mem_image_of_mem _ b) (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  have hv0 : v = 0 := (congrArg Prod.fst hv).trans hp
  have he : v^2 - 1 = 0 := congrArg Prod.snd (hv.trans hu.symm)
  norm_num [hv0] at he
abbrev DisconnectedIntersection := exercise_3_1_51_inter

theorem exercise_3_1_51_union :
    ∃ M N : Set ℝ, IsConnected M ∧ IsConnected N ∧ ¬ IsConnected (M ∪ N) := by
  refine ⟨{-1},{1},isConnected_singleton,isConnected_singleton,fun h => ?_⟩
  have h0 := h.2.Icc_subset (Or.inl (mem_singleton (-1))) (Or.inr (mem_singleton 1))
    (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)
  norm_num at h0
abbrev DisconnectedUnion := exercise_3_1_51_union

def RealLinks (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x y : X, ∃ f : ℝ → X, Continuous f ∧ x ∈ range f ∧ y ∈ range f

theorem exercise_3_1_52_counterexample : RealLinks Empty ∧ ¬ ConnectedSpace Empty :=
  ⟨(fun x => nomatch x), fun h => h.toNonempty.elim nofun⟩
abbrev EmptyHasVacuousLinks := exercise_3_1_52_counterexample

-- `Nonempty X` added because of Errata Laures-003.
theorem exercise_3_1_52_corrected (h : RealLinks X) : ConnectedSpace X ↔ Nonempty X := by
  refine ⟨fun hc => hc.toNonempty,fun hn =>
    { toPreconnectedSpace := preconnectedSpace_iff_univ.mpr ?_, toNonempty := hn }⟩
  apply isPreconnected_of_forall_pair
  intro x _ y _
  obtain ⟨f,hf,hx,hy⟩ := h x y
  exact ⟨_,subset_univ _,hx,hy,isPreconnected_range hf⟩
abbrev RealLinksGiveConnectivity := @exercise_3_1_52_corrected

end Laures.ABasicCourseInTopology.Chapter03
