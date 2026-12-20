import Kinsey.TopologyOfSurfaces.Chapter02.Functions
import Mathlib.Topology.Order.IntermediateValue

namespace Kinsey.TopologyOfSurfaces.Chapter02
open Set
noncomputable section

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

def division (S A B : Set X) :=
  S = A ∪ B ∧ A.Nonempty ∧ B.Nonempty ∧ Disjoint A B

theorem exercise_2_29 (S : Set X) : IsPreconnected S ↔
    ¬ ∃ A B, division S A B ∧ relOpen S A ∧ relOpen S B := by
  constructor
  · rintro h ⟨A,B,⟨e,ha,hb,hd⟩,ho,hp⟩
    obtain ⟨U,hu,rfl⟩ := (theorem_2_14_1 (show A ⊆ S by rw [e]; exact subset_union_left)).mp ho
    obtain ⟨V,hv,rfl⟩ := (theorem_2_14_1 (show B ⊆ S by rw [e]; exact subset_union_right)).mp hp
    have hs : S ⊆ U ∪ V := e.subset.trans (union_subset_union inter_subset_right inter_subset_right)
    obtain ⟨x,hx,hxu,hxv⟩ := h U V hu hv hs ha hb
    exact disjoint_left.mp hd ⟨hx,hxu⟩ ⟨hx,hxv⟩
  · intro h U V hu hv hs ha hb
    by_contra hn
    have e : S = (S ∩ U) ∪ (S ∩ V) := by
      rw [← inter_union_distrib_left,inter_eq_self_of_subset_left hs]
    have hd : Disjoint (S ∩ U) (S ∩ V) :=
      disjoint_left.mpr fun x a b => hn ⟨x,a.1,a.2,b.2⟩
    exact h ⟨_,_,⟨e,ha,hb,hd⟩,(theorem_2_14_1 inter_subset_left).mpr ⟨_,hu,rfl⟩,
      (theorem_2_14_1 inter_subset_left).mpr ⟨_,hv,rfl⟩⟩
abbrev NoRelativeOpenSplit := @exercise_2_29

private lemma exchange {S A B : Set X} (hd : division S A B) :
    (relOpen S A ∧ relOpen S B) ↔ (relClosed S A ∧ relClosed S B) := by
  have ha : A ⊆ S := by rw [hd.1]; exact subset_union_left
  have hb : B ⊆ S := by rw [hd.1]; exact subset_union_right
  have h : Disjoint A B := hd.2.2.2
  have e : S \ A = B := by
    ext x
    exact ⟨fun hx => (hd.1.subset hx.1).resolve_left hx.2,
      fun hx => ⟨hb hx,fun hy => disjoint_left.mp h hy hx⟩⟩
  have k : S \ B = A := by
    ext x
    exact ⟨fun hx => (hd.1.subset hx.1).resolve_right hx.2,
      fun hx => ⟨ha hx,fun hy => disjoint_left.mp h hx hy⟩⟩
  rw [exercise_2_22 ha,exercise_2_22 hb,e,k,and_comm]

theorem exercise_2_30 (S : Set X) : IsPreconnected S ↔
    ¬ ∃ A B, division S A B ∧ relClosed S A ∧ relClosed S B := by
  rw [exercise_2_29]
  exact not_congr (exists_congr fun _ => exists_congr fun _ => and_congr_right exchange)
abbrev NoRelativeClosedSplit := @exercise_2_30

private lemma relClosedIff {S A : Set X} (ha : A ⊆ S) :
    relClosed S A ↔ S ∩ closure A ⊆ A := by
  rw [theorem_2_14_2 ha]
  constructor
  · rintro ⟨C,hc,e⟩
    have h := closure_minimal (e.subset.trans inter_subset_right) hc
    exact (inter_subset_inter_right S h).trans e.symm.subset
  · exact fun h => ⟨_,isClosed_closure,Subset.antisymm (subset_inter ha subset_closure) h⟩

theorem definition_2_27 (S : Set X) : IsPreconnected S ↔
    ∀ A B, division S A B → (A ∩ closure B).Nonempty ∨ (B ∩ closure A).Nonempty := by
  rw [exercise_2_30]
  constructor
  · intro h A B hd
    by_contra hnone
    have hn := not_or.mp hnone
    apply h
    refine ⟨A,B,hd,(relClosedIff (by rw [hd.1]; exact subset_union_left)).mpr ?_,
      (relClosedIff (by rw [hd.1]; exact subset_union_right)).mpr ?_⟩
    · rintro x ⟨hx,hc⟩
      exact (hd.1.subset hx).resolve_right (fun hb => hn.2 ⟨x,hb,hc⟩)
    · rintro x ⟨hx,hc⟩
      exact (hd.1.subset hx).resolve_left (fun ha => hn.1 ⟨x,ha,hc⟩)
  · rintro h ⟨A,B,hd,ha,hb⟩
    have a : A ⊆ S := by rw [hd.1]; exact subset_union_left
    have b : B ⊆ S := by rw [hd.1]; exact subset_union_right
    rcases h A B hd with ⟨x,hx,hc⟩ | ⟨x,hx,hc⟩
    · exact disjoint_left.mp hd.2.2.2 hx ((relClosedIff b).mp hb ⟨a hx,hc⟩)
    · exact disjoint_left.mp hd.2.2.2 ((relClosedIff a).mp ha ⟨b hx,hc⟩) hx
abbrev ContactInEveryDivision := @definition_2_27

def gapped : Set ℝ := Icc (-1) 1 \ {0}

theorem figure_2_18 : IsPreconnected (Icc (-1:ℝ) 1) ∧ ¬ IsPreconnected gapped ∧
    division (Icc (-1:ℝ) 1) (Icc (-1) 0) (Ioc 0 1) ∧
    (0:ℝ) ∈ Icc (-1) 0 ∩ closure (Ioc 0 1) := by
  refine ⟨isPreconnected_Icc, ?_, ⟨?_,⟨-1,by norm_num⟩,⟨1,by norm_num⟩,?_⟩, ?_⟩
  · intro h
    obtain ⟨x,hx,he⟩ := h.intermediate_value (a := -1) (b := 1)
      (by norm_num [gapped]) (by norm_num [gapped]) continuousOn_id (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)
    exact hx.2 (mem_singleton_iff.mpr he)
  · ext x
    simp only [mem_union,mem_Icc,mem_Ioc]
    grind
  · exact disjoint_left.mpr fun _ a b => b.1.not_ge a.2
  · rw [closure_Ioc zero_ne_one]; norm_num
abbrev MissingJoint := figure_2_18

theorem figure_2_19 : ¬ IsPreconnected gapped ∧
    ∃ A B, division gapped A B ∧ (1/2:ℝ) ∈ A ∩ closure B := by
  refine ⟨figure_2_18.2.1,gapped ∩ Iic (1/2),Ioc (1/2) 1,
    ⟨?_,⟨-1,by norm_num [gapped]⟩,⟨1,by norm_num⟩,disjoint_left.mpr fun _ a b => b.1.not_ge a.2⟩,?_⟩
  · ext x
    simp only [gapped,mem_sdiff,mem_inter_iff,mem_union,mem_Icc,mem_singleton_iff,mem_Iic,mem_Ioc]
    grind
  · rw [closure_Ioc (by norm_num)]; norm_num [gapped]
abbrev SplitAwayFromGap := figure_2_19

theorem theorem_2_28 : IsPreconnected (Icc (0:ℝ) 1) := isPreconnected_Icc
abbrev UnitIntervalConnected := theorem_2_28

theorem theorem_2_29 {D : Set X} {R : Set Y} {f : D → R}
    (hd : IsPreconnected D) (hc : Continuous f) (ho : Function.Surjective f) :
    IsPreconnected R := by
  letI := Subtype.preconnectedSpace hd
  rw [isPreconnected_iff_preconnectedSpace,preconnectedSpace_iff_univ,← ho.range_eq]
  exact isPreconnected_range hc
abbrev ConnectedOntoImage := @theorem_2_29

theorem p037_l13 (e : X ≃ₜ Y) : PreconnectedSpace X ↔ PreconnectedSpace Y := by
  constructor
  · intro h
    letI := h
    rw [preconnectedSpace_iff_univ, ← e.surjective.range_eq]
    exact isPreconnected_range e.continuous
  · intro h
    letI := h
    rw [preconnectedSpace_iff_univ, ← e.symm.surjective.range_eq]
    exact isPreconnected_range e.symm.continuous
abbrev HomeomorphismPreservesPreconnectedness := @p037_l13

private def horizontal (b : ℝ) : Set XY := range fun x => (x,b)
private def vertical (b : ℝ) : Set XY := range fun y => (b,y)
private lemma lineConnected (b : ℝ) : IsPreconnected (horizontal b) :=
  isPreconnected_range (continuous_id.prodMk continuous_const)

private lemma breaks {A : Set XY} {a b c r : ℝ} (ha : (a,r) ∈ A) (hb : (b,r) ∈ A)
    (hc : c ∈ Icc a b) (hn : ∀ y, (c,y) ∉ A) : ¬ IsPreconnected A := by
  intro h
  obtain ⟨⟨x,y⟩,he,eq⟩ := h.intermediate_value ha hb continuous_fst.continuousOn hc
  change x = c at eq
  subst x
  exact hn y he

theorem exercise_2_31_1 : ∃ A B : Set XY, IsPreconnected A ∧ IsPreconnected B ∧
    ¬ IsPreconnected (A ∩ B) := by
  refine ⟨horizontal 1,range (fun x : ℝ => (x,x^2)),lineConnected 1,
    isPreconnected_range (by fun_prop),breaks (a := -1) (b := 1) (c := 0) (r := 1)
      ⟨⟨-1,rfl⟩,⟨-1,by norm_num⟩⟩ ⟨⟨1,rfl⟩,⟨1,by norm_num⟩⟩ (by norm_num) ?_⟩
  rintro y ⟨⟨a,ha⟩,⟨b,hb⟩⟩
  obtain ⟨_,rfl⟩ := Prod.mk.inj ha
  obtain ⟨rfl,h⟩ := Prod.mk.inj hb
  norm_num at h
abbrev DisconnectedIntersection := exercise_2_31_1

private lemma puncturedLine (c : ℝ) : ¬ IsPreconnected (horizontal 0 \ vertical c) := by
  apply breaks (a := c-1) (b := c+1) (c := c) (r := 0)
  · refine ⟨⟨_,rfl⟩,?_⟩
    rintro ⟨y,e⟩
    linarith [(Prod.mk.inj e).1]
  · refine ⟨⟨_,rfl⟩,?_⟩
    rintro ⟨y,e⟩
    linarith [(Prod.mk.inj e).1]
  · constructor <;> linarith
  · exact fun y h => h.2 ⟨y,rfl⟩

theorem exercise_2_31_2 : ∃ A B : Set XY, IsPreconnected A ∧ IsPreconnected B ∧
    ¬ IsPreconnected (A \ B) :=
  ⟨horizontal 0,vertical 0,lineConnected 0,
    isPreconnected_range (continuous_const.prodMk continuous_id),puncturedLine 0⟩
abbrev DisconnectedDifference := exercise_2_31_2

theorem exercise_2_31_3 : ∃ A B : Set XY, ¬ IsPreconnected A ∧ ¬ IsPreconnected B ∧
    IsPreconnected (A ∪ B) := by
  refine ⟨_,_,puncturedLine 0,puncturedLine 1,?_⟩
  have e : (horizontal 0 \ vertical 0) ∪ (horizontal 0 \ vertical 1) = horizontal 0 := by
    ext ⟨x,y⟩
    simp [horizontal,vertical]
    grind
  rw [e]
  exact lineConnected _
abbrev ConnectedUnion := exercise_2_31_3

end
end Kinsey.TopologyOfSurfaces.Chapter02
