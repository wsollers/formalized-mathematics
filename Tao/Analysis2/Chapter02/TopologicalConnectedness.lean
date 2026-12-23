import Tao.Analysis2.Chapter02.TopologicalCompactness
import Tao.Analysis2.Chapter02.Intervals

/-! PDF 50. Selected continuity and connectedness results without a metric. -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {E : Set X}

theorem connectedTopologyBridge (X : Type*) [TopologicalSpace X] :
    ConnectedTopology X ↔ ConnectedSpace X := by
  constructor
  · rintro ⟨hn, h⟩
    refine { isPreconnected_univ := ?_, toNonempty := hn }
    rintro V W hv hw hc ⟨x,_,hx⟩ ⟨y,_,hy⟩
    by_contra he
    exact h ⟨V,W,hv,hw,⟨x,hx⟩,⟨y,hy⟩,
      disjoint_left.mpr (fun z hz hzw => he ⟨z,mem_univ _,hz,hzw⟩),
      eq_univ_of_univ_subset hc⟩
  · intro h
    refine ⟨h.toNonempty, ?_⟩
    rintro ⟨V,W,hv,hw,⟨x,hx⟩,⟨y,hy⟩,hd,he⟩
    obtain ⟨_,_,hz,hzw⟩ := h.isPreconnected_univ V W hv hw he.ge
      ⟨x,mem_univ _,hx⟩ ⟨y,mem_univ _,hy⟩
    exact disjoint_left.mp hd hz hzw

theorem topConnectedBridge (E : Set X) : TopologicallyConnected E ↔ IsConnected E :=
  (connectedTopologyBridge E).trans isConnected_iff_connectedSpace.symm

theorem p050_l30 {f : X → Y} (hf : TopologicallyContinuous f)
    (hc : TopologicallyConnected E) : TopologicallyConnected (f '' E) := by
  obtain ⟨hn,hp⟩ := (topConnectedBridge _).mp hc
  apply (topConnectedBridge _).mpr
  refine ⟨hn.image f, ?_⟩
  rintro V W hv hw hcover ⟨_,⟨x,hx,rfl⟩,hxv⟩ ⟨_,⟨y,hy,rfl⟩,hyw⟩
  have ho := (p050_l16 f).mp hf
  obtain ⟨z,hz,hzv,hzw⟩ := hp _ _ (ho V hv) (ho W hw)
    (fun _ h => hcover (mem_image_of_mem _ h)) ⟨x,hx,hxv⟩ ⟨y,hy,hyw⟩
  exact ⟨f z,mem_image_of_mem _ hz,hzv,hzw⟩

abbrev TopologicalConnectedImage := @p050_l30

theorem p050_l31 {f : X → ℝ} (hf : TopologicallyContinuous f)
    (hc : TopologicallyConnected E) {a b : X} (ha : a ∈ E) (hb : b ∈ E) {t : ℝ}
    (ht : f a ≤ t ∧ t ≤ f b ∨ f b ≤ t ∧ t ≤ f a) : ∃ c ∈ E, f c = t := by
  have hi := (topConnectedBridge _).mp (p050_l30 hf hc)
  have hs := connectedContainsSegments ((connectedBridge _).mpr hi)
  have aux (x y : X) (hx : x ∈ E) (hy : y ∈ E) (hm : f x ≤ t ∧ t ≤ f y) :
      t ∈ f '' E := by
    rcases hm.1.eq_or_lt with h | h
    · exact ⟨x,hx,h⟩
    exact hs _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) (h.trans_le hm.2) hm
  exact ht.elim (aux a b ha hb) (aux b a hb ha)

abbrev TopologicalIntermediateValue := @p050_l31

theorem exercise_2_5_16_space {f : X → ℝ} (hf : TopologicallyContinuous f)
    (hc : CompactTopology X) :
    (∃ M : ℝ, 0 < M ∧ ∀ x, |f x| ≤ M) ∧ (Nonempty X →
      (∃ x, ∀ y, f y ≤ f x) ∧ ∃ x, ∀ y, f x ≤ f y) := by
  have ht : TopologicallyCompact (univ : Set X) := (topCompactBridge (univ : Set X)).mpr
    (isCompact_univ_iff.mpr ((compactTopologyBridge X).mp hc))
  obtain ⟨⟨M, hM, hb⟩, he⟩ := exercise_2_5_16_extrema hf ht
  refine ⟨⟨M, hM, fun x => hb x (mem_univ _)⟩, fun hn => ?_⟩
  obtain ⟨⟨x,_,hx⟩,⟨y,_,hy⟩⟩ := he univ_nonempty
  exact ⟨⟨x,fun z => hx z (mem_univ _)⟩, y,fun z => hy z (mem_univ _)⟩

abbrev CompactSpaceExtrema := @exercise_2_5_16_space

end

end Tao.Analysis2.Chapter02
