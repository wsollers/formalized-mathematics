import Kinsey.TopologyOfSurfaces.Chapter07.Covering
import Kinsey.TopologyOfSurfaces.Chapter08.Approximation

namespace Kinsey.TopologyOfSurfaces.Chapter07
open Chapter08 Chapter08.Frame Set
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

-- Every nonempty subflag still contains a face through a vertex of
-- the smallest member of the original flag, even if that member is lost.
private lemma flagStar (K : Frame Y) (y : Y) :
    ∃ v, closure {z | K.sd.active z ⊆ K.sd.active y} ⊆ Star K.support v := by
  obtain ⟨s,hs,least⟩ := (K.sd.active y).exists_min_image
    (fun r : K.Tile => r.val.card) (K.sd.live y)
  obtain ⟨v,hv⟩ := tile_live (K := K) s
  refine ⟨v,fun z hz => ?_⟩
  obtain ⟨t,ht⟩ := K.sd.live z
  have member : t ∈ K.sd.active y := by
    obtain ⟨w,hw,sub⟩ := mem_closure_iff.mp hz (Star K.sd.support t) (K.sd.star_open t) ht
    exact (show K.sd.active w ⊆ K.sd.active y from sub) hw
  have sub : s.val ⊆ t.val := by
    rcases flag (K := K) (x := y) (s := s) (t := t) hs member with h|h
    · exact h
    · exact (Finset.eq_of_subset_of_card_le h (least t member)).symm.le
  exact oldFace (K := K) (x := z) (s := t) ht (sub hv)

-- Supplied proof of the refinement assumed in Theorem 7.19 (p. 167).
theorem p173_l13 [CompactSpace Y] (K : Frame Y) {p : X → Y} {n : ℕ}
    (cover : ManifoldCover n p) :
    ∃ k, ∀ y, ∃ U, BasicNeighborhood p U ∧
      closure {z | (K.iter k).active z ⊆ (K.iter k).active y} ⊆ U := by
  choose U hit basic using cover.2.2.2.2
  obtain ⟨k,small⟩ := p184_l17 K U (fun y => (basic y).1) (fun y => ⟨y,hit y⟩)
  refine ⟨k+1,fun y => ?_⟩
  obtain ⟨v,inside⟩ := flagStar (K.iter k) y
  obtain ⟨a,sub⟩ := small v
  exact ⟨U a,basic a,inside.trans sub⟩
abbrev SubdivideIntoBasicNeighborhoods := @p173_l13

end
end Kinsey.TopologyOfSurfaces.Chapter07
