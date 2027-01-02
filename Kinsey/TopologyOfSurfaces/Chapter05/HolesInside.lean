import Kinsey.TopologyOfSurfaces.Chapter04.PastedPoints
import Kinsey.TopologyOfSurfaces.Chapter05.DiscFamilies
import Kinsey.TopologyOfSurfaces.Chapter05.SameDiagram

/-!
Figure 4.61: a connected triangulated surface with boundary has a planar diagram with its holes in
the middle. The diagram is one polygon whose sides are glued in pairs, and the holes are round
discs inside the polygon that touch neither its sides nor each other.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Set Topology Function
open Chapter04.Words hiding side
noncomputable section

/-- The polygon of the word `w`, with `k` separate discs in its interior removed, becomes `X` when
the sides are glued as `w` says. Gluing changes nothing else. -/
def MiddleHoles (X : Type) [TopologicalSpace X] (w : Word) (k : ℕ) : Prop :=
  ∃ p : Fin k → Patch Chapter01.Disc,
    (∀ i z, ‖((p i).map z).val‖ < 1) ∧
    (Pairwise fun i j => Disjoint (range (p i).map) (range (p j).map)) ∧
    ∃ f : ↥((⋃ i, (p i).core)ᶜ) → X, IsQuotientMap f ∧
      ∀ x y, f x = f y ↔ tile [w] 0 x.val = tile [w] 0 y.val

private lemma tile_same {w : Word} {x y : Chapter01.Disc} (hx : ‖x.val‖ < 1)
    (h : tile [w] 0 x = tile [w] 0 y) : x = y :=
  congrArg Prod.snd (inner_apart (W := [w]) (x := (0,x)) (y := (0,y)) hx h)

private lemma polygon_onto (w : Word) : Surjective (tile [w] 0) := fun x => by
  obtain ⟨j,z,h⟩ := tile_cover [w] x
  obtain rfl : j = 0 := Fin.ext (by have := j.isLt; simp at this ⊢)
  exact ⟨z,h⟩

/-- Discs removed anywhere from a surface made from one polygon can be placed inside the polygon. -/
theorem holes_inside {X : Type} [TopologicalSpace X] {w : Word} {k : ℕ}
    (hS : Surface (Pasted [w])) (h : Holed X (Pasted [w]) k) : MiddleHoles X w k := by
  haveI := hS.1
  let q : Chapter01.Disc → Pasted [w] := tile [w] 0
  have cq : Continuous q := (tile [w] 0).continuous
  haveI : ConnectedSpace Chapter01.Disc :=
    Subtype.connectedSpace ((convex_closedBall (0:ℂ) 1).isConnected ⟨0,by simp⟩)
  haveI : ConnectedSpace (Pasted [w]) := (show Surjective q from polygon_onto w).connectedSpace cq
  haveI : CompactSpace Chapter01.Disc := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:ℂ) 1)
  have qq : IsQuotientMap q := .of_surjective_continuous (polygon_onto w) cq
  let D : Set Chapter01.Disc := {z | ‖z.val‖ < 1}
  have oD : IsOpen D := isOpen_lt (by fun_prop) continuous_const
  have back {A : Set Chapter01.Disc} (hA : A ⊆ D) : q ⁻¹' (q '' A) = A := by
    refine Subset.antisymm (fun y ⟨x,hx,e⟩ => tile_same (hA hx) e ▸ hx) (subset_preimage_image _ _)
  have oi {A : Set Chapter01.Disc} (hA : A ⊆ D) (oA : IsOpen A) : IsOpen (q '' A) :=
    qq.isOpen_preimage.mp (by rwa [back hA])
  obtain ⟨r,dr,hr⟩ := discs_in hS (oi subset_rfl oD) ⟨q ⟨0,by simp⟩,mem_image_of_mem q (by simp [D])⟩ k
  choose g gD gq using fun i z => hr i (mem_range_self z)
  have ge (i) : q ∘ g i = (r i).map := funext (gq i)
  have qopen : IsOpenEmbedding (fun z : D => q z.val) := by
    refine .of_continuous_injective_isOpenMap (cq.comp continuous_subtype_val)
      (fun x y e => Subtype.ext (tile_same x.2 e)) fun U oU => ?_
    have : (fun z : D => q z.val) '' U = q '' (Subtype.val '' U) := (image_image _ _ _).symm
    rw [this]
    exact oi (Subtype.coe_image_subset _ _) (oD.isOpenMap_subtype_val U oU)
  have gcont (i) : Continuous (g i) := by
    have : Continuous fun z => (⟨g i z,gD i z⟩ : D) :=
      qopen.isEmbedding.continuous_iff.mpr (by
        change Continuous (q ∘ g i); rw [ge]; exact (r i).embedding.continuous)
    exact continuous_subtype_val.comp this
  have gemb (i) : IsEmbedding (g i) :=
    .of_comp (gcont i) cq (by rw [ge]; exact (r i).embedding)
  have core (i) : g i '' {z | ‖z.val‖ < 1} = q ⁻¹' (r i).core := by
    have : (r i).core = q '' (g i '' {z | ‖z.val‖ < 1}) := by rw [← image_comp,ge]; rfl
    rw [this,back]
    rintro _ ⟨z,-,rfl⟩; exact gD i z
  let p (i) : Patch Chapter01.Disc := ⟨g i,gemb i,by
    have := core i; rw [this]; exact (r i).openCore.preimage cq⟩
  have pc : (⋃ i, (p i).core)ᶜ = q ⁻¹' (⋃ i, (r i).core)ᶜ := by
    rw [preimage_compl,preimage_iUnion]
    exact congrArg _ (iUnion_congr core)
  obtain ⟨e⟩ := holed_unique hS h ⟨r,dr,⟨Homeomorph.refl _⟩⟩
  let m : ↥((⋃ i, (p i).core)ᶜ) → ↥((⋃ i, (r i).core)ᶜ) := fun x => ⟨q x.val,by
    exact pc.le x.2⟩
  have cm : Continuous m := (cq.comp continuous_subtype_val).subtype_mk _
  have ms : Surjective m := fun y => by
    obtain ⟨x,hx⟩ := polygon_onto w y.val
    exact ⟨⟨x,pc.ge (by rw [mem_preimage,show q x = y.val from hx]; exact y.2)⟩,Subtype.ext hx⟩
  haveI : CompactSpace ↥((⋃ i, (p i).core)ᶜ) := isCompact_iff_compactSpace.mp
    (isOpen_iUnion fun i => (p i).openCore).isClosed_compl.isCompact
  have mq : IsQuotientMap m := .of_surjective_continuous ms cm
  refine ⟨p,gD,fun i j n => disjoint_left.mpr ?_,e.symm ∘ m,e.symm.isQuotientMap.comp mq,fun x y => ?_⟩
  · rintro _ ⟨a,rfl⟩ ⟨b,hb⟩
    exact disjoint_left.mp (dr n) ⟨a,rfl⟩ ⟨b,by rw [← gq i a,← gq j b]; exact congrArg q hb⟩
  · exact (e.symm.injective.eq_iff).trans Subtype.ext_iff

/-- Figure 4.61. The triangles of a connected surface with boundary can be glued into one polygon
with the holes in its middle and its outer sides matched in pairs. Cutting and pasting then turns
the polygon into a standard one, still with every hole in the middle. There is one hole for each
boundary circle. -/
theorem figure_4_61 {I V : Type*} [DecidableEq V] {X : Type} [TopologicalSpace X]
    [CompactSpace X] [ConnectedSpace X] (T : Triangulation I V X) (h : definition_4_16 T) :
    ∃ (w : Word) (a : Normal), w ≠ [] ∧ Paired w ∧ MiddleHoles X w a.holes ∧
      MiddleHoles X a.word a.holes ∧ Nonempty (Pasted [w] ≃ₜ Pasted [a.word]) ∧
      Nonempty (BoundaryParam X a.holes) := by
  obtain ⟨k,m,n,L,closed,holed,b⟩ := capped_circles T h.1 h.2.1
  have conn := holed.connected
  obtain ⟨z⟩ : Nonempty (MeshSpace L) := inferInstance
  have m0 : 0 < m := Fin.pos z.property.2.1.choose
  obtain ⟨v,ne,hp,⟨e⟩⟩ := develop_mesh m0 closed conn
  obtain ⟨a,_,⟨f⟩⟩ := word_normal hp ne
  exact ⟨v,{a with holes := k},ne,hp,holes_inside (polygon_surface hp ne).1 (holed.congr e),
    holes_inside (word_surface {a with holes := k}) (holed.congr (e.trans f)),⟨f⟩,b⟩
abbrev PlanarDiagramWithHolesInTheMiddle := @figure_4_61

end
end Kinsey.TopologyOfSurfaces.Chapter05
