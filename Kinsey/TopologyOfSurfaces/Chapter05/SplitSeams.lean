import Kinsey.TopologyOfSurfaces.Chapter05.SelfSeams
import Kinsey.TopologyOfSurfaces.Chapter05.AngleTotals

/-!
Exercise 4.18 for surfaces which need not be connected: the two discs may lie in one
component or in two different ones.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
noncomputable section
universe u
variable {X : Type u} [TopologicalSpace X] {A : Set X}

/-- A closed disc inside a part of the space. -/
def Patch.within (p : Patch X) (h : range p.map ⊆ A) : Patch A where
  map z := ⟨p.map z,h ⟨z,rfl⟩⟩
  embedding := p.embedding.codRestrict A _
  openCore := by
    convert p.openCore.preimage (continuous_subtype_val (p := (· ∈ A))) using 1
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,e⟩; exact ⟨z,hz,Subtype.ext e⟩

lemma Patch.within_core (p : Patch X) (h : range p.map ⊆ A) (x : A) :
    x ∈ (p.within h).core ↔ x.val ∈ p.core := by
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,e⟩; exact ⟨z,hz,Subtype.ext e⟩

lemma open_part (hX : Surface X) (oA : IsOpen A) : Surface A := by
  letI := hX.1
  exact ⟨inferInstance,fun x => round_pull oA subset_rfl x x.2 (hX.2 _)⟩

/-- Two open pieces which fill a space form a disjoint union. -/
def joined {B C Y : Type*} [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace Y]
    {f : B → Y} {g : C → Y} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (d : ∀ b c, f b ≠ g c) (h : ∀ y, (∃ b, f b = y) ∨ ∃ c, g c = y) : B ⊕ C ≃ₜ Y :=
  (Equiv.ofBijective (Sum.elim f g) ⟨hf.injective.sumElim hg.injective d,fun y => by
    rcases h y with ⟨b,rfl⟩ | ⟨c,rfl⟩
    · exact ⟨.inl b,rfl⟩
    · exact ⟨.inr c,rfl⟩⟩).toHomeomorphOfContinuousOpen
    (hf.continuous.sumElim hg.continuous) (hf.isOpenMap.sumElim hg.isOpenMap)

lemma open_piece {B Y : Type*} [TopologicalSpace B] [TopologicalSpace Y] {S T : Set Y}
    (oT : IsOpen T) {k : B → Y} (hk : IsEmbedding k) (m : ∀ b, k b ∈ S)
    (r : ∀ y ∈ S, (∃ b, k b = y) ↔ y ∈ T) :
    IsOpenEmbedding fun b => (⟨k b,m b⟩ : S) := by
  refine ⟨hk.codRestrict S m,?_⟩
  convert oT.preimage (continuous_subtype_val (p := (· ∈ S))) using 1
  ext y
  rw [mem_preimage,← r y.val y.2]
  exact ⟨fun ⟨b,e⟩ => ⟨b,congrArg Subtype.val e⟩,fun ⟨b,e⟩ => ⟨b,Subtype.ext e⟩⟩

/-- When both discs lie in an open and closed part, the rest of the space is unchanged. -/
theorem seam_part {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} (cA : IsClopen A)
    (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) (φ : Circle ≃ₜ Circle)
    (hp : range p.map ⊆ A) (hq : range q.map ⊆ A)
    (d' : Disjoint (range (p.within hp).map) (range (q.within hq).map)) :
    Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
      ((Aᶜ : Set X) ⊕ Sew (firstRim (p.within hp) (q.within hq) d')
        (secondRim (p.within hp) (q.within hq) d' ∘ φ))) := by
  have core (x : X) (h : x ∈ p.core ∪ q.core) : x ∈ A := by
    rcases h with h | h
    · exact hp (p.core_range h)
    · exact hq (q.core_range h)
  have hf : IsOpenEmbedding fun b : (Aᶜ : Set X) =>
      (⟨b.val,fun h => b.2 (core _ h)⟩ : TwoHoles p q) :=
    open_piece (S := (p.core ∪ q.core)ᶜ) cA.compl.isOpen .subtypeVal
      (fun (b : (Aᶜ : Set X)) h => b.2 (core _ h)) fun y _ => ⟨by rintro ⟨b,rfl⟩; exact b.2,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  have mg (c : TwoHoles (p.within hp) (q.within hq)) : c.val.val ∈ (p.core ∪ q.core)ᶜ := fun h =>
    c.2 (h.imp (p.within_core hp _).mpr (q.within_core hq _).mpr)
  have hg : IsOpenEmbedding fun c : TwoHoles (p.within hp) (q.within hq) =>
      (⟨c.val.val,mg c⟩ : TwoHoles p q) :=
    open_piece (S := (p.core ∪ q.core)ᶜ) cA.isOpen (IsEmbedding.subtypeVal.comp .subtypeVal)
      mg fun y hy => ⟨by rintro ⟨b,rfl⟩; exact b.val.2,fun h => ⟨⟨⟨y,h⟩,fun k =>
        hy (k.imp (p.within_core hp _).mp (q.within_core hq _).mp)⟩,rfl⟩⟩
  let e := joined hf hg (fun b c h => b.2 (congrArg Subtype.val h ▸ c.val.2)) fun y => by
    by_cases h : y.val ∈ A
    · exact .inr ⟨⟨⟨y.val,h⟩,fun k =>
        y.2 (k.imp (p.within_core hp _).mp (q.within_core hq _).mp)⟩,rfl⟩
    · exact .inl ⟨⟨y.val,h⟩,rfl⟩
  have s := (handled (p.within hp) (q.within hq) d' φ).beside (Aᶜ : Set X)
  obtain ⟨f⟩ := s.same (handled p q d φ) e (Equiv.refl _) (fun _ => rfl) fun _ => rfl
  exact ⟨f.symm⟩

/-- A connected sum made inside an open and closed part leaves the rest unchanged. -/
theorem sum_part {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X}
    (cA : IsClopen A) (hX : Surface X) (hA : Surface A) (hY : Surface Y) (p : Patch X)
    (q : Patch Y) (φ : Circle ≃ₜ Circle) (hp : range p.map ⊆ A) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ
      ((Aᶜ : Set X) ⊕ ConnectedSum hA hY (p.within hp) q φ)) := by
  letI := hX.1
  letI := hY.1
  have core (x : X) (h : x ∈ p.core) : x ∈ A := hp (p.core_range h)
  have hf : IsOpenEmbedding fun b : (Aᶜ : Set X) =>
      (⟨b.val,fun h => b.2 (core _ h)⟩ : p.rest) :=
    open_piece (S := p.coreᶜ) cA.compl.isOpen .subtypeVal
      (fun (b : (Aᶜ : Set X)) h => b.2 (core _ h)) fun y _ => ⟨by rintro ⟨b,rfl⟩; exact b.2,fun h => ⟨⟨y,h⟩,rfl⟩⟩
  have mg (c : (p.within hp).rest) : c.val.val ∈ p.coreᶜ := fun h =>
    c.2 ((p.within_core hp _).mpr h)
  have hg : IsOpenEmbedding fun c : (p.within hp).rest => (⟨c.val.val,mg c⟩ : p.rest) :=
    open_piece (S := p.coreᶜ) cA.isOpen (IsEmbedding.subtypeVal.comp .subtypeVal)
      mg fun y hy => ⟨by rintro ⟨b,rfl⟩; exact b.val.2,fun h => ⟨⟨⟨y,h⟩,fun k =>
        hy ((p.within_core hp _).mp k)⟩,rfl⟩⟩
  let e := joined hf hg (fun b c h => b.2 (congrArg Subtype.val h ▸ c.val.2)) fun y => by
    by_cases h : y.val ∈ A
    · exact .inr ⟨⟨⟨y.val,h⟩,fun k => y.2 ((p.within_core hp _).mp k)⟩,rfl⟩
    · exact .inl ⟨⟨y.val,h⟩,rfl⟩
  have s := (summed hA hY (p.within hp) q φ).beside (Aᶜ : Set X)
  obtain ⟨f⟩ := s.same (summed hX hY p q φ)
    ((Homeomorph.sumAssoc _ _ _).symm.trans (e.sumCongr (.refl _))) (Equiv.refl _)
    (fun _ => rfl) fun _ => rfl
  exact ⟨f.symm⟩

/-- When the two discs lie in complementary open and closed parts, joining their rims is the
connected sum of the parts. -/
theorem seam_parts {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} (cA : IsClopen A)
    (hA : Surface A) (hB : Surface (Aᶜ : Set X))
    (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) (φ : Circle ≃ₜ Circle)
    (hp : range p.map ⊆ A) (hq : range q.map ⊆ Aᶜ) :
    Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
      ConnectedSum hA hB (p.within hp) (q.within hq) φ) := by
  have mf (c : (p.within hp).rest) : c.val.val ∈ (p.core ∪ q.core)ᶜ := by
    rintro (h | h)
    · exact c.2 ((p.within_core hp _).mpr h)
    · exact hq (q.core_range h) c.val.2
  have mg (c : (q.within hq).rest) : c.val.val ∈ (p.core ∪ q.core)ᶜ := by
    rintro (h | h)
    · exact c.val.2 (hp (p.core_range h))
    · exact c.2 ((q.within_core hq _).mpr h)
  have hf : IsOpenEmbedding fun c : (p.within hp).rest => (⟨c.val.val,mf c⟩ : TwoHoles p q) :=
    open_piece (S := (p.core ∪ q.core)ᶜ) cA.isOpen (IsEmbedding.subtypeVal.comp .subtypeVal)
      mf fun y hy => ⟨by rintro ⟨b,rfl⟩; exact b.val.2,fun h => ⟨⟨⟨y,h⟩,fun k =>
        hy (.inl ((p.within_core hp _).mp k))⟩,rfl⟩⟩
  have hg : IsOpenEmbedding fun c : (q.within hq).rest => (⟨c.val.val,mg c⟩ : TwoHoles p q) :=
    open_piece (S := (p.core ∪ q.core)ᶜ) cA.compl.isOpen
      (IsEmbedding.subtypeVal.comp .subtypeVal)
      mg fun y hy => ⟨by rintro ⟨b,rfl⟩; exact b.val.2,fun h => ⟨⟨⟨y,h⟩,fun k =>
        hy (.inr ((q.within_core hq _).mp k))⟩,rfl⟩⟩
  let e := joined hf hg (fun b c h => c.val.2 (congrArg Subtype.val h ▸ b.val.2)) fun y => by
    by_cases h : y.val ∈ A
    · exact .inl ⟨⟨⟨y.val,h⟩,fun k => y.2 (.inl ((p.within_core hp _).mp k))⟩,rfl⟩
    · exact .inr ⟨⟨⟨y.val,h⟩,fun k => y.2 (.inr ((q.within_core hq _).mp k))⟩,rfl⟩
  obtain ⟨f⟩ := (summed hA hB (p.within hp) (q.within hq) φ).same (handled p q d φ) e
    (Equiv.refl _) (fun _ => rfl) fun _ => rfl
  exact ⟨f.symm⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Set Topology Function Metric
noncomputable section

lemma part_clopen {X : Type*} [TopologicalSpace X] (hX : Surface X) (x : X) :
    IsClopen (connectedComponent x) := by
  letI := hX.1
  exact ⟨isClosed_connectedComponent,
    Angles.component_open (fun z => .inl (hX.2 z)) x⟩

lemma disc_inside {X : Type*} [TopologicalSpace X] (p : Patch X) (z : Chapter01.Disc) :
    range p.map ⊆ connectedComponent (p.map z) := by
  haveI : ConnectedSpace Chapter01.Disc := isConnected_iff_connectedSpace.mp
    ((convex_closedBall (0:ℂ) 1).isConnected ⟨0,by simp⟩)
  exact (isConnected_range p.embedding.continuous).isPreconnected.subset_connectedComponent
    ⟨z,rfl⟩

/-- Exercise 4.18, second part (p. 86, PDF 92). Two discs are removed from any surface and the
two rims are joined. If the discs lie in one component, the result is the connected sum with a
torus or with a Klein bottle, and each occurs for a suitable joining. If they lie in different
components, it is the connected sum of the component of the first with the rest of the surface. -/
theorem exercise_4_18_type {X : Type} [TopologicalSpace X] (hX : Surface X)
    (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) :
    (connectedComponent (p.map (Chapter01.rim 1)) = connectedComponent (q.map (Chapter01.rim 1)) →
      (∀ φ : Circle ≃ₜ Circle,
        (∃ r : Patch Torus, Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hX p071_l27 p r (Homeomorph.refl _))) ∨
        ∃ r : Patch KleinBottle, Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hX p073_l16 p r (Homeomorph.refl _))) ∧
      (∃ φ : Circle ≃ₜ Circle, ∃ r : Patch Torus,
        Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hX p071_l27 p r (Homeomorph.refl _))) ∧
      ∃ φ : Circle ≃ₜ Circle, ∃ r : Patch KleinBottle,
        Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hX p073_l16 p r (Homeomorph.refl _))) ∧
    (connectedComponent (p.map (Chapter01.rim 1)) ≠ connectedComponent (q.map (Chapter01.rim 1)) →
      ∀ φ : Circle ≃ₜ Circle,
      ∃ (A : Set X) (hA : Surface A) (hB : Surface (Aᶜ : Set X)) (hp : range p.map ⊆ A)
        (hq : range q.map ⊆ Aᶜ), A = connectedComponent (p.map (Chapter01.rim 1)) ∧
        Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hA hB (p.within hp) (q.within hq) φ)) := by
  letI := hX.1
  let A := connectedComponent (p.map (Chapter01.rim 1))
  have cA : IsClopen A := part_clopen hX _
  have hA : Surface A := open_part hX cA.isOpen
  have hp : range p.map ⊆ A := disc_inside p _
  constructor
  · intro same
    have hq : range q.map ⊆ A := (disc_inside q _).trans same.ge
    have d' : Disjoint (range (p.within hp).map) (range (q.within hq).map) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x,rfl⟩ ⟨y,h⟩
      exact disjoint_left.mp d ⟨x,rfl⟩ ⟨y,congrArg Subtype.val h⟩
    haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
    obtain ⟨all,⟨α,r,⟨a⟩⟩,β,s,⟨b⟩⟩ := exercise_4_18_connected hA _ _ d'
    have go {Z : Type} [TopologicalSpace Z] (hZ : Surface Z) (φ : Circle ≃ₜ Circle) (r : Patch Z)
        (t : Sew (firstRim (p.within hp) (q.within hq) d')
          (secondRim (p.within hp) (q.within hq) d' ∘ φ) ≃ₜ
            ConnectedSum hA hZ (p.within hp) r (Homeomorph.refl _)) :
        Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
          ConnectedSum hX hZ p r (Homeomorph.refl _)) := by
      obtain ⟨f⟩ := seam_part cA p q d φ hp hq d'
      obtain ⟨g⟩ := sum_part cA hX hA hZ p r (Homeomorph.refl _) hp
      exact ⟨(f.trans ((Homeomorph.refl _).sumCongr t)).trans g.symm⟩
    exact ⟨fun φ => (all φ).imp (fun ⟨r,⟨t⟩⟩ => ⟨r,go _ φ r t⟩) (fun ⟨r,⟨t⟩⟩ => ⟨r,go _ φ r t⟩),
      ⟨α,r,go _ α r a⟩,β,s,go _ β s b⟩
  · intro other φ
    have hq : range q.map ⊆ Aᶜ := (disc_inside q (Chapter01.rim 1)).trans
      (disjoint_left.mp (connectedComponent_disjoint other.symm))
    have hB : Surface (Aᶜ : Set X) := open_part hX cA.compl.isOpen
    exact ⟨A,hA,hB,hp,hq,rfl,seam_parts cA hA hB p q d φ hp hq⟩
abbrev SelfGluedSurfaceType := @exercise_4_18_type

end
end Kinsey.TopologyOfSurfaces.Chapter05
