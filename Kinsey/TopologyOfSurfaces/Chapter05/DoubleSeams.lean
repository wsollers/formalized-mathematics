import Kinsey.TopologyOfSurfaces.Chapter05.SelfSeams
import Kinsey.TopologyOfSurfaces.Chapter05.SumTable

/-!
Exercise 4.15: two surfaces joined along two pairs of boundary circles. The first joining
makes their connected sum; the second then adds a torus or a Klein bottle to it.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set Topology Function Metric
noncomputable section

/-- The two boundary circles left when two discs are removed from a surface. -/
def twoRims {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) : Circle ⊕ Circle → TwoHoles p q :=
  Sum.elim (firstRim p q d) (secondRim p q d)

lemma twoRims_cont {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) : Continuous (twoRims p q d) :=
  continuous_sum_dom.mpr ⟨Continuous.subtype_mk (continuous_subtype_val.comp p.edge_cont) _,
    Continuous.subtype_mk (continuous_subtype_val.comp q.edge_cont) _⟩

lemma twoRims_inj {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) : Injective (twoRims p q d) := by
  rintro (u | u) (v | v) h
  · exact congrArg Sum.inl (rim_inj' (p.embedding.injective (congrArg Subtype.val h)))
  · exact (disjoint_left.mp d ⟨Chapter01.rim u,rfl⟩
      ⟨Chapter01.rim v,(congrArg Subtype.val h).symm⟩).elim
  · exact (disjoint_left.mp d ⟨Chapter01.rim v,rfl⟩ ⟨Chapter01.rim u,congrArg Subtype.val h⟩).elim
  · exact congrArg Sum.inr (rim_inj' (q.embedding.injective (congrArg Subtype.val h)))

/-- Two discs are removed from each of two surfaces. The first rims are joined by `φ` and the
second rims by `ψ`. -/
abbrev DoubleSew {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p p' : Patch X)
    (q q' : Patch Y) (d : Disjoint (range p.map) (range p'.map))
    (e : Disjoint (range q.map) (range q'.map)) (φ ψ : Circle ≃ₜ Circle) :=
  Sew (fun z => (.inl (twoRims p p' d z) : TwoHoles p p' ⊕ TwoHoles q q'))
    (fun z => .inr (twoRims q q' e (z.map φ ψ)))

lemma doubled {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (p p' : Patch X)
    (q q' : Patch Y) (d : Disjoint (range p.map) (range p'.map))
    (e : Disjoint (range q.map) (range q'.map)) (φ ψ : Circle ≃ₜ Circle) :
    Sewn (fun z => (.inl (twoRims p p' d z) : TwoHoles p p' ⊕ TwoHoles q q'))
      (fun z => .inr (twoRims q q' e (z.map φ ψ)))
      (fun y => (Quotient.mk _ y : DoubleSew p p' q q' d e φ ψ)) :=
  sewn (continuous_inl.comp (twoRims_cont p p' d))
    (continuous_inr.comp ((twoRims_cont q q' e).comp (φ.continuous.sumMap ψ.continuous)))
    (Sum.inl_injective.comp (twoRims_inj p p' d))
    (Sum.inr_injective.comp ((twoRims_inj q q' e).comp (φ.injective.sumMap ψ.injective)))
    fun _ _ => Sum.inl_ne_inr

/-- A disc of a surface which survives the removal of another disc. -/
def spared {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) (z : Chapter01.Disc) : p.rest :=
  ⟨q.map z,fun h => disjoint_left.mp d (p.core_range h) ⟨z,rfl⟩⟩

lemma spared_embedding {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) : IsEmbedding (spared p q d) :=
  within (s := p.coreᶜ) q.embedding fun z => (spared p q d z).2

lemma spared_open {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) :
    IsOpen (spared p q d '' {z | ‖z.val‖ < 1}) := by
  convert q.openCore.preimage (continuous_subtype_val (p := (· ∈ p.coreᶜ))) using 1
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,rfl⟩
  · rintro ⟨z,hz,e⟩; exact ⟨z,hz,Subtype.ext e⟩

lemma spared_edge {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) (w z) : spared p q d w ≠ p.edge z := fun k =>
  disjoint_left.mp d ⟨_,(congrArg Subtype.val k).symm⟩ ⟨w,rfl⟩

lemma joined_closed {A B C D : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] {f : A → B} {g : C → D} (hf : IsClosedEmbedding f)
    (hg : IsClosedEmbedding g) : IsClosedEmbedding (Sum.map f g) := by
  refine .of_continuous_injective_isClosedMap (hf.continuous.sumMap hg.continuous)
    (hf.injective.sumMap hg.injective) fun K hK => ?_
  rw [isClosed_sum_iff] at hK ⊢
  constructor
  · convert hf.isClosedMap _ hK.1 using 1
    ext x; simp
  · convert hg.isClosedMap _ hK.2 using 1
    ext x; simp

/-- Joining two surfaces along two pairs of rims is joining two rims of their connected sum. -/
theorem double_seam {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) (p p' : Patch X) (q q' : Patch Y) (d : Disjoint (range p.map) (range p'.map))
    (e : Disjoint (range q.map) (range q'.map)) (φ : Circle ≃ₜ Circle) :
    ∃ (U V : Patch (ConnectedSum hX hY p q φ)) (f : Disjoint (range U.map) (range V.map)),
      ∀ ψ : Circle ≃ₜ Circle, Nonempty (DoubleSew p p' q q' d e φ ψ ≃ₜ
        Sew (firstRim U V f) (secondRim U V f ∘ ψ)) := by
  letI := hX.1
  letI := hY.1
  have s := summed hX hY p q φ
  let π : p.rest ⊕ q.rest → ConnectedSum hX hY p q φ := Quotient.mk _
  change Sewn _ _ π at s
  let M : Chapter01.Disc → p.rest ⊕ q.rest := fun z => .inl (spared p p' d z)
  let N : Chapter01.Disc → p.rest ⊕ q.rest := fun z => .inr (spared q q' e z)
  have hM : IsEmbedding M := IsEmbedding.inl.comp (spared_embedding p p' d)
  have hN : IsEmbedding N := IsEmbedding.inr.comp (spared_embedding q q' e)
  have oM : IsOpen (M '' {z | ‖z.val‖ < 1}) := by
    have := isOpenMap_inl (Y := q.rest) _ (spared_open p p' d)
    rwa [← image_comp] at this
  have oN : IsOpen (N '' {z | ‖z.val‖ < 1}) := by
    have := isOpenMap_inr (X := p.rest) _ (spared_open q q' e)
    rwa [← image_comp] at this
  have fM (w z) : M w ≠ .inl (p.edge z) ∧ M w ≠ .inr (q.edge (φ z)) :=
    ⟨fun k => spared_edge p p' d w z (Sum.inl_injective k),Sum.inl_ne_inr⟩
  have fN (w z) : N w ≠ .inl (p.edge z) ∧ N w ≠ .inr (q.edge (φ z)) :=
    ⟨Sum.inr_ne_inl,fun k => spared_edge q q' e w (φ z) (Sum.inr_injective k)⟩
  let U := s.patch M hM oM fM
  let V := s.patch N hN oN fN
  have f : Disjoint (range U.map) (range V.map) := s.patch_apart hM hN oM oN fM fN
    (disjoint_left.mpr (by rintro _ ⟨y,rfl⟩ ⟨z,h⟩; exact Sum.inr_ne_inl h))
  have hitU (y) : π y ∈ U.core ↔ y ∈ M '' {z | ‖z.val‖ < 1} := s.patch_hits M hM oM fM y
  have hitV (y) : π y ∈ V.core ↔ y ∈ N '' {z | ‖z.val‖ < 1} := s.patch_hits N hN oN fN y
  refine ⟨U,V,f,fun ψ => ?_⟩
  have cX : IsClosed (p.core ∪ p'.core)ᶜ := (p.openCore.union p'.openCore).isClosed_compl
  have cY : IsClosed (q.core ∪ q'.core)ᶜ := (q.openCore.union q'.openCore).isClosed_compl
  let i : TwoHoles p p' ⊕ TwoHoles q q' → p.rest ⊕ q.rest :=
    Sum.map (fun y => ⟨y.val,fun h => y.2 (.inl h)⟩) (fun y => ⟨y.val,fun h => y.2 (.inl h)⟩)
  have hi : IsClosedEmbedding i := joined_closed
    (inside_closed (s := (p.core ∪ p'.core)ᶜ) (t := p.coreᶜ) (fun x hx k => hx (.inl k)) cX)
    (inside_closed (s := (q.core ∪ q'.core)ᶜ) (t := q.coreᶜ) (fun x hx k => hx (.inl k)) cY)
  let π₁ : TwoHoles p p' ⊕ TwoHoles q q' → TwoHoles U V := fun y => ⟨π (i y),by
    rintro (h | h)
    · obtain ⟨z,hz,e⟩ := (hitU _).mp h
      rcases y with y | y
      · exact y.2 (.inr ⟨z,hz,congrArg Subtype.val (Sum.inl_injective e)⟩)
      · exact Sum.inl_ne_inr e
    · obtain ⟨z,hz,e⟩ := (hitV _).mp h
      rcases y with y | y
      · exact Sum.inr_ne_inl e
      · exact y.2 (.inr ⟨z,hz,congrArg Subtype.val (Sum.inr_injective e)⟩)⟩
  have s₁ : Sewn (fun z => (.inl (firstRim p p' d z) : TwoHoles p p' ⊕ TwoHoles q q'))
      (fun z => .inr (firstRim q q' e (φ z))) π₁ :=
    s.part hi .subtypeVal (fun _ => rfl) (fun g => by
      obtain ⟨y,hy⟩ := s.quot.surjective g.val
      rcases y with y | y
      · refine ⟨.inl ⟨y.val,?_⟩,hy⟩
        rintro (k | ⟨z,hz,e⟩)
        · exact y.2 k
        · exact g.2 (.inl (hy ▸ (hitU _).mpr ⟨z,hz,congrArg Sum.inl (Subtype.ext e)⟩))
      · refine ⟨.inr ⟨y.val,?_⟩,hy⟩
        rintro (k | ⟨z,hz,e⟩)
        · exact y.2 k
        · exact g.2 (.inr (hy ▸ (hitV _).mpr ⟨z,hz,congrArg Sum.inr (Subtype.ext e)⟩)))
      (fun _ => rfl) fun _ => rfl
  have t : Sewn (π₁ ∘ fun z => .inl (secondRim p p' d z)) (π₁ ∘ fun z => .inr (secondRim q q' e (ψ z)))
      (fun y => (Quotient.mk _ y : Sew (firstRim U V f) (secondRim U V f ∘ ψ))) := handled U V f ψ
  have w := doubled p p' q q' d e φ ψ
  refine p078_l02 w.quot (t.quot.comp s₁.quot) fun x y => ?_
  refine (w.fib x y).trans (Iff.trans ?_ (s₁.both t (fun w z => ⟨fun k => ?_,Sum.inl_ne_inr⟩)
    (fun w z => ⟨Sum.inr_ne_inl,fun k => ?_⟩) x y).symm)
  · unfold TwoSeams
    refine or_congr .rfl ?_
    rw [Sum.exists,Sum.exists]
    exact or_or_or_comm
  · exact disjoint_left.mp d ⟨_,(congrArg Subtype.val (Sum.inl_injective k)).symm⟩ ⟨_,rfl⟩
  · exact disjoint_left.mp e ⟨_,(congrArg Subtype.val (Sum.inr_injective k)).symm⟩ ⟨_,rfl⟩

lemma iterated_model {A : Type} [TopologicalSpace A] [ConnectedSpace A] [CompactSpace A]
    (rA : Reversible A) {W : ℕ → Word} (h : ∀ n, SumOf (Pasted [W (n+1)]) A (Pasted [W (n+2)]))
    (h1 : Nonempty (Pasted [W 1] ≃ₜ A)) {n : ℕ} {X : Type} [t : TopologicalSpace X]
    (i : IteratedSum A n X) : 0 < n ∧ CompactSpace X ∧ ConnectedSpace X ∧
      Nonempty (X ≃ₜ Pasted [W n]) := by
  induction i with
  | one e =>
    obtain ⟨g⟩ := h1
    exact ⟨Nat.one_pos,e.symm.compactSpace,e.symm.surjective.connectedSpace e.symm.continuous,
      ⟨e.trans g.symm⟩⟩
  | @add n X Y _ _ _ hX hA p q φ e ih =>
    obtain ⟨n0,cX,nX,⟨g⟩⟩ := ih
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
    obtain ⟨k⟩ := (h n).every hX hA rA g (.refl _) p q φ
    let u := e.trans k
    have := one_connected (W (n+2))
    exact ⟨Nat.succ_pos _,u.symm.compactSpace,
      u.symm.surjective.connectedSpace u.symm.continuous,⟨u⟩⟩

/-- Any sum of `m` tori is the surface of the word with `m` torus blocks. -/
theorem tori_model {m : ℕ} {X : Type} [TopologicalSpace X] (h : IteratedSum Torus m X) :
    0 < m ∧ CompactSpace X ∧ ConnectedSpace X ∧ Nonempty (X ≃ₜ Pasted [HandleWord m]) := by
  have one : Nonempty (Pasted [HandleWord 1] ≃ₜ Torus) := by
    have : HandleWord 1 = handle 0 := by simp [HandleWord,figure_4_28]
    rw [this]; exact handle_word 0
  obtain ⟨g⟩ := one
  exact iterated_model (W := HandleWord) torus_reversible (fun n => by
    obtain ⟨a,b,p,q,φ,k⟩ := handles_add n 0
    exact ⟨a,p071_l27,p,carry g q,φ,k.map fun k => k.trans (sum_carry a b _ p q φ g).some⟩) ⟨g⟩ h

/-- Any sum of `n` projective planes is the surface of the word `a₁a₁ ⋯ aₙaₙ`. -/
theorem planes_model {n : ℕ} {X : Type} [TopologicalSpace X] (h : IteratedSum ProjectivePlane n X) :
    0 < n ∧ CompactSpace X ∧ ConnectedSpace X ∧ Nonempty (X ≃ₜ Pasted [CrosscapWord n]) := by
  have one : Nonempty (Pasted [CrosscapWord 1] ≃ₜ ProjectivePlane) := by
    have : CrosscapWord 1 = [⟨0,true⟩,⟨0,true⟩] := by simp [CrosscapWord,figure_4_31]
    rw [this]; exact plane_word 0
  obtain ⟨g⟩ := one
  have : CompactSpace ProjectivePlane := g.compactSpace
  exact iterated_model (W := CrosscapWord) plane_reversible (fun n => by
    obtain ⟨a,b,p,q,φ,k⟩ := crosscaps_add n 0
    exact ⟨a,p077_l04,p,carry g q,φ,k.map fun k => k.trans (sum_carry a b _ p q φ g).some⟩) ⟨g⟩ h

/-- Exercise 4.15 (p. 86, PDF 92). Two discs are removed from a sum of `m` tori and two from a
sum of `n` projective planes, and the boundary circles are glued in pairs. However the circles
are matched, the surface is the sum of `2m + n + 2` projective planes. -/
theorem exercise_4_15 {m n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Surface X) (hY : Surface Y) (iX : IteratedSum Torus m X)
    (iY : IteratedSum ProjectivePlane n Y) (p p' : Patch X) (q q' : Patch Y)
    (d : Disjoint (range p.map) (range p'.map)) (e : Disjoint (range q.map) (range q'.map))
    (φ ψ : Circle ≃ₜ Circle) :
    Surface (DoubleSew p p' q q' d e φ ψ) ∧
      IteratedSum ProjectivePlane (2*m+n+2) (DoubleSew p p' q q' d e φ ψ) := by
  obtain ⟨m0,cX,nX,⟨f⟩⟩ := tori_model iX
  obtain ⟨n0,cY,nY,⟨g⟩⟩ := planes_model iY
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero m0.ne'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0.ne'
  have hW := exercise_4_7_surface hX hY p q φ
  obtain ⟨U,V,i,h⟩ := double_seam hX hY p p' q q' d e φ
  obtain ⟨h⟩ := h ψ
  have rY := (theorem_4_14_corrected hY).reversible
  obtain ⟨k⟩ := (mixed_add m n).every hX hY rY f g p q φ
  have cW : CompactSpace (ConnectedSum hX hY p q φ) := k.symm.compactSpace
  have nW := sum_connected hX hY p q φ
  have fin {Z : Type} [TopologicalSpace Z] [CompactSpace Z] [ConnectedSpace Z] (hZ : Surface Z)
      {b : Normal} (hb : b.holes = 0) (z : Z ≃ₜ Pasted [b.word])
      (same : ((⟨true,2*(m+1)+(n+1),0,fun _ => by omega⟩ : Normal).add b).word =
        CrosscapWord (2*(m+1)+(n+1)+2)) (r : Patch Z)
      (t : Sew (firstRim U V i) (secondRim U V i ∘ ψ) ≃ₜ
        ConnectedSum hW hZ U r (Homeomorph.refl _)) :
      Surface (DoubleSew p p' q q' d e φ ψ) ∧
        IteratedSum ProjectivePlane (2*(m+1)+(n+1)+2) (DoubleSew p p' q q' d e φ ψ) := by
    obtain ⟨u⟩ := sum_type hW hZ (a := ⟨true,2*(m+1)+(n+1),0,fun _ => by omega⟩) rfl hb k z U r
      (Homeomorph.refl _)
    rw [same] at u
    have c := p078_l10 (n := 2*(m+1)+(n+1)+2) (by omega)
    exact ⟨Surface.pull ((h.trans t).trans u) c.1,c.2.congr ((h.trans t).trans u)⟩
  rcases (exercise_4_18_connected hW U V i).1 ψ with ⟨r,⟨t⟩⟩ | ⟨r,⟨t⟩⟩
  · obtain ⟨z,_,_⟩ := torus_normal
    exact fin p071_l27 (b := ⟨false,1,0,by simp⟩) rfl z (by simp [Normal.add,Normal.word]) r t
  · obtain ⟨z⟩ := klein_named 0 (fun _ => by decide)
    have : ConnectedSpace KleinBottle := by
      have := one_connected (⟨true,2,0,fun _ => by decide⟩ : Normal).word
      exact z.surjective.connectedSpace z.continuous
    have : CompactSpace KleinBottle := z.compactSpace
    exact fin p073_l16 (b := ⟨true,2,0,fun _ => by decide⟩) rfl z.symm (by simp [Normal.add,Normal.word]) r t
abbrev DoublyJoinedToriAndPlanes := @exercise_4_15

end
end Kinsey.TopologyOfSurfaces.Chapter05
