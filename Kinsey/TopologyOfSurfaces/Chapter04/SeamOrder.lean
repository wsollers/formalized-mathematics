import Kinsey.TopologyOfSurfaces.Chapter04.SumUnique

/-!
Gluing along two separate seams gives the same space in either order.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04
open Chapter03 Set Topology Function Metric
noncomputable section

variable {Y Y' G G' H H' S S' T A : Type*} [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace G] [TopologicalSpace G'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace S] [TopologicalSpace S'] [TopologicalSpace T] [TopologicalSpace A]

/-- The points identified when `a z` is matched with `b z`, and `c z` with `d z`. -/
def TwoSeams (a b : S → Y) (c d : T → Y) (x y : Y) : Prop :=
  x = y ∨ ((∃ z, x = a z ∧ y = b z) ∨ ∃ z, x = b z ∧ y = a z) ∨
    ((∃ z, x = c z ∧ y = d z) ∨ ∃ z, x = d z ∧ y = c z)

omit [TopologicalSpace Y] [TopologicalSpace S] [TopologicalSpace T] in
lemma two_seams_swap {a b : S → Y} {c d : T → Y} {x y : Y} :
    TwoSeams a b c d x y ↔ TwoSeams c d a b x y := by
  unfold TwoSeams; exact or_congr .rfl or_comm

namespace Sewn
variable {a b : S → Y} {c d : T → Y} {π : Y → G} {ρ : G → H}

lemma alone (s : Sewn a b π) {x y : Y} (hy : ∀ z, y ≠ a z ∧ y ≠ b z) : π x = π y ↔ x = y := by
  rw [s.fib]
  constructor
  · rintro (h | ⟨z,-,h⟩ | ⟨z,-,h⟩)
    · exact h
    · exact absurd h (hy z).2
    · exact absurd h (hy z).1
  · exact .inl

/-- What two successive gluings identify. -/
lemma both (s : Sewn a b π) (t : Sewn (π ∘ c) (π ∘ d) ρ) (hc : ∀ w z, c w ≠ a z ∧ c w ≠ b z)
    (hd : ∀ w z, d w ≠ a z ∧ d w ≠ b z) (x y : Y) :
    ρ (π x) = ρ (π y) ↔ TwoSeams a b c d x y := by
  have ec (w : T) (x : Y) : π x = (π ∘ c) w ↔ x = c w := s.alone (hc w)
  have ed (w : T) (x : Y) : π x = (π ∘ d) w ↔ x = d w := s.alone (hd w)
  rw [t.fib,s.fib]
  simp only [ec,ed,TwoSeams,or_assoc]

theorem order {π' : Y → G'} {ρ' : G' → H'} (s : Sewn a b π) (t : Sewn (π ∘ c) (π ∘ d) ρ)
    (s' : Sewn c d π') (t' : Sewn (π' ∘ a) (π' ∘ b) ρ') (hc : ∀ w z, c w ≠ a z ∧ c w ≠ b z)
    (hd : ∀ w z, d w ≠ a z ∧ d w ≠ b z) : Nonempty (H ≃ₜ H') :=
  p078_l02 (t.quot.comp s.quot) (t'.quot.comp s'.quot) fun x y => by
    change ρ (π x) = ρ (π y) ↔ ρ' (π' x) = ρ' (π' y)
    rw [s.both t hc hd,s'.both t' (fun z w => ⟨(hc w z).1.symm,(hd w z).1.symm⟩)
      (fun z w => ⟨(hc w z).2.symm,(hd w z).2.symm⟩),two_seams_swap]

/-- Homeomorphic spaces with corresponding seams are glued to homeomorphic spaces. -/
theorem same {a' b' : S' → Y'} {π' : Y' → G'} (s : Sewn a b π) (t : Sewn a' b' π') (e : Y ≃ₜ Y')
    (σ : S ≃ S') (ha : ∀ z, e (a z) = a' (σ z)) (hb : ∀ z, e (b z) = b' (σ z)) :
    Nonempty (G ≃ₜ G') :=
  p078_l02 s.quot (t.quot.comp e.isQuotientMap) fun x y => by
    change _ ↔ π' (e x) = π' (e y)
    rw [s.fib,t.fib,e.injective.eq_iff]
    refine or_congr .rfl (or_congr ⟨?_,?_⟩ ⟨?_,?_⟩)
    · rintro ⟨z,rfl,rfl⟩; exact ⟨σ z,ha z,hb z⟩
    · rintro ⟨z,h,k⟩
      refine ⟨σ.symm z,e.injective ?_,e.injective ?_⟩
      · rw [ha,σ.apply_symm_apply,h]
      · rw [hb,σ.apply_symm_apply,k]
    · rintro ⟨z,rfl,rfl⟩; exact ⟨σ z,hb z,ha z⟩
    · rintro ⟨z,h,k⟩
      refine ⟨σ.symm z,e.injective ?_,e.injective ?_⟩
      · rw [hb,σ.apply_symm_apply,h]
      · rw [ha,σ.apply_symm_apply,k]

lemma post (s : Sewn a b π) (e : G ≃ₜ G') : Sewn a b (e ∘ π) where
  quot := e.isQuotientMap.comp s.quot
  fib x y := by
    change e (π x) = e (π y) ↔ _
    rw [e.injective.eq_iff,s.fib]
  cont_left := s.cont_left
  cont_right := s.cont_right
  inj_left := s.inj_left
  inj_right := s.inj_right
  apart := s.apart

/-- Gluing within a closed part which contains the seams. -/
theorem part [CompactSpace S] [T2Space Y] (s : Sewn a b π) {i : Y' → Y} {j : G' → G} {π' : Y' → G'}
    (hi : IsClosedEmbedding i) (hj : IsEmbedding j) (sq : ∀ y, j (π' y) = π (i y))
    (full : ∀ g, ∃ y, i y ∈ π ⁻¹' {j g}) {a' b' : S → Y'} (ha : ∀ z, i (a' z) = a z)
    (hb : ∀ z, i (b' z) = b z) : Sewn a' b' π' where
  quot := by
    have e : j ∘ π' = π ∘ i := funext sq
    have c : Continuous π' := hj.continuous_iff.mpr (e ▸ s.quot.continuous.comp hi.continuous)
    refine IsClosedMap.isQuotientMap (fun C hC => ?_) c fun g => ?_
    · rw [hj.isClosed_iff]
      refine ⟨_,s.closed _ (hi.isClosedMap C hC),?_⟩
      ext g
      constructor
      · rintro ⟨_,⟨y,hy,rfl⟩,h⟩
        exact ⟨y,hy,hj.injective ((sq y).trans h)⟩
      · rintro ⟨y,hy,rfl⟩
        exact ⟨_,⟨y,hy,rfl⟩,(sq y).symm⟩
    · obtain ⟨y,hy⟩ := full g
      exact ⟨y,hj.injective ((sq y).trans hy)⟩
  fib x y := by
    rw [← hj.injective.eq_iff,sq,sq,s.fib,hi.injective.eq_iff]
    simp only [← ha,← hb,hi.injective.eq_iff]
  cont_left := hi.isEmbedding.continuous_iff.mpr ((funext ha : i ∘ a' = a) ▸ s.cont_left)
  cont_right := hi.isEmbedding.continuous_iff.mpr ((funext hb : i ∘ b' = b) ▸ s.cont_right)
  inj_left u v h := s.inj_left (by rw [← ha,← ha,h])
  inj_right u v h := s.inj_right (by rw [← hb,← hb,h])
  apart u v h := s.apart u v (by rw [← ha,← hb,h])

/-- Gluing described in other coordinates. -/
theorem pull [CompactSpace S] [T2Space Y] (s : Sewn a b π) (e : Y' ≃ₜ Y) {a' b' : S → Y'}
    (ha : ∀ z, e (a' z) = a z) (hb : ∀ z, e (b' z) = b z) : Sewn a' b' (π ∘ e) :=
  s.part e.isClosedEmbedding .id (fun _ => rfl) (fun g => by
    obtain ⟨y,hy⟩ := s.quot.surjective g
    exact ⟨e.symm y,by rw [e.apply_symm_apply]; exact hy⟩) ha hb

/-- Gluing beside another space. -/
theorem beside (s : Sewn a b π) (A : Type*) [TopologicalSpace A] :
    Sewn (Sum.inr ∘ a) (Sum.inr ∘ b) (Sum.map (id : A → A) π) where
  quot := by
    refine isQuotientMap_iff_isClosed.mpr ⟨surjective_id.sumMap s.quot.surjective,fun U => ?_⟩
    rw [isClosed_sum_iff,isClosed_sum_iff,← s.quot.isClosed_preimage]
    rfl
  fib := by
    rintro (x | x) (y | y)
    · simp
    · simp
    · simp
    · simp [s.fib]
  cont_left := continuous_inr.comp s.cont_left
  cont_right := continuous_inr.comp s.cont_right
  inj_left := Sum.inr_injective.comp s.inj_left
  inj_right := Sum.inr_injective.comp s.inj_right
  apart u v h := s.apart u v (Sum.inr_injective h)

/-- A disc away from the seam is a disc of the glued space. -/
def patch [CompactSpace S] [T2Space Y] (s : Sewn a b π) (m : Chapter01.Disc → Y)
    (hm : IsEmbedding m) (om : IsOpen (m '' {z | ‖z.val‖ < 1}))
    (off : ∀ w z, m w ≠ a z ∧ m w ≠ b z) : Patch G where
  map := π ∘ m
  embedding := by
    letI := s.hausdorff
    exact ((s.quot.continuous.comp hm.continuous).isClosedEmbedding fun u v h =>
      hm.injective ((s.alone (off v)).mp h)).isEmbedding
  openCore := by
    rw [← s.quot.isOpen_preimage]
    convert om using 1
    ext x
    constructor
    · rintro ⟨w,hw,h⟩
      exact ⟨w,hw,((s.alone (off w)).mp h.symm).symm⟩
    · rintro ⟨w,hw,rfl⟩
      exact ⟨w,hw,rfl⟩

lemma patch_hits [CompactSpace S] [T2Space Y] (s : Sewn a b π) (m : Chapter01.Disc → Y)
    (hm : IsEmbedding m) (om : IsOpen (m '' {z | ‖z.val‖ < 1}))
    (off : ∀ w z, m w ≠ a z ∧ m w ≠ b z) (y : Y) :
    π y ∈ (s.patch m hm om off).core ↔ y ∈ m '' {z | ‖z.val‖ < 1} := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨w,hw,((s.alone (off w)).mp h.symm).symm⟩
  · rintro ⟨w,hw,rfl⟩
    exact ⟨w,hw,rfl⟩

lemma patch_apart [CompactSpace S] [T2Space Y] (s : Sewn a b π) {m n : Chapter01.Disc → Y}
    (hm hn om on' offm offn) (d : Disjoint (range m) (range n)) :
    Disjoint (range (s.patch m hm om offm).map) (range (s.patch n hn on' offn).map) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨x,rfl⟩ ⟨y,h⟩
  exact disjoint_left.mp d ⟨x,rfl⟩ ⟨y,(s.alone (offm x)).mp h⟩

end Sewn

/-- The gluing which makes a connected sum. -/
lemma summed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) (p : Patch X) (q : Patch Y) (φ : Circle ≃ₜ Circle) :
    Sewn (fun z => (.inl (p.edge z) : p.rest ⊕ q.rest)) (fun z => .inr (q.edge (φ z)))
      (fun y => (Quotient.mk _ y : ConnectedSum hX hY p q φ)) :=
  sewn (continuous_inl.comp p.edge_cont) (continuous_inr.comp (q.edge_cont.comp φ.continuous))
    (Sum.inl_injective.comp p.edge_inj) (Sum.inr_injective.comp (q.edge_inj.comp φ.injective))
    fun _ _ => Sum.inl_ne_inr

/-- The gluing of the two rims left by two separate discs. -/
lemma handled {X : Type*} [TopologicalSpace X] (p q : Patch X)
    (d : Disjoint (range p.map) (range q.map)) (φ : Circle ≃ₜ Circle) :
    Sewn (firstRim p q d) (secondRim p q d ∘ φ)
      (fun y => (Quotient.mk _ y : Sew (firstRim p q d) (secondRim p q d ∘ φ))) := by
  have cont (p : Patch X) : Continuous fun z => p.map (Chapter01.rim z) :=
    continuous_subtype_val.comp p.edge_cont
  exact sewn (Continuous.subtype_mk (cont p) _) ((Continuous.subtype_mk (cont q) _).comp φ.continuous)
    (fun u v h => rim_inj' (p.embedding.injective (congrArg Subtype.val h)))
    (Injective.comp (fun u v h => rim_inj' (q.embedding.injective (congrArg Subtype.val h)))
      φ.injective)
    fun u v h => disjoint_left.mp d ⟨_,rfl⟩ ⟨_,(congrArg Subtype.val h).symm⟩

/-- A homeomorphism which carries one open disc to another matches the boundary circles. -/
lemma rims_match {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {p : Patch X} {q : Patch Y} (e : X ≃ₜ Y) (he : e '' p.core = q.core) :
    ∃ φ : Circle ≃ₜ Circle, ∀ z, e (p.map (Chapter01.rim z)) = q.map (Chapter01.rim (φ z)) := by
  have all : e '' range p.map = range q.map := by
    rw [← p.core_closure,← q.core_closure,e.image_closure,he]
  have edge {Z : Type} [TopologicalSpace Z] (r : Patch Z) : range (fun z => r.map (Chapter01.rim z)) = range r.map \ r.core := by
    ext x
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨mem_range_self _,(r.edge z).2⟩
    · rintro ⟨⟨z,rfl⟩,n⟩
      have h : ‖z.val‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp z.2)
        (not_lt.mp fun h => n ⟨z,h,rfl⟩)
      obtain ⟨u,rfl⟩ := rim_of h
      exact ⟨u,rfl⟩
  have emb {Z : Type} [TopologicalSpace Z] [T2Space Z] (r : Patch Z) : IsEmbedding fun z : Circle => r.map (Chapter01.rim z) := by
    have rc : Continuous Chapter01.rim := by unfold Chapter01.rim; fun_prop
    have ri : Injective Chapter01.rim := fun x y h =>
      Circle.ext (congrArg (fun u : Chapter01.Disc => (u:ℂ)) h)
    exact r.embedding.comp (rc.isClosedEmbedding ri).isEmbedding
  have m : e '' range (fun z => p.map (Chapter01.rim z)) = range fun z => q.map (Chapter01.rim z) := by
    rw [edge,edge,image_sdiff e.injective,all,he]
  let φ := ((emb p).toHomeomorph.trans (e.image _)).trans
    ((Homeomorph.setCongr m).trans (emb q).toHomeomorph.symm)
  refine ⟨φ,fun z => ?_⟩
  have := congrArg Subtype.val ((emb q).toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr m (e.image _ ((emb p).toHomeomorph z))))
  exact this.symm

/-- Changing the coordinates on both circles of a gluing. -/
def retrim (α β : Circle ≃ₜ Circle) : (Circle ≃ₜ Circle) ≃ (Circle ≃ₜ Circle) where
  toFun φ := (α.symm.trans φ).trans β
  invFun φ := (α.trans φ).trans β.symm
  left_inv φ := by ext z; simp
  right_inv φ := by ext z; simp

/-- A homeomorphism which carries two discs to two discs matches the self-gluings, and every
gluing on one side is matched with one on the other. -/
theorem seam_move {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {p q : Patch X} {p' q' : Patch Y} (d : Disjoint (range p.map) (range q.map))
    (d' : Disjoint (range p'.map) (range q'.map)) (e : X ≃ₜ Y) (hp : e '' p.core = p'.core)
    (hq : e '' q.core = q'.core) : ∃ ψ : (Circle ≃ₜ Circle) ≃ (Circle ≃ₜ Circle),
    ∀ φ : Circle ≃ₜ Circle, Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
      Sew (firstRim p' q' d') (secondRim p' q' d' ∘ ψ φ)) := by
  obtain ⟨α,ha⟩ := rims_match e hp
  obtain ⟨β,hb⟩ := rims_match e hq
  let f : TwoHoles p q ≃ₜ TwoHoles p' q' := (e.image _).trans (Homeomorph.setCongr (by
    rw [image_compl_eq e.bijective,image_union,hp,hq]))
  refine ⟨retrim α β,fun φ => (handled p q d φ).same (handled p' q' d' _) f α.toEquiv
    (fun z => Subtype.ext (ha z)) fun z => Subtype.ext ((hb (φ z)).trans ?_)⟩
  change _ = q'.map (Chapter01.rim (β (φ (α.symm (α z)))))
  rw [α.symm_apply_apply]

end
end Kinsey.TopologyOfSurfaces.Chapter04
