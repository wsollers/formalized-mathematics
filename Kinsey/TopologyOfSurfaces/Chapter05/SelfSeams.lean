import Kinsey.TopologyOfSurfaces.Chapter04.SphereSeam
import Kinsey.TopologyOfSurfaces.Chapter04.SphereSums
import Kinsey.TopologyOfSurfaces.Chapter05.DiscFamilies
import Kinsey.TopologyOfSurfaces.Chapter05.Caps
import Kinsey.TopologyOfSurfaces.Chapter05.BandOrientation

/-!
Exercise 4.18: removing two discs from a surface and joining the two boundary circles.
Within one component this adds a torus or a Klein bottle; between two components it is
their connected sum.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Set Topology Function Metric
noncomputable section

/-- Replacing the second summand by a homeomorphic surface. -/
lemma sum_carry {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (hX : Surface X) (hY : Surface Y) (hZ : Surface Z) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) (e : Y ≃ₜ Z) :
    Nonempty (ConnectedSum hX hY p q φ ≃ₜ ConnectedSum hX hZ p (carry e q) φ) := by
  let f : q.rest ≃ₜ (carry e q).rest := (e.image _).trans (Homeomorph.setCongr (by
    rw [image_compl_eq e.bijective,carry_core]))
  exact glue_congr (Homeomorph.refl _) f (Equiv.refl _) (fun _ => rfl) fun _ => rfl

lemma within {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {f : A → B} {s : Set B}
    (hf : IsEmbedding f) (h : ∀ z, f z ∈ s) : IsEmbedding fun z => (⟨f z,h z⟩ : s) :=
  hf.codRestrict s h

lemma inside_closed {Z : Type*} [TopologicalSpace Z] {s t : Set Z} (h : s ⊆ t) (hs : IsClosed s) :
    IsClosedEmbedding fun x : s => (⟨x.val,h x.2⟩ : t) := by
  refine ⟨within .subtypeVal _,?_⟩
  convert hs.preimage (continuous_subtype_val (p := (· ∈ t))) using 1
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact y.2
  · exact fun hx => ⟨⟨x.val,hx⟩,rfl⟩

lemma beside_closed {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → B} (hf : IsClosedEmbedding f) : IsClosedEmbedding (Sum.map (id : C → C) f) := by
  refine .of_continuous_injective_isClosedMap (continuous_id.sumMap hf.continuous)
    (injective_id.sumMap hf.injective) fun K hK => ?_
  rw [isClosed_sum_iff] at hK ⊢
  constructor
  · convert hK.1 using 1
    ext x; simp
  · convert hf.isClosedMap _ hK.2 using 1
    ext x; simp

lemma ball_surface : Surface Chapter01.Globe := Surface.pull globeCoordinates p071_l13

lemma turning_refl : Turning (Homeomorph.refl Circle) :=
  ⟨id,continuous_id,strictMono_id,fun _ => rfl,fun _ => rfl⟩

/-- The sphere with two discs removed and their boundaries joined is a torus or a Klein
bottle. Both occur, for suitable ways of joining the circles. -/
theorem sphere_seam (u v : Patch Chapter02.UnitTwoSphere)
    (d : Disjoint (range u.map) (range v.map)) :
    (∀ φ : Circle ≃ₜ Circle,
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ Torus) ∨
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ KleinBottle)) ∧
    (∃ φ : Circle ≃ₜ Circle,
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ Torus)) ∧
    ∃ φ : Circle ≃ₜ Circle,
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ KleinBottle) := by
  haveI : ConnectedSpace Chapter01.Globe := by
    obtain ⟨j⟩ := sphere_word 0
    haveI := one_connected [Mark.mk 0 true,Mark.mk 0 false]
    exact j.surjective.connectedSpace j.continuous
  letI := ball_surface.1
  letI := p071_l13.1
  obtain ⟨p,q,dpq,e,e1,e0⟩ := capped_cylinder
  let g := globeCoordinates.symm
  let F : Fin 2 → Patch Chapter01.Globe := ![carry g u,carry g v]
  let G : Fin 2 → Patch Chapter01.Globe := ![p,q]
  have dg : Disjoint (range (carry g u).map) (range (carry g v).map) := by
    rw [carry_range,carry_range,disjoint_image_iff g.injective]; exact d
  have two {p q : Patch Chapter01.Globe} (d : Disjoint (range p.map) (range q.map)) :
      Pairwise fun i j => Disjoint (range ((![p,q] : Fin 2 → _) i).map)
        (range ((![p,q] : Fin 2 → _) j).map) := by
    intro i j ij
    fin_cases i <;> fin_cases j
    · exact absurd rfl ij
    · exact d
    · exact d.symm
    · exact absurd rfl ij
  obtain ⟨m,hm⟩ := discs_move ball_surface F G (two dg) (two dpq)
  have h0 : m '' (carry g u).core = p.core := hm 0
  have h1 : m '' (carry g v).core = q.core := hm 1
  rw [carry_core,← image_comp] at h0 h1
  obtain ⟨ψ,k⟩ := seam_move d dpq (g.trans m) h0 h1
  have s (φ' : Circle ≃ₜ Circle) :=
    (handled p q dpq φ').pull e e1 (b' := fun z => (φ' z,0)) fun z => e0 (φ' z)
  have tor (φ : Circle ≃ₜ Circle) (h : Turning (ψ φ)) :
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ Torus) :=
    let ⟨t⟩ := cylinder_torus h (s (ψ φ))
    let ⟨k⟩ := k φ
    ⟨k.trans t⟩
  have kle (φ : Circle ≃ₜ Circle) (h : Turning fun z => (ψ φ z)⁻¹) :
      Nonempty (Sew (firstRim u v d) (secondRim u v d ∘ φ) ≃ₜ KleinBottle) :=
    let ⟨t⟩ := cylinder_klein h (s (ψ φ))
    let ⟨k⟩ := k φ
    ⟨k.trans t⟩
  refine ⟨fun φ => (turning_or (ψ φ)).imp (tor φ) (kle φ),
    ⟨ψ.symm (.refl _),tor _ ?_⟩,ψ.symm (.inv _),kle _ ?_⟩
  · rw [ψ.apply_symm_apply]; exact turning_refl
  · rw [ψ.apply_symm_apply]
    convert turning_refl using 2 with z
    exact inv_inv z

/-- A surface with two discs removed and their boundaries joined is the connected sum of
the surface with the sphere treated in the same way. -/
theorem seam_moves_off {X : Type} [TopologicalSpace X] [ConnectedSpace X] (hX : Surface X)
    (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) :
    ∃ (u v : Patch Chapter02.UnitTwoSphere) (e : Disjoint (range u.map) (range v.map))
      (ψ : (Circle ≃ₜ Circle) ≃ (Circle ≃ₜ Circle)), ∀ φ : Circle ≃ₜ Circle,
      ∃ R : Patch (Sew (firstRim u v e) (secondRim u v e ∘ ψ φ)),
      Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
        ConnectedSum hX (exercise_4_18_surface p071_l13 u v e (ψ φ)) p R
          (Homeomorph.refl _)) := by
  letI := hX.1
  letI := p071_l13.1
  obtain ⟨s,ds,-⟩ := discs_in p071_l13 isOpen_univ
    ⟨globeCoordinates (Chapter01.equator 1),trivial⟩ 3
  let r := s 0
  let u := s 1
  let v := s 2
  have dru : Disjoint (range r.map) (range u.map) := ds (by decide)
  have drv : Disjoint (range r.map) (range v.map) := ds (by decide)
  have duv : Disjoint (range u.map) (range v.map) := ds (by decide)
  have sub {Z : Type} [TopologicalSpace Z] (p : Patch Z) : p.core ⊆ range p.map := by
    rintro _ ⟨z,-,rfl⟩; exact ⟨z,rfl⟩
  let W := ConnectedSum hX p071_l13 p r (Homeomorph.refl _)
  let π : p.rest ⊕ r.rest → W := Quotient.mk _
  have sm : Sewn (fun z => (.inl (p.edge z) : p.rest ⊕ r.rest)) (fun z => .inr (r.edge z)) π :=
    summed hX p071_l13 p r (Homeomorph.refl _)
  obtain ⟨g⟩ := exercise_4_7_arbitrary hX p r (Homeomorph.refl _)
  change W ≃ₜ X at g
  have hW : Surface W := Surface.pull g hX
  letI := hW.1
  haveI : ConnectedSpace W := g.symm.surjective.connectedSpace g.symm.continuous
  let M (w : Patch Chapter02.UnitTwoSphere) (h : Disjoint (range r.map) (range w.map))
      (z : Chapter01.Disc) : p.rest ⊕ r.rest :=
    .inr ⟨w.map z,fun k => disjoint_left.mp h (sub r k) ⟨z,rfl⟩⟩
  have Me (w h) : IsEmbedding (M w h) :=
    IsEmbedding.inr.comp (within (s := r.coreᶜ) w.embedding
      fun z k => disjoint_left.mp h (sub r k) ⟨z,rfl⟩)
  have Mo (w h) : IsOpen (M w h '' {z | ‖z.val‖ < 1}) := by
    have : M w h '' {z | ‖z.val‖ < 1} = Sum.inr '' (Subtype.val ⁻¹' w.core) := by
      ext x
      constructor
      · rintro ⟨z,hz,rfl⟩; exact ⟨_,⟨z,hz,rfl⟩,rfl⟩
      · rintro ⟨⟨_,hx⟩,⟨z,hz,rfl⟩,rfl⟩; exact ⟨z,hz,rfl⟩
    rw [this]
    exact isOpenMap_inr _ (w.openCore.preimage continuous_subtype_val)
  have Mf (w h) : ∀ y z, M w h y ≠ .inl (p.edge z) ∧ M w h y ≠ .inr (r.edge z) := fun y z =>
    ⟨Sum.inr_ne_inl,fun k => disjoint_left.mp h ⟨Chapter01.rim z,rfl⟩
      ⟨y,congrArg Subtype.val (Sum.inr_injective k)⟩⟩
  let U : Patch W := sm.patch (M u dru) (Me _ dru) (Mo _ dru) (Mf _ dru)
  let V : Patch W := sm.patch (M v drv) (Me _ drv) (Mo _ drv) (Mf _ drv)
  have dUV : Disjoint (range U.map) (range V.map) := sm.patch_apart (Me _ dru) (Me _ drv) (Mo _ dru) (Mo _ drv) (Mf _ dru) (Mf _ drv) (by
    refine disjoint_left.mpr ?_
    rintro _ ⟨y,rfl⟩ ⟨z,h⟩
    exact disjoint_left.mp duv ⟨y,rfl⟩ ⟨z,congrArg Subtype.val (Sum.inr_injective h)⟩)
  obtain ⟨ψ,k⟩ : ∃ ψ : (Circle ≃ₜ Circle) ≃ (Circle ≃ₜ Circle), ∀ φ : Circle ≃ₜ Circle,
      Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
        Sew (firstRim U V dUV) (secondRim U V dUV ∘ ψ φ)) := by
    have two {p q : Patch X} (d : Disjoint (range p.map) (range q.map)) :
        Pairwise fun i j => Disjoint (range ((![p,q] : Fin 2 → _) i).map)
          (range ((![p,q] : Fin 2 → _) j).map) := by
      intro i j ij
      fin_cases i <;> fin_cases j
      · exact absurd rfl ij
      · exact d
      · exact d.symm
      · exact absurd rfl ij
    have dg : Disjoint (range (carry g U).map) (range (carry g V).map) := by
      rw [carry_range,carry_range,disjoint_image_iff g.injective]; exact dUV
    obtain ⟨m,hm⟩ := discs_move hX _ _ (two d) (two dg)
    have h0 : m '' p.core = (carry g U).core := hm 0
    have h1 : m '' q.core = (carry g V).core := hm 1
    refine seam_move d dUV (m.trans g.symm) ?_ ?_
    · change (g.symm ∘ m) '' _ = _
      rw [image_comp,h0,carry_core,← image_comp,g.symm_comp_self,image_id]
    · change (g.symm ∘ m) '' _ = _
      rw [image_comp,h1,carry_core,← image_comp,g.symm_comp_self,image_id]
  refine ⟨u,v,duv,ψ,fun φ => ?_⟩
  obtain ⟨k⟩ := k φ
  generalize ψ φ = φ' at k ⊢
  have hitU (y) : π y ∈ U.core ↔ y ∈ M u dru '' {z | ‖z.val‖ < 1} := sm.patch_hits _ (Me _ dru) (Mo _ dru) (Mf _ dru) y
  have hitV (y) : π y ∈ V.core ↔ y ∈ M v drv '' {z | ‖z.val‖ < 1} := sm.patch_hits _ (Me _ drv) (Mo _ drv) (Mf _ drv) y
  let N' := ↥(u.core ∪ v.core ∪ r.core)ᶜ
  have rim_out {Z : Type} [TopologicalSpace Z] (p : Patch Z) (z) :
      p.map (Chapter01.rim z) ∉ p.core := (p.edge z).2
  have out {Z : Type} [TopologicalSpace Z] {p q : Patch Z} (d : Disjoint (range p.map) (range q.map))
      (z) : p.map z ∉ q.core := fun h => disjoint_left.mp d ⟨z,rfl⟩ (sub q h)
  let ru (z : Circle) : N' := ⟨u.map (Chapter01.rim z),by
    rintro ((h | h) | h)
    · exact rim_out u z h
    · exact out duv _ h
    · exact out dru.symm _ h⟩
  let rv (z : Circle) : N' := ⟨v.map (Chapter01.rim z),by
    rintro ((h | h) | h)
    · exact out duv.symm _ h
    · exact rim_out v z h
    · exact out drv.symm _ h⟩
  let rr (z : Circle) : N' := ⟨r.map (Chapter01.rim z),by
    rintro ((h | h) | h)
    · exact out dru _ h
    · exact out drv _ h
    · exact rim_out r z h⟩
  let toR : N' → r.rest := fun y => ⟨y.val,fun h => y.2 (.inr h)⟩
  have cN : IsClosed (u.core ∪ v.core ∪ r.core)ᶜ :=
    ((u.openCore.union v.openCore).union r.openCore).isClosed_compl
  have toRe : IsClosedEmbedding toR := inside_closed (s := (u.core ∪ v.core ∪ r.core)ᶜ)
      (t := r.coreᶜ) (fun x hx k => hx (.inr k)) cN
  let i : p.rest ⊕ N' → p.rest ⊕ r.rest := Sum.map id toR
  have hi : IsClosedEmbedding i := beside_closed toRe
  let π₁ : p.rest ⊕ N' → TwoHoles U V := fun y => ⟨π (i y),by
    rintro (h | h)
    · obtain ⟨z,hz,e⟩ := (hitU _).mp h
      rcases y with y | y
      · exact Sum.inr_ne_inl e
      · exact y.2 (.inl (.inl ⟨z,hz,congrArg Subtype.val (Sum.inr_injective e)⟩))
    · obtain ⟨z,hz,e⟩ := (hitV _).mp h
      rcases y with y | y
      · exact Sum.inr_ne_inl e
      · exact y.2 (.inl (.inr ⟨z,hz,congrArg Subtype.val (Sum.inr_injective e)⟩))⟩
  have sA : Sewn (fun z => (.inl (p.edge z) : p.rest ⊕ N')) (fun z => .inr (rr z)) π₁ :=
    sm.part hi .subtypeVal (fun _ => rfl) (fun g => by
      obtain ⟨y,hy⟩ := sm.quot.surjective g.val
      rcases y with y | y
      · exact ⟨.inl y,hy⟩
      · refine ⟨.inr ⟨y.val,?_⟩,hy⟩
        rintro ((⟨z,hz,e⟩ | ⟨z,hz,e⟩) | k)
        · exact g.2 (.inl (hy ▸ (hitU _).mpr ⟨z,hz,congrArg Sum.inr (Subtype.ext e)⟩))
        · exact g.2 (.inr (hy ▸ (hitV _).mpr ⟨z,hz,congrArg Sum.inr (Subtype.ext e)⟩))
        · exact y.2 k) (fun _ => rfl) fun _ => rfl
  have tA : Sewn (π₁ ∘ fun z => .inr (ru z)) (π₁ ∘ fun z => .inr (rv (φ' z)))
      (fun y => (Quotient.mk _ y : Sew (firstRim U V dUV) (secondRim U V dUV ∘ φ'))) :=
    handled U V dUV φ'
  have h := handled u v duv φ'
  let T₀ := Sew (firstRim u v duv) (secondRim u v duv ∘ φ')
  letI := (exercise_4_18_surface p071_l13 u v duv φ').1
  let mr : Chapter01.Disc → TwoHoles u v := fun z => ⟨r.map z,by
      rintro (k | k)
      · exact out dru _ k
      · exact out drv _ k⟩
  have mre : IsEmbedding mr :=
    within (s := (u.core ∪ v.core)ᶜ) r.embedding fun z => (mr z).2
  have mro : IsOpen (mr '' {z | ‖z.val‖ < 1}) := by
    convert r.openCore.preimage (continuous_subtype_val (p := (· ∈ (u.core ∪ v.core)ᶜ))) using 1
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩; exact ⟨z,hz,rfl⟩
    · rintro ⟨z,hz,e⟩; exact ⟨z,hz,Subtype.ext e⟩
  have mrf (y z) : mr y ≠ firstRim u v duv z ∧ mr y ≠ (secondRim u v duv ∘ φ') z :=
    ⟨fun k => disjoint_left.mp dru ⟨y,rfl⟩ ⟨_,(congrArg Subtype.val k).symm⟩,
      fun k => disjoint_left.mp drv ⟨y,rfl⟩ ⟨_,(congrArg Subtype.val k).symm⟩⟩
  let R : Patch T₀ := h.patch mr mre mro mrf
  let toH : N' → TwoHoles u v := fun y => ⟨y.val,fun k => y.2 (.inl k)⟩
  let π' : N' → R.rest := fun y => ⟨Quotient.mk _ (toH y),fun k => by
    obtain ⟨z,hz,e⟩ := (h.patch_hits mr mre mro mrf _).mp k
    exact y.2 (.inr ⟨z,hz,congrArg Subtype.val e⟩)⟩
  have sB : Sewn ru (rv ∘ φ') π' := h.part (i := toH)
    (inside_closed (s := (u.core ∪ v.core ∪ r.core)ᶜ)
      (t := (u.core ∪ v.core)ᶜ) (fun x hx k => hx (.inl k)) cN) .subtypeVal (fun _ => rfl) (fun g => by
      obtain ⟨y,hy⟩ := h.quot.surjective g.val
      refine ⟨⟨y.val,?_⟩,hy⟩
      rintro (k | ⟨z,hz,e⟩)
      · exact y.2 k
      · exact g.2 (hy ▸ (h.patch_hits mr mre mro mrf _).mpr ⟨z,hz,Subtype.ext e⟩)) (fun _ => rfl) fun _ => rfl
  have tB : Sewn (Sum.map id π' ∘ fun z => (.inl (p.edge z) : p.rest ⊕ N'))
      (Sum.map id π' ∘ fun z => .inr (rr z))
      (fun y => (Quotient.mk _ y : ConnectedSum hX
        (exercise_4_18_surface p071_l13 u v duv φ') p R (Homeomorph.refl _))) :=
    summed hX (exercise_4_18_surface p071_l13 u v duv φ') p R (Homeomorph.refl _)
  obtain ⟨f⟩ := sA.order tA (sB.beside p.rest) tB
    (fun w z => ⟨Sum.inr_ne_inl,fun k => disjoint_left.mp dru
      ⟨_,(congrArg Subtype.val (Sum.inr_injective k)).symm⟩ ⟨_,rfl⟩⟩)
    (fun w z => ⟨Sum.inr_ne_inl,fun k => disjoint_left.mp drv
      ⟨_,(congrArg Subtype.val (Sum.inr_injective k)).symm⟩ ⟨_,rfl⟩⟩)
  exact ⟨R,⟨k.trans f⟩⟩

/-- Removing two discs from a connected surface and joining the two rims adds a torus or a
Klein bottle, according to the way the rims are joined. -/
theorem exercise_4_18_connected {X : Type} [TopologicalSpace X] [ConnectedSpace X] (hX : Surface X)
    (p q : Patch X) (d : Disjoint (range p.map) (range q.map)) :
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
        ConnectedSum hX p073_l16 p r (Homeomorph.refl _)) := by
  obtain ⟨u,v,e,ψ,f⟩ := seam_moves_off hX p q d
  obtain ⟨all,⟨α,⟨a⟩⟩,β,⟨b⟩⟩ := sphere_seam u v e
  have go {Z : Type} [TopologicalSpace Z] (hZ : Surface Z) (φ : Circle ≃ₜ Circle)
      (t : Sew (firstRim u v e) (secondRim u v e ∘ ψ φ) ≃ₜ Z) :
      ∃ r : Patch Z, Nonempty (Sew (firstRim p q d) (secondRim p q d ∘ φ) ≃ₜ
        ConnectedSum hX hZ p r (Homeomorph.refl _)) := by
    obtain ⟨R,⟨f⟩⟩ := f φ
    obtain ⟨g⟩ := sum_carry hX _ hZ p R (Homeomorph.refl _) t
    exact ⟨_,⟨f.trans g⟩⟩
  refine ⟨fun φ => (all (ψ φ)).imp (fun ⟨t⟩ => go _ φ t) (fun ⟨t⟩ => go _ φ t),
    ⟨ψ.symm α,go _ _ ?_⟩,ψ.symm β,go _ _ ?_⟩
  · rw [ψ.apply_symm_apply]; exact a
  · rw [ψ.apply_symm_apply]; exact b

end
end Kinsey.TopologyOfSurfaces.Chapter05
