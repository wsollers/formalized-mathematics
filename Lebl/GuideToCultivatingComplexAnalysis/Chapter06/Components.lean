import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Coordinates
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Separation

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex OnePoint Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology
variable {S K : Set RiemannSphere} {p q : ℂ} {U V : Set ℂ}

def planePart (S : Set RiemannSphere) := finPt ⁻¹' S

lemma planeLift (n : ∞ ∉ S) : finPt '' planePart S = S := by
  ext x
  cases x using OnePoint.rec with
  | infty => simp [finPt,n]
  | coe z => simp [finPt,planePart]

lemma planeCompact (c : IsCompact S) (n : ∞ ∉ S) : IsCompact (planePart S) :=
  (OnePoint.isClosed_image_coe.mp (by rw [show ((↑) : ℂ → RiemannSphere) = finPt from rfl, planeLift n]; exact c.isClosed)).2

lemma planeConnected (c : IsPreconnected S) (n : ∞ ∉ S) : IsPreconnected (planePart S) := by
  apply OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.mp
  exact (planeLift n).symm ▸ c

theorem exercise_6_3_11_hint (a : IsCompact K) (c : IsConnected K) (m : ∞ ∈ K)
    (hp : finPt p ∉ K) :
    IsConnected (finPt '' connectedComponentIn (planePart Kᶜ) p)ᶜ := by
  let E := planePart Kᶜ
  let A := connectedComponentIn E p
  have o : IsOpen E := a.isClosed.isOpen_compl.preimage OnePoint.continuous_coe
  have l : K ⊆ (finPt '' A)ᶜ := by
    rintro _ hx ⟨z,hz,rfl⟩
    exact (show finPt z ∉ K from connectedComponentIn_subset E p hz) hx
  refine ⟨⟨∞,l m⟩,isPreconnected_of_forall ∞ ?_⟩
  intro x hx
  by_cases w : x ∈ K
  · exact ⟨K,l,m,w,c.isPreconnected⟩
  cases x using OnePoint.rec with
  | infty => exact (w m).elim
  | coe z =>
    let B := connectedComponentIn E z
    have b : z ∈ B := mem_connectedComponentIn w
    have d : Disjoint A B := by
      apply Set.disjoint_left.mpr
      intro y h j
      have e : A = B := (connectedComponentIn_eq h).trans (connectedComponentIn_eq j).symm
      exact hx ⟨z,show z ∈ A by rwa [e],rfl⟩
    obtain ⟨u,t⟩ := nonempty_frontier_iff.mpr
      (show B.Nonempty ∧ B ≠ univ from ⟨⟨z,b⟩,fun e => Set.disjoint_left.mp d
        (mem_connectedComponentIn (show p ∈ E from hp)) (e.symm ▸ mem_univ p)⟩)
    have n : finPt u ∈ K := by
      by_contra j
      have r : u ∈ E := j
      obtain ⟨v,hv,k⟩ := mem_closure_iff_nhds.mp t.1 _
        (o.connectedComponentIn.mem_nhds (mem_connectedComponentIn r))
      apply t.2
      rw [show interior B = B from o.connectedComponentIn.interior_eq,
        show B = connectedComponentIn E u from
          (connectedComponentIn_eq k).trans (connectedComponentIn_eq hv).symm]
      exact mem_connectedComponentIn r
    have D : IsPreconnected (insert u B) := isPreconnected_connectedComponentIn.subset_closure
      (subset_insert ..) (insert_subset t.1 subset_closure)
    refine ⟨K ∪ finPt '' insert u B,union_subset l ?_,.inl m,
      .inr (mem_image_of_mem _ (.inr b)),c.isPreconnected.union (finPt u) n
        (mem_image_of_mem _ (mem_insert ..)) (D.image _ OnePoint.continuous_coe.continuousOn)⟩
    rintro _ ⟨y,hy,rfl⟩
    rcases hy with rfl|j
    · exact l n
    rintro ⟨v,hv,e⟩
    exact Set.disjoint_left.mp d hv (OnePoint.coe_injective e ▸ j)
abbrev ComplementOfOneComponent := @exercise_6_3_11_hint

theorem exercise_6_3_11 (a : IsCompact K) (c : IsConnected K) (m : ∞ ∈ K)
    (hp : finPt p ∉ K) : Simply (connectedComponentIn (planePart Kᶜ) p) :=
  proposition_4_3_7 ⟨(a.isClosed.isOpen_compl.preimage OnePoint.continuous_coe).connectedComponentIn,
    isConnected_connectedComponentIn_iff.mpr hp⟩ (exercise_6_3_11_hint a c m hp)
abbrev ComplementComponentsSimplyConnected := @exercise_6_3_11

lemma properPlane (m : ∞ ∈ K) (n : K.Nontrivial) : planePart Kᶜ ≠ univ := by
  obtain ⟨x,hx,t⟩ := n.exists_ne ∞
  cases x using OnePoint.rec with
  | infty => exact (t rfl).elim
  | coe z =>
    exact fun e => (show finPt z ∉ K from
      (show z ∈ planePart Kᶜ by rw [e]; trivial)) hx

def invertAt (p : ℂ) : RiemannSphere ≃ₜ RiemannSphere :=
  (Homeomorph.addRight (-p)).onePointCongr.trans reciprocalHomeo

lemma invertAt_fin (h : q ≠ p) : invertAt p (finPt q) = finPt (q-p)⁻¹ :=
  recipFin (sub_ne_zero.mpr h)

lemma invertAt_pole (p : ℂ) : invertAt p (finPt p) = ∞ := by
  change Reciprocal (finPt (p + -p)) = ∞
  rw [add_neg_cancel,recipZero]

lemma poleChart {x : RiemannSphere} (o : IsOpen U) (hx : x ∉ finPt '' U) :
    ∃ (H : RiemannSphere ≃ₜ RiemannSphere) (f : ℂ → ℂ),
      H x = ∞ ∧ (∀ z ∈ U, H (finPt z) = finPt (f z)) ∧ Biholomorphism f U (f '' U) := by
  cases x using OnePoint.rec with
  | infty =>
    exact ⟨Homeomorph.refl _,id,rfl,fun _ _ => rfl,
      (theorem_5_6_3 o (f := id) (fun _ _ => differentiableAt_id) (injOn_id _)).2.2⟩
  | coe a =>
    have t (z) (hz : z ∈ U) : z ≠ a := fun e => hx ⟨z,hz,congrArg finPt e⟩
    refine ⟨invertAt a,fun z => (z-a)⁻¹,invertAt_pole _,fun z hz => invertAt_fin (t z hz),
      (theorem_5_6_3 o (fun z hz => (differentiableAt_fun_id.sub_const _).inv
        (sub_ne_zero.mpr (t z hz))) ?_).2.2⟩
    exact fun _ _ _ _ e => sub_left_inj.mp (inv_injective e)

def pieces {X : Type*} [TopologicalSpace X] (S : Set X) := connectedComponentIn S '' S

lemma compactComponent (a : IsCompact S) {x} (hx : x ∈ S) :
    IsCompact (connectedComponentIn S x) := by
  letI := isCompact_iff_compactSpace.mp a
  rw [connectedComponentIn_eq_image hx]
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

lemma finiteCovered {X : Type*} [TopologicalSpace X] {A : Set X} {T : Set (Set X)}
    (t : T.Finite) (c : ∀ D ∈ T, IsPreconnected D) (e : A = ⋃₀ T) : (pieces A).Finite := by
  classical
  let P := {D ∈ T | D.Nonempty}
  choose p h using fun D : P => D.property.2
  haveI : Finite P := (t.subset (show P ⊆ T from fun _ j => j.1)).to_subtype
  apply (finite_range fun D : P => connectedComponentIn A (p D)).subset
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨D,d,w⟩ := mem_sUnion.mp (e ▸ hx)
  let B : P := ⟨D,d,x,w⟩
  exact ⟨B,connectedComponentIn_eq ((c D d).subset_connectedComponentIn (h B)
    (by rw [e]; exact subset_sUnion_of_mem d) w)⟩

theorem exercise_6_3_7_hint (u : PlaneDomain U) (a : IsCompact K) (c : IsConnected K)
    (m : ∞ ∈ K) (n : K.Nontrivial) (s : U ⊆ planePart Kᶜ) :
    ∃ V, Simply V ∧ V ≠ univ ∧ U ⊆ V ∧ V ⊆ planePart Kᶜ ∧
      ∀ D ⊆ planePart Kᶜ, IsPreconnected D → (D ∩ V).Nonempty → D ⊆ V := by
  obtain ⟨p,hp⟩ := u.2.nonempty
  refine ⟨_,exercise_6_3_11 a c m (s hp),fun e =>
    properPlane m n (univ_subset_iff.mp (e ▸ connectedComponentIn_subset _ p)),
    u.2.isPreconnected.subset_connectedComponentIn hp s,connectedComponentIn_subset _ _,?_⟩
  rintro D d b ⟨x,hx,w⟩
  rw [connectedComponentIn_eq w]
  exact b.subset_connectedComponentIn hx d
abbrev EnvelopeAtInfinity := @exercise_6_3_7_hint

lemma envelope (u : PlaneDomain U) {x : RiemannSphere} (hx : x ∈ (finPt '' U)ᶜ)
    (n : (connectedComponentIn (finPt '' U)ᶜ x).Nontrivial) :
    ∃ (V : Set ℂ) (f : ℂ → ℂ), Simply V ∧ V ≠ univ ∧ f '' U ⊆ V ∧
      Biholomorphism f U (f '' U) ∧ ((pieces (finPt '' U)ᶜ).Finite →
        IsCompact (V \ f '' U) ∧ (pieces (V \ f '' U)).Finite) := by
  classical
  let S := (finPt '' U)ᶜ
  let C := connectedComponentIn S x
  obtain ⟨H,f,z,w,b⟩ := poleChart u.1 hx
  have a : IsCompact S := (OnePoint.isOpen_image_coe.mpr u.1).isClosed_compl.isCompact
  have m : ∞ ∈ H '' C := ⟨x,mem_connectedComponentIn hx,z⟩
  have k : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  have v : PlaneDomain (f '' U) := ⟨injectiveOpen u.1 b.2.1 b.1.injOn,
    u.2.image _ (proposition_2_1_3 b.2.1)⟩
  have t : f '' U ⊆ planePart (H '' C)ᶜ := by
    rintro _ ⟨y,hy,rfl⟩ ⟨q,hq,e⟩
    exact (show q ∈ S from connectedComponentIn_subset _ _ hq)
      ⟨y,hy,H.injective ((w _ hy).trans e.symm)⟩
  obtain ⟨V,D,l,L,R,B⟩ := exercise_6_3_7_hint v ((compactComponent a hx).image H.continuous)
    (k.image _ H.continuous.continuousOn) m (n.image H.injective) t
  refine ⟨V,f,D,l,L,b,fun j => ?_⟩
  let G := fun A : Set RiemannSphere => planePart (H '' A)
  let T := {A ∈ pieces S | (G A ∩ V).Nonempty}
  have good (A) (h : A ∈ T) : IsCompact (G A) ∧ IsPreconnected (G A) ∧ G A ⊆ V \ f '' U := by
    obtain ⟨⟨y,hy,rfl⟩,e⟩ := h
    have dis : Disjoint (connectedComponentIn S y) C := by
      apply Set.disjoint_left.mpr
      intro r i q
      have eq : connectedComponentIn S y = C :=
        (connectedComponentIn_eq i).trans (connectedComponentIn_eq q).symm
      obtain ⟨w,hw,hV⟩ := e
      apply R hV; change finPt w ∈ H '' C; rw [← eq]; exact hw
    have m' : ∞ ∉ H '' connectedComponentIn S y := by
      rintro ⟨z',hz,e'⟩
      exact Set.disjoint_left.mp dis hz (H.injective (e'.trans z.symm) ▸ mem_connectedComponentIn hx)
    have pc := planeConnected
      ((isPreconnected_connectedComponentIn (F := S) (x := y)).image _ H.continuous.continuousOn) m'
    have sub : G (connectedComponentIn S y) ⊆ planePart (H '' C)ᶜ := by
      rintro _ ⟨r,hr,h⟩ ⟨q,hq,k⟩
      exact Set.disjoint_left.mp dis hr ((H.injective (k.trans h.symm)) ▸ hq)
    refine ⟨planeCompact ((compactComponent a hy).image H.continuous) m',pc,fun p hp =>
      ⟨B _ sub pc e hp,?_⟩⟩
    rintro ⟨r,hr,rfl⟩
    obtain ⟨q,hq,g⟩ := hp
    exact (show q ∈ S from connectedComponentIn_subset _ _ hq)
      ⟨r,hr,H.injective ((w _ hr).trans g.symm)⟩
  have equal : V \ f '' U = ⋃₀ (G '' T) := by
    refine Subset.antisymm (fun p h => ?_) ?_
    · let y := H.symm (finPt p)
      have hy : y ∈ S := by
        rintro ⟨z,hz,e⟩
        exact h.2 ⟨z,hz,OnePoint.coe_injective ((w _ hz).symm.trans
          ((congrArg H e).trans (H.apply_symm_apply _)))⟩
      have m : p ∈ G (connectedComponentIn S y) :=
        ⟨y,mem_connectedComponentIn hy,H.apply_symm_apply _⟩
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ ⟨mem_image_of_mem _ hy,p,m,h.1⟩,m⟩
    intro p hp
    obtain ⟨_,⟨A,hA,rfl⟩,h⟩ := mem_sUnion.mp hp
    exact (good A hA).2.2 h
  have fin : (G '' T).Finite := (j.subset (fun _ h => h.1 : T ⊆ pieces S)).image G
  exact ⟨equal.symm ▸ fin.isCompact_sUnion (by rintro _ ⟨A,hA,rfl⟩; exact (good A hA).1),
    finiteCovered fin (by rintro _ ⟨A,hA,rfl⟩; exact (good A hA).2.1) equal⟩

theorem exercise_6_3_7_a (u : PlaneDomain U) {x : RiemannSphere} (hx : x ∈ (finPt '' U)ᶜ)
    (n : (connectedComponentIn (finPt '' U)ᶜ x).Nontrivial) :
    ∃ W ⊆ disc, Biholomorphic U W := by
  obtain ⟨V,f,D,v,L,b,_⟩ := envelope u hx n
  obtain ⟨p,hp⟩ := u.2.nonempty
  obtain ⟨g,⟨a,_,_⟩,_⟩ := theorem_6_3_1 D v (L (mem_image_of_mem _ hp))
  have i := (a.1.injOn.mono L).comp b.1.injOn b.1.mapsTo
  exact ⟨(g ∘ f) '' U,image_subset_iff.mpr (fun _ hz => a.1.mapsTo (L (b.1.mapsTo hz))),g ∘ f,
    (theorem_5_6_3 u.1 (fun z hz => (a.2.1 _ (L (b.1.mapsTo hz))).comp z
      (b.2.1 z hz)) i).2.2⟩
abbrev EmbeddingFromContinuum := @exercise_6_3_7_a

theorem exercise_6_3_7_b (u : PlaneDomain U) {x : RiemannSphere} (hx : x ∈ (finPt '' U)ᶜ)
    (n : (connectedComponentIn (finPt '' U)ᶜ x).Nontrivial)
    (t : (pieces (finPt '' U)ᶜ).Finite) :
    ∃ K ⊆ disc, IsCompact K ∧ (pieces K).Finite ∧ Biholomorphic U (disc \ K) := by
  obtain ⟨V,f,D,v,L,b,w⟩ := envelope u hx n
  obtain ⟨p,hp⟩ := u.2.nonempty
  obtain ⟨g,⟨a,_,_⟩,_⟩ := theorem_6_3_1 D v (L (mem_image_of_mem _ hp))
  let A := V \ f '' U
  have c := proposition_2_1_3 a.2.1
  have E : (g ∘ f) '' U = disc \ g '' A := by
    rw [Set.image_comp]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨a.1.mapsTo (L hz),by rintro ⟨w,hw,e⟩; exact hw.2 (a.1.injOn (L hz) hw.1 e.symm ▸ hz)⟩
    rintro y ⟨hy,k⟩
    obtain ⟨z,hz,rfl⟩ := a.1.surjOn hy
    exact ⟨z,Classical.byContradiction fun j => k ⟨z,⟨hz,j⟩,rfl⟩,rfl⟩
  refine ⟨g '' A,fun _ ⟨z,hz,e⟩ => e ▸ a.1.mapsTo hz.1,
    (w t).1.image_of_continuousOn (c.mono sdiff_subset),?_,g ∘ f,?_⟩
  · apply finiteCovered ((w t).2.image (fun B => g '' B))
    · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact isPreconnected_connectedComponentIn.image g
        (c.mono ((connectedComponentIn_subset _ _).trans sdiff_subset))
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact mem_sUnion.mpr ⟨_,mem_image_of_mem _ (mem_image_of_mem _ hx),
        mem_image_of_mem _ (mem_connectedComponentIn hx)⟩
    intro h
    obtain ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,z,hz,rfl⟩ := mem_sUnion.mp h
    exact mem_image_of_mem _ (connectedComponentIn_subset _ _ hz)
  rw [← E]
  exact (theorem_5_6_3 u.1 (fun z hz => (a.2.1 _ (L (b.1.mapsTo hz))).comp z (b.2.1 z hz))
    ((a.1.injOn.mono L).comp b.1.injOn b.1.mapsTo)).2.2
abbrev DiscMinusFiniteComponents := @exercise_6_3_7_b

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
