import Kinsey.TopologyOfSurfaces.Chapter04.TriangleDiscs
import Kinsey.TopologyOfSurfaces.Chapter04.SumUnique
import Kinsey.TopologyOfSurfaces.Chapter05.SplitSeams

/-!
Exercise 4.11 without compactness: the connected sum of two triangulated surfaces has a
triangulation, for all discs and all gluings. Each disc is moved onto a triangle, the gluing
is straightened until it matches barycentric coordinates, and the two open triangles are left
out. The triangulations may be infinite.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter04 Set Topology Function Metric
noncomputable section

/-! ### New names for the vertices -/

section Relabel
variable {I V W X : Type*} [DecidableEq V] [DecidableEq W] [TopologicalSpace X]

def renamed (e : V ↪ W) (s : Finset V) : ↥s ≃ ↥(s.map e) :=
  .ofBijective (fun v => ⟨e v.val,Finset.mem_map_of_mem e v.2⟩) ⟨fun v w h =>
    Subtype.ext (e.injective (congrArg Subtype.val h)),fun ⟨w,hw⟩ => by
      obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
      exact ⟨⟨v,hv⟩,rfl⟩⟩

def relabelFace (e : V ↪ W) (s : Finset V) (p : Face (s.map e)) : Face s :=
  ⟨fun v => p.val (renamed e s v),fun v => p.2.1 _,
    (Equiv.sum_comp (renamed e s) p.val).trans p.2.2⟩

lemma relabelFace_weight (e : V ↪ W) (s : Finset V) (p : Face (s.map e)) (v : V) :
    weight (relabelFace e s p) v = weight p (e v) := by
  unfold weight
  by_cases h : v ∈ s
  · rw [dif_pos h,dif_pos (Finset.mem_map_of_mem e h)]; rfl
  · rw [dif_neg h,dif_neg (by simpa using h)]

omit [DecidableEq V] [DecidableEq W] in
lemma relabelFace_cont (e : V ↪ W) (s : Finset V) : Continuous (relabelFace e s) := by
  refine Continuous.subtype_mk (continuous_pi fun v => ?_) _
  have c (w : ↥(s.map e)) : Continuous fun p : Face (s.map e) => p.val w :=
    (continuous_apply w).comp continuous_subtype_val
  exact c _

omit [DecidableEq V] [DecidableEq W] in
lemma relabelFace_onto (e : V ↪ W) (s : Finset V) : Surjective (relabelFace e s) := fun p =>
  ⟨⟨fun w => p.val ((renamed e s).symm w),fun w => p.2.1 _,
    (Equiv.sum_comp (renamed e s).symm p.val).trans p.2.2⟩,
    Subtype.ext (funext fun v => congrArg p.val ((renamed e s).symm_apply_apply v))⟩

/-- A triangulation with its vertices named in a larger collection. -/
def relabel (T : Triangulation I V X) (e : V ↪ W) : Triangulation I W X where
  labels i := (T.labels i).map e
  three i := (Finset.card_map _).trans (T.three _)
  unique i j h := T.unique (Finset.map_injective _ h)
  chart i p := T.chart i (relabelFace e _ p)
  continuous i := (T.continuous i).comp (relabelFace_cont e _)
  fibers i j p q := by
    rw [T.fibers]
    constructor
    · intro h
      funext w
      by_cases k : ∃ v, e v = w
      · obtain ⟨v,rfl⟩ := k
        have := congrFun h v
        rwa [relabelFace_weight,relabelFace_weight] at this
      · have n (s : Finset V) : w ∉ s.map e := fun m => by
          obtain ⟨v,-,hv⟩ := Finset.mem_map.mp m
          exact k ⟨v,hv⟩
        unfold weight
        rw [dif_neg (n _),dif_neg (n _)]
    · intro h
      funext v
      rw [relabelFace_weight,relabelFace_weight,h]
  cover := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨i,p,rfl⟩ := covered T x
    obtain ⟨q,rfl⟩ := relabelFace_onto e _ p
    exact mem_iUnion.mpr ⟨i,q,rfl⟩
  finalTopology U hU := by
    refine T.finalTopology _ fun i => ?_
    have q : IsQuotientMap (relabelFace e (T.labels i)) :=
      .of_surjective_continuous (relabelFace_onto e _) (relabelFace_cont e _)
    exact q.isClosed_preimage.mp (hU i)

lemma relabel_coordinate (T : Triangulation I V X) (e : V ↪ W) (x : X) (v : V) :
    coordinate (relabel T e) x (e v) = coordinate T x v := by
  obtain ⟨i,p,rfl⟩ := covered (relabel T e) x
  rw [coordinate_chart]
  change _ = coordinate T (T.chart i (relabelFace e _ p)) v
  rw [coordinate_chart,relabelFace_weight]; rfl

lemma relabel_tile (T : Triangulation I V X) (e : V ↪ W) (i : I) : tile (relabel T e) i = tile T i := by
  change range (T.chart i ∘ relabelFace e _) = _
  exact (relabelFace_onto e _).range_comp _

end Relabel

/-! ### One triangle left out of a surface -/

section Side
variable {I V X : Type*} [DecidableEq V] [TopologicalSpace X]

/-- The disc is a triangle of the triangulation. -/
structure Fills (T : Triangulation I V X) (i : I) (P : Patch X) : Prop where
  whole : range P.map = tile T i
  inner : P.core = {x | ∀ v ∈ T.labels i, 0 < coordinate T x v}

variable {T : Triangulation I V X} {i : I} {P : Patch X}

lemma Fills.apart (f : Fills T i P) {k : I} (h : k ≠ i) {x : X} (hx : x ∈ tile T k) : x ∈ P.coreᶜ := by
  rw [mem_compl_iff,f.inner]
  intro n
  have sub : T.labels i ⊆ T.labels k := fun v hv => by
    by_contra m
    exact (n v hv).ne' (coordinate_off T hx m)
  exact h (T.unique (Finset.eq_of_subset_of_card_le sub (by rw [T.three,T.three]))).symm

lemma Fills.on_rim (f : Fills T i P) {x : X} (hx : x ∈ tile T i) (n : x ∉ P.core) :
    ∃ u, P.map (Chapter01.rim u) = x := by
  obtain ⟨z,rfl⟩ := f.whole.ge hx
  obtain ⟨u,rfl⟩ := rim_of (le_antisymm (mem_closedBall_zero_iff.mp z.2)
    (not_lt.mp fun h => n ⟨z,h,rfl⟩))
  exact ⟨u,rfl⟩

/-- Every side of a triangle in a surface lies in another triangle. -/
lemma Fills.neighbor (f : Fills T i P) (hX : Surface X) {v : V} (hv : v ∈ T.labels i) :
    ∃ k, k ≠ i ∧ (T.labels i).erase v ⊆ T.labels k := by
  letI := hX.1
  let s := (T.labels i).erase v
  have cs : s.card = 2 := by rw [Finset.card_erase_of_mem hv,T.three]
  obtain ⟨x,hx,ex⟩ := coordinate_onto T i (fun w => if w ∈ s then 1/2 else 0)
    (fun w => by split_ifs <;> norm_num) (fun w hw => if_neg fun h => hw (Finset.mem_of_mem_erase h)) (by
      rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr (Finset.erase_subset v _),Finset.sum_const,cs]
      norm_num)
  have nx : x ∉ P.core := by
    rw [f.inner]
    intro h
    have := h v hv
    rw [ex] at this
    simp [s] at this
  obtain ⟨u,hu⟩ := f.on_rim hx nx
  obtain ⟨F,hF,rF,cF⟩ := plane_patch P fun x _ => hX.2 x
  let O : Set X := {y | ∀ w ∈ s, 0 < coordinate T y w}
  have xO : F (((1:ℝ):ℂ)*(u:ℂ)) ∈ O := by
    rw [Complex.ofReal_one,one_mul,rF,hu]
    intro w hw
    rw [ex]
    change (0:ℝ) < if w ∈ s then 1/2 else 0
    rw [if_pos hw]; norm_num
  have c : Continuous fun t : ℝ => F ((t:ℂ)*(u:ℂ)) := hF.continuous.comp (by fun_prop)
  obtain ⟨t,ht,t1⟩ := (((c.tendsto 1).eventually ((core_open T s).mem_nhds xO)).filter_mono
    nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi (1:ℝ)))).exists
  have tn : ‖(t:ℂ)*(u:ℂ)‖ = t := by
    rw [norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_of_nonneg (zero_le_one.trans t1.le)]
  obtain ⟨k,p,hp⟩ := covered T (F ((t:ℂ)*(u:ℂ)))
  refine ⟨k,?_,fun w hw => ?_⟩
  · rintro rfl
    by_cases n : F ((t:ℂ)*(u:ℂ)) ∈ P.core
    · rw [← cF,hF.injective.mem_set_image,mem_ball_zero_iff,tn] at n
      exact n.not_gt t1
    · obtain ⟨w,hw⟩ := f.on_rim ⟨p,hp⟩ n
      rw [← rF] at hw
      have := congrArg norm (hF.injective hw)
      rw [tn,Circle.norm_coe] at this
      exact t1.ne this
  · by_contra m
    exact (ht w hw).ne' (coordinate_off T ⟨p,hp⟩ m)

lemma side_tile {k : I} {v : V} (sub : (T.labels i).erase v ⊆ T.labels k) {x : X}
    (hx : x ∈ tile T i) (zero : coordinate T x v = 0) : x ∈ tile T k := by
  refine tile_of_support T fun w hw => ?_
  by_cases e : w = v
  · rw [e,zero]
  · exact coordinate_off T hx fun h => hw (sub (Finset.mem_erase.mpr ⟨e,h⟩))

lemma Fills.zero (f : Fills T i P) {x : X} (n : x ∈ P.coreᶜ) :
    ∃ v ∈ T.labels i, coordinate T x v = 0 := by
  rw [mem_compl_iff,f.inner] at n
  by_contra! h
  exact n fun v hv => (coordinate_nonneg T x v).lt_of_ne' (h v hv)

/-- The other triangles cover what is left when the open triangle is removed. -/
lemma Fills.beyond (f : Fills T i P) (hX : Surface X) {x : X} (n : x ∈ P.coreᶜ) :
    ∃ k, k ≠ i ∧ x ∈ tile T k := by
  obtain ⟨k,p,hp⟩ := covered T x
  by_cases e : k = i
  · subst e
    obtain ⟨v,hv,zero⟩ := f.zero n
    obtain ⟨m,mk,sub⟩ := f.neighbor hX hv
    exact ⟨m,mk,side_tile sub ⟨p,hp⟩ zero⟩
  · exact ⟨k,e,p,hp⟩

/-- The topology of what is left is still determined by the remaining triangles. -/
lemma Fills.closed (f : Fills T i P) (hX : Surface X) (C : Set P.rest)
    (h : ∀ k (hk : k ≠ i), IsClosed {p | (⟨T.chart k p,f.apart hk ⟨p,rfl⟩⟩ : P.rest) ∈ C}) :
    IsClosed C := by
  letI := hX.1
  let D : Set X := Subtype.val '' C
  have pre (k) (hk : k ≠ i) : IsClosed (T.chart k ⁻¹' D) := by
    convert h k hk using 1
    ext p
    constructor
    · rintro ⟨x,hx,e⟩
      have : x = ⟨T.chart k p,f.apart hk ⟨p,rfl⟩⟩ := Subtype.ext e
      rw [this] at hx; exact hx
    · exact fun hp => ⟨_,hp,rfl⟩
  have one (k) (hk : k ≠ i) : IsClosed (D ∩ tile T k) := by
    have : D ∩ tile T k = T.chart k '' (T.chart k ⁻¹' D) := by
      rw [image_preimage_eq_inter_range]; rfl
    rw [this]
    exact ((pre k hk).isCompact.image (T.continuous k)).isClosed
  haveI : Nonempty I := ⟨i⟩
  choose! m mi sub using fun v (hv : v ∈ T.labels i) => f.neighbor hX hv
  have mid : IsClosed (D ∩ tile T i) := by
    have : D ∩ tile T i = ⋃ v ∈ T.labels i,
        (tile T i ∩ {x | coordinate T x v = 0}) ∩ (D ∩ tile T (m v)) := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨hx,tx⟩
        have n : x ∈ P.coreᶜ := by obtain ⟨y,-,rfl⟩ := hx; exact y.2
        obtain ⟨v,hv,zero⟩ := f.zero n
        exact ⟨v,hv,⟨tx,zero⟩,hx,side_tile (sub v hv) tx zero⟩
      · rintro ⟨v,hv,⟨tx,-⟩,hx,-⟩; exact ⟨hx,tx⟩
    rw [this]
    exact Set.Finite.isClosed_biUnion (T.labels i).finite_toSet fun v hv =>
      ((tile_compact T i).isClosed.inter (isClosed_eq (coordinate_cont T v) continuous_const)).inter
        (one _ (mi v hv))
  have all : IsClosed D := by
    refine T.finalTopology _ fun k => ?_
    by_cases e : k = i
    · subst e
      convert mid.preimage (T.continuous k) using 1
      ext p
      exact ⟨fun q => ⟨q,p,rfl⟩,fun q => q.1⟩
    · exact pre k e
  convert all.preimage continuous_subtype_val using 1
  exact (preimage_image_eq C Subtype.val_injective).symm

end Side

/-! ### Two triangulations joined along the boundary of a triangle -/

section Join
variable {I J V X Y : Type} [DecidableEq V] [TopologicalSpace X] [TopologicalSpace Y]
  {T : Triangulation I V X} {S : Triangulation J V Y} {i : I} {j : J} {P : Patch X} {Q : Patch Y}

/-- When the gluing matches barycentric coordinates and the two triangulations share just the
vertices of the removed triangles, the remaining triangles together triangulate the result. -/
theorem join_triangulated (hX : Surface X) (hY : Surface Y) (f : Fills T i P) (g : Fills S j Q)
    (shared : ∀ k l v, v ∈ T.labels k → v ∈ S.labels l → v ∈ T.labels i)
    (level : ∀ z, coordinate T (P.map (Chapter01.rim z)) = coordinate S (Q.map (Chapter01.rim z))) :
    Nonempty (Triangulation ({k // k ≠ i} ⊕ {l // l ≠ j}) V (Glue P.edge Q.edge)) := by
  let a : Circle → P.rest ⊕ Q.rest := fun z => .inl (P.edge z)
  let b : Circle → P.rest ⊕ Q.rest := fun z => .inr (Q.edge z)
  have s : Sewn a b (fun y => (Quotient.mk _ y : Sew a b)) :=
    sewn (continuous_inl.comp P.edge_cont) (continuous_inr.comp Q.edge_cont)
      (Sum.inl_injective.comp P.edge_inj) (Sum.inr_injective.comp Q.edge_inj)
      fun _ _ => Sum.inl_ne_inr
  let left : P.rest → Glue P.edge Q.edge := fun x => Quotient.mk _ (.inl x)
  let right : Q.rest → Glue P.edge Q.edge := fun y => Quotient.mk _ (.inr y)
  have ll (x y) : left x = left y ↔ x = y := by
    refine (s.fib (.inl x) (.inl y)).trans ⟨?_,fun h => .inl (congrArg _ h)⟩
    rintro (h | ⟨_,_,h⟩ | ⟨_,h,_⟩)
    · exact Sum.inl_injective h
    · cases h
    · cases h
  have rr (x y) : right x = right y ↔ x = y := by
    refine (s.fib (.inr x) (.inr y)).trans ⟨?_,fun h => .inl (congrArg _ h)⟩
    rintro (h | ⟨_,h,_⟩ | ⟨_,_,h⟩)
    · exact Sum.inr_injective h
    · cases h
    · cases h
  have lr (x y) : left x = right y ↔ ∃ z, x = P.edge z ∧ y = Q.edge z := by
    refine (s.fib (.inl x) (.inr y)).trans ⟨?_,?_⟩
    · rintro (h | ⟨z,h,k⟩ | ⟨_,h,_⟩)
      · cases h
      · exact ⟨z,Sum.inl_injective h,Sum.inr_injective k⟩
      · cases h
    · rintro ⟨z,rfl,rfl⟩; exact .inr (.inl ⟨z,rfl,rfl⟩)
  have cross (k : {k // k ≠ i}) (l : {l // l ≠ j}) (p : Face (T.labels k)) (q : Face (S.labels l)) :
      left ⟨T.chart k p,f.apart k.2 ⟨p,rfl⟩⟩ = right ⟨S.chart l q,g.apart l.2 ⟨q,rfl⟩⟩ ↔
        weight p = weight q := by
    rw [lr,← coordinate_chart T k.1 p,← coordinate_chart S l.1 q]
    constructor
    · rintro ⟨z,hx,hy⟩
      have hx' : T.chart k p = P.map (Chapter01.rim z) := congrArg Subtype.val hx
      have hy' : S.chart l q = Q.map (Chapter01.rim z) := congrArg Subtype.val hy
      rw [hx',hy',level]
    · intro h
      have tx : T.chart k p ∈ tile T i := tile_of_support T fun v hv => by
        by_cases a : v ∈ T.labels k
        · by_cases b : v ∈ S.labels l
          · exact (hv (shared _ _ v a b)).elim
          · rw [h]; exact coordinate_off S ⟨q,rfl⟩ b
        · exact coordinate_off T ⟨p,rfl⟩ a
      obtain ⟨u,hu⟩ := f.on_rim tx (f.apart k.2 ⟨p,rfl⟩)
      refine ⟨u,Subtype.ext hu.symm,Subtype.ext (coordinate_inj S ?_)⟩
      change _ = coordinate S (Q.map (Chapter01.rim u))
      rw [← level,hu,h]
  have differ (k : {k // k ≠ i}) (l : {l // l ≠ j}) : T.labels k ≠ S.labels l := fun h =>
    k.2 (T.unique (Finset.eq_of_subset_of_card_le (fun v hv => shared _ _ v hv (h ▸ hv))
      (by rw [T.three,T.three])))
  exact ⟨{
    labels := Sum.elim (fun k => T.labels k) (fun l => S.labels l)
    three := by rintro (k | l); exacts [T.three _,S.three _]
    unique := by
      rintro (k | k) (l | l) h
      · exact congrArg Sum.inl (Subtype.ext (T.unique h))
      · exact (differ _ _ h).elim
      · exact (differ _ _ (Eq.symm h)).elim
      · exact congrArg Sum.inr (Subtype.ext (S.unique h))
    chart := fun k => match k with
      | .inl k => fun p => left ⟨T.chart k p,f.apart k.2 ⟨p,rfl⟩⟩
      | .inr l => fun q => right ⟨S.chart l q,g.apart l.2 ⟨q,rfl⟩⟩
    continuous := by
      rintro (k | l)
      · exact continuous_quotient_mk'.comp (continuous_inl.comp ((T.continuous _).subtype_mk _))
      · exact continuous_quotient_mk'.comp (continuous_inr.comp ((S.continuous _).subtype_mk _))
    fibers := by
      rintro (k | k) (l | l) p q
      · exact ((ll _ _).trans Subtype.ext_iff).trans (T.fibers _ _ _ _)
      · exact cross _ _ _ _
      · exact (eq_comm.trans (cross _ _ _ _)).trans eq_comm
      · exact ((rr _ _).trans Subtype.ext_iff).trans (S.fibers _ _ _ _)
    cover := by
      refine eq_univ_of_forall ?_
      rintro ⟨x | y⟩
      · obtain ⟨k,hk,p,hp⟩ := f.beyond hX x.2
        exact mem_iUnion.mpr ⟨.inl ⟨k,hk⟩,p,congrArg left (Subtype.ext hp)⟩
      · obtain ⟨k,hk,p,hp⟩ := g.beyond hY y.2
        exact mem_iUnion.mpr ⟨.inr ⟨k,hk⟩,p,congrArg right (Subtype.ext hp)⟩
    finalTopology := by
      intro U hU
      refine isQuotientMap_quotient_mk'.isClosed_preimage.mp (isClosed_sum_iff.mpr ⟨?_,?_⟩)
      · exact f.closed hX _ fun k hk => hU (.inl ⟨k,hk⟩)
      · exact g.closed hY _ fun k hk => hU (.inr ⟨k,hk⟩) }⟩

end Join

/-! ### Moving the discs -/

section Move
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A disc can be carried onto any disc in the same component of a surface. -/
lemma patch_carry (hX : Surface X) (p q : Patch X)
    (h : range q.map ⊆ connectedComponent (p.map (Chapter01.rim 1))) :
    ∃ (e : X ≃ₜ X) (φ : Circle ≃ₜ Circle), e '' p.core = q.core ∧
      ∀ z, e (p.map (Chapter01.rim z)) = q.map (Chapter01.rim (φ z)) := by
  let A := connectedComponent (p.map (Chapter01.rim 1))
  have hp : range p.map ⊆ A := disc_inside p _
  have cA : IsClopen A := part_clopen hX _
  haveI : ConnectedSpace A := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  obtain ⟨e,φ,ce,re⟩ := disc_move (open_part hX cA.isOpen) (p.within hp) (q.within h)
  let j : A ⊕ (Aᶜ : Set X) ≃ₜ X := Chapter04.joined cA.isOpen.isOpenEmbedding_subtypeVal
    cA.compl.isOpen.isOpenEmbedding_subtypeVal (fun b c h => c.2 (h ▸ b.2)) fun y =>
      (em (y ∈ A)).imp (fun h => ⟨⟨y,h⟩,rfl⟩) fun h => ⟨⟨y,h⟩,rfl⟩
  let E : X ≃ₜ X := (j.symm.trans (e.sumCongr (.refl _))).trans j
  have at_ (x : A) : E x = (e x).val := by
    have : j.symm x.val = .inl x := j.symm_apply_eq.mpr rfl
    change j (e.sumCongr (.refl _) (j.symm x.val)) = _
    rw [this]; rfl
  refine ⟨E,φ,?_,fun z => ?_⟩
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      have yA := hp (p.core_range hy)
      rw [at_ ⟨y,yA⟩]
      exact (q.within_core h _).mp (ce.le ⟨_,(p.within_core hp ⟨y,yA⟩).mpr hy,rfl⟩)
    · intro hx
      obtain ⟨y,hy,ey⟩ := ce.ge ((q.within_core h ⟨x,h (q.core_range hx)⟩).mpr hx)
      exact ⟨y,(p.within_core hp y).mp hy,(at_ y).trans (congrArg Subtype.val ey)⟩
  · exact (at_ _).trans (congrArg Subtype.val (re z))

lemma carried_rest {p : Patch X} {q : Patch Y} (e : X ≃ₜ Y) (h : e '' p.core = q.core)
    (θ : Circle → Circle) (r : ∀ z, e (p.map (Chapter01.rim z)) = q.map (Chapter01.rim (θ z))) :
    ∃ f : p.rest ≃ₜ q.rest, ∀ z, f (p.edge z) = q.edge (θ z) :=
  ⟨(e.image _).trans (Homeomorph.setCongr (by rw [image_compl_eq e.bijective,h])),
    fun z => Subtype.ext (r z)⟩

lemma onto_triangle {I V : Type} [DecidableEq V] (hX : Surface X) (T : Triangulation I V X) (p : Patch X) :
    letI := hX.1
    ∃ i, ∀ α, ∃ (e : X ≃ₜ X) (φ : Circle ≃ₜ Circle), e '' p.core = (tilePatch T i α).core ∧
      ∀ z, e (p.map (Chapter01.rim z)) = (tilePatch T i α).map (Chapter01.rim (φ z)) := by
  letI := hX.1
  obtain ⟨i,t,ht⟩ := covered T (p.map (Chapter01.rim 1))
  refine ⟨i,fun α => patch_carry hX p _ ?_⟩
  exact (tileMap_range T i α).le.trans
    ((tile_connected T i).isPreconnected.subset_connectedComponent ⟨t,ht⟩)

/-- The connected sum is made by removing a triangle from each surface and joining the two
boundaries so that vertices go to vertices and sides to sides, linearly. -/
theorem sum_on_triangles {I J V W : Type} [DecidableEq V] [DecidableEq W] (hX : Surface X)
    (hY : Surface Y) (T : Triangulation I V X) (S : Triangulation J W Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) :
    letI := hX.1; letI := hY.1
    ∃ i j α β, Nonempty (ConnectedSum hX hY p q φ ≃ₜ
      Glue (tilePatch T i α).edge (tilePatch S j β).edge) := by
  letI := hX.1; letI := hY.1
  obtain ⟨i,hi⟩ := onto_triangle hX T p
  obtain ⟨j,hj⟩ := onto_triangle hY S q
  let α : Fin 3 ≃ ↥(T.labels i) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,T.three])).symm
  let γ : Fin 3 ≃ ↥(S.labels j) := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,S.three])).symm
  obtain ⟨e,a,ce,re⟩ := hi α
  obtain ⟨f,b,cf,rf⟩ := hj γ
  let ψ : Circle ≃ₜ Circle := (a.symm.trans φ).trans b
  have done (β : Fin 3 ≃ ↥(S.labels j)) (n : Y ≃ₜ Y) (cn : n '' q.core = (tilePatch S j β).core)
      (θ : Circle → Circle) (rn : ∀ z, n (q.map (Chapter01.rim z)) =
        (tilePatch S j β).map (Chapter01.rim (θ z))) (h : ∀ z, θ (φ z) = a z) :
      ∃ i j α β, Nonempty (ConnectedSum hX hY p q φ ≃ₜ
        Glue (tilePatch T i α).edge (tilePatch S j β).edge) := by
    obtain ⟨m,hm⟩ := carried_rest e ce a re
    obtain ⟨k,hk⟩ := carried_rest n cn θ rn
    exact ⟨i,j,α,β,glue_congr m k a.toEquiv hm fun z => (hk (φ z)).trans (congrArg _ (h z))⟩
  rcases turning_or ψ with h | h
  · obtain ⟨g,cg,rg⟩ := twist_edge hY (tilePatch S j γ) h.symm
    refine done γ (f.trans g) ?_ (ψ.symm ∘ b) (fun z => ?_) fun z => ?_
    · change (g ∘ f) '' _ = _
      rw [image_comp,cf,cg]
    · change g (f _) = _
      rw [rf,rg]; rfl
    · rw [comp_apply,ψ.symm_apply_eq]
      change _ = b (φ (a.symm (a z)))
      rw [a.symm_apply_apply]
  · let ρ : Circle ≃ₜ Circle := ⟨⟨turnRim,turnRim,turnRim_twice,turnRim_twice⟩,turnRim_cont,turnRim_cont⟩
    let γ' := (Equiv.swap 1 2).trans γ
    let b' := b.trans ρ
    have cor : (tilePatch S j γ').core = (tilePatch S j γ).core := by
      change tileMap S j _ '' _ = tileMap S j _ '' _
      rw [tileMap_core,tileMap_core]
    have rot (z : Circle) : (tilePatch S j γ').map (Chapter01.rim (turnRim z)) =
        (tilePatch S j γ).map (Chapter01.rim z) := by
      rw [tilePatch_turned,← turnRim_spec,turnRim_twice]
    let ψ' : Circle ≃ₜ Circle := ψ.trans ρ
    have h' : Turning ψ' := by
      rcases turning_or ψ' with k | k
      · exact k
      refine (turnRim_reverses ?_).elim
      let ψi : Circle ≃ₜ Circle := ψ.trans (.inv Circle)
      let ψj : Circle ≃ₜ Circle := ψ'.trans (.inv Circle)
      have hi : Turning ψi := h
      have hj : Turning ψj := k
      have := (hj.comp hi.symm).mirror
      refine (congrArg Turning (funext fun z => ?_)).mp this
      change (ψj (ψi.symm z⁻¹))⁻¹ = turnRim z
      have e : ψ (ψi.symm z⁻¹) = z := by
        have := ψi.apply_symm_apply z⁻¹
        exact inv_injective this
      change (turnRim (ψ (ψi.symm z⁻¹)))⁻¹⁻¹ = _
      rw [e,inv_inv]
    obtain ⟨g,cg,rg⟩ := twist_edge hY (tilePatch S j γ') h'.symm
    refine done γ' (f.trans g) ?_ (ψ'.symm ∘ b') (fun z => ?_) fun z => ?_
    · change (g ∘ f) '' _ = _
      rw [image_comp,cf,← cor,cg]
    · change g (f _) = _
      rw [rf,← rot,rg]; rfl
    · rw [comp_apply,ψ'.symm_apply_eq]
      change _ = turnRim (b (φ (a.symm (a z))))
      rw [a.symm_apply_apply]; rfl

end Move

/-- Exercise 4.11 (p. 78, PDF 84): a connected sum of triangulated surfaces has a triangulation.
The triangulations may be infinite, and any closed discs and any gluing are allowed. -/
theorem exercise_4_11 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (hX : Surface X)
    (hY : Surface Y) (tX : p083_l09 X) (tY : p083_l09 Y) (p : Patch X) (q : Patch Y)
    (φ : Circle ≃ₜ Circle) : p083_l09 (ConnectedSum hX hY p q φ) := by
  classical
  obtain ⟨I,V,dV,-,⟨T⟩⟩ := tX
  obtain ⟨J,W,dW,-,⟨S⟩⟩ := tY
  letI := hX.1; letI := hY.1
  obtain ⟨i,j,α,β,⟨e⟩⟩ := sum_on_triangles hX hY T S p q φ
  let U := V ⊕ {w // w ∉ S.labels j}
  let μ : V ↪ U := ⟨Sum.inl,Sum.inl_injective⟩
  let ν₀ : W → U := fun w => if h : w ∈ S.labels j then .inl (α (β.symm ⟨w,h⟩)).val else .inr ⟨w,h⟩
  have on_ (k : Fin 3) : ν₀ (β k) = .inl (α k).val := by
    change dite _ _ _ = _
    rw [dif_pos (β k).2]
    exact congrArg (fun z => (.inl (α z).val : U)) (β.symm_apply_apply k)
  have off_ (w) (h : w ∉ S.labels j) : ν₀ w = .inr ⟨w,h⟩ := dif_neg h
  have pick (w) (h : w ∈ S.labels j) : ∃ k, w = (β k).val :=
    ⟨β.symm ⟨w,h⟩,(congrArg Subtype.val (β.apply_symm_apply ⟨w,h⟩)).symm⟩
  have inj : Injective ν₀ := by
    intro w w' h
    by_cases a : w ∈ S.labels j <;> by_cases b : w' ∈ S.labels j
    · obtain ⟨k,rfl⟩ := pick w a
      obtain ⟨l,rfl⟩ := pick w' b
      rw [on_,on_] at h
      rw [α.injective (Subtype.ext (Sum.inl_injective h))]
    · obtain ⟨k,rfl⟩ := pick w a
      rw [on_,off_ w' b] at h; cases h
    · obtain ⟨l,rfl⟩ := pick w' b
      rw [on_,off_ w a] at h; cases h
    · rw [off_ w a,off_ w' b] at h
      exact congrArg Subtype.val (Sum.inr_injective h)
  let ν : W ↪ U := ⟨ν₀,inj⟩
  let T' := relabel T μ
  let S' := relabel S ν
  let P := tilePatch T i α
  let Q := tilePatch S j β
  have fP : Fills T' i P := ⟨(tileMap_range T i α).trans (relabel_tile T μ i).symm,by
    refine (tileMap_core T i α).trans ?_
    ext x
    constructor
    · intro h v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
      rw [relabel_coordinate]; exact h w hw
    · intro h v hv
      have := h (μ v) (Finset.mem_map_of_mem μ hv)
      rwa [relabel_coordinate] at this⟩
  have fQ : Fills S' j Q := ⟨(tileMap_range S j β).trans (relabel_tile S ν j).symm,by
    refine (tileMap_core S j β).trans ?_
    ext x
    constructor
    · intro h v hv
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hv
      rw [relabel_coordinate]; exact h w hw
    · intro h v hv
      have := h (ν v) (Finset.mem_map_of_mem ν hv)
      rwa [relabel_coordinate] at this⟩
  have same : T'.labels i = S'.labels j := by
    ext v
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      refine Finset.mem_map.mpr ⟨(β (α.symm ⟨w,hw⟩)).val,(β _).2,?_⟩
      change ν₀ _ = .inl w
      rw [on_,α.apply_symm_apply]
    · intro h
      obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨k,rfl⟩ := pick w hw
      exact Finset.mem_map.mpr ⟨(α k).val,(α k).2,(on_ k).symm⟩
  have shared (k l v) (h : v ∈ T'.labels k) (g : v ∈ S'.labels l) : v ∈ T'.labels i := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp h
    obtain ⟨w,hw,ew⟩ := Finset.mem_map.mp g
    change ν₀ w = .inl x at ew
    by_cases m : w ∈ S.labels j
    · rw [same]
      exact Finset.mem_map.mpr ⟨w,m,ew⟩
    · rw [off_ w m] at ew; cases ew
  have level (z) : coordinate T' (P.map (Chapter01.rim z)) = coordinate S' (Q.map (Chapter01.rim z)) := by
    funext v
    by_cases h : v ∈ T'.labels i
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨k,hk⟩ := α.surjective ⟨w,hw⟩
      obtain rfl : (α k).val = w := congrArg Subtype.val hk
      rw [relabel_coordinate,show μ (α k).val = ν (β k).val from (on_ k).symm,relabel_coordinate]
      exact (tileMap_at T i α _ k).trans (tileMap_at S j β _ k).symm
    · rw [coordinate_off T' (fP.whole.le (mem_range_self _)) h,
        coordinate_off S' (fQ.whole.le (mem_range_self _)) (same ▸ h)]
  obtain ⟨R⟩ := join_triangulated hX hY fP fQ shared level
  have n : Nonempty ({k // k ≠ i} ⊕ {l // l ≠ j}) := by
    obtain ⟨k,-⟩ := covered R (Quotient.mk _ (.inl (P.edge 1)))
    exact ⟨k⟩
  exact ⟨_,U,inferInstance,n,⟨R.rename (.refl _) (.refl _) e.symm⟩⟩
abbrev ConnectedSumsOfTriangulatedSurfaces := @exercise_4_11

end
end Kinsey.TopologyOfSurfaces.Chapter05
