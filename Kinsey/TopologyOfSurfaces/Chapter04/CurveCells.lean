import Kinsey.TopologyOfSurfaces.Chapter10.RingLoops

/-!
Cells cut out of a surface by finitely many curves. An arc whose ends lie on the curves, or a
closed curve with two points on them, cuts the cells into more cells.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter04.Nets
open Set Function Topology Metric Chapter10.Tiling
noncomputable section

abbrev Plate := Chapter01.Disc
def core : Set Plate := {z | ‖(z:ℂ)‖ < 1}
def rims : Set Plate := {z | ‖(z:ℂ)‖ = 1}

lemma core_open : IsOpen core := isOpen_lt (by fun_prop) continuous_const

lemma core_rims : core ∪ rims = univ :=
  eq_univ_of_forall fun z => (mem_closedBall_zero_iff.mp z.2).lt_or_eq

lemma core_off {z : Plate} (h : z ∈ core) : z ∉ rims := fun k => h.ne k

lemma rims_range : rims = range Chapter01.rim := by
  ext z
  constructor
  · exact fun h => ⟨⟨z,mem_sphere_zero_iff_norm.mpr h⟩,rfl⟩
  · rintro ⟨u,rfl⟩
    exact Circle.norm_coe u

lemma core_connected : IsPreconnected core := by
  have : Subtype.val '' core = ball (0:ℂ) 1 := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact mem_ball_zero_iff.mpr hw
    · exact fun h => ⟨⟨z,ball_subset_closedBall h⟩,mem_ball_zero_iff.mp h,rfl⟩
  rw [← IsInducing.subtypeVal.isPreconnected_image,this]
  exact (convex_ball _ _).isPreconnected

/-- A curve with its inside, as a disc with the given boundary values. -/
lemma fill_plate {h : Circle → ℂ} (hc : Continuous h) (hi : Injective h) :
    ∃ G : C(Plate,ℂ), Injective G ∧ G '' core = inside (range h) ∧
      ∀ u, G (Chapter01.rim u) = h u := by
  obtain ⟨E,c,i,im,e⟩ := fill_curve hc hi
  have inj : Injective fun z : Plate => E z := fun z w k => Subtype.ext (i z.2 w.2 k)
  refine ⟨⟨fun z => E z,c.comp_continuous continuous_subtype_val fun z => z.2⟩,inj,?_,e⟩
  have rim : (fun z : Plate => E z) '' rims = range h := by
    rw [rims_range,← range_comp]
    exact congrArg range (funext e)
  have all : (fun z : Plate => E z) '' univ = inside (range h) ∪ range h := by
    rw [← im,image_univ]
    exact (image_eq_range E _).symm
  have : (fun z : Plate => E z) '' core = (fun z : Plate => E z) '' univ \ range h := by
    rw [← rim,← image_sdiff inj,← core_rims,union_sdiff_right]
    congr 1
    exact (sdiff_eq_left.mpr (disjoint_left.mpr fun z => core_off)).symm
  change (fun z : Plate => E z) '' core = _
  rw [this,all,union_sdiff_right]
  exact sdiff_eq_left.mpr (disjoint_left.mpr fun z h => h.1)

variable {X : Type*} [TopologicalSpace X] {Γ Δ S U V A : Set X}

/-- `U` is the inside of a closed disc whose rim lies on `Γ`, and `U` misses `Γ`. -/
def Cell (Γ U : Set X) : Prop := ∃ E : C(Plate,X), Injective E ∧ E '' core = U ∧
  E '' rims ⊆ Γ ∧ (∀ x ∈ U, x ∉ Γ) ∧ IsOpen U

namespace Cell

lemma isOpen (h : Cell Γ U) : IsOpen U := h.choose_spec.2.2.2.2
lemma off (h : Cell Γ U) : ∀ x ∈ U, x ∉ Γ := h.choose_spec.2.2.2.1

lemma connected (h : Cell Γ U) : IsPreconnected U := by
  obtain ⟨E,-,rfl,-⟩ := h
  exact core_connected.image E E.continuous.continuousOn

lemma nonempty (h : Cell Γ U) : U.Nonempty := by
  obtain ⟨E,-,rfl,-⟩ := h
  exact ⟨_,⟨0,by simp⟩,by simp [core],rfl⟩

lemma closure_sub [T2Space X] (h : Cell Γ U) : closure U ⊆ U ∪ Γ := by
  obtain ⟨E,-,rfl,r,-⟩ := h
  refine closure_minimal (t := E '' univ) (image_mono (subset_univ _))
    (isCompact_univ.image E.continuous).isClosed |>.trans ?_
  rw [← core_rims,image_union]
  exact union_subset_union_right _ r

/-- A connected set off the curves which meets a cell lies in it. -/
lemma catches [T2Space X] (h : Cell Γ U) {T : Set X} (c : IsPreconnected T)
    (d : ∀ x ∈ T, x ∉ Γ) {x : X} (hx : x ∈ T) (k : x ∈ U) : T ⊆ U := by
  by_contra n
  obtain ⟨y,hy,ny⟩ := not_subset.mp n
  have cov : T ⊆ U ∪ (closure U)ᶜ := fun z hz => by
    by_cases m : z ∈ closure U
    · exact Or.inl ((h.closure_sub m).resolve_right (d z hz))
    · exact Or.inr m
  obtain ⟨z,-,a,b⟩ := c U (closure U)ᶜ h.isOpen isClosed_closure.isOpen_compl cov ⟨x,hx,k⟩
    ⟨y,hy,(cov hy).resolve_left ny⟩
  exact b (subset_closure a)

lemma same [T2Space X] (h : Cell Γ U) (k : Cell Γ V) {x : X} (hU : x ∈ U) (hV : x ∈ V) : U = V :=
  (k.catches h.connected h.off hU hV).antisymm (h.catches k.connected k.off hV hU)

lemma widen (h : Cell Γ U) (sub : Γ ⊆ Δ) (d : ∀ x ∈ U, x ∉ Δ) : Cell Δ U := by
  obtain ⟨E,i,e,r,-,o⟩ := h
  exact ⟨E,i,e,r.trans sub,d,o⟩

end Cell

/-- The inside of a curve drawn in a cell is a cell. -/
lemma trim [T2Space X] {E : C(Plate,X)} (i : Injective E) (o : IsOpen (E '' core)) {C : Set ℂ}
    (h : Loop C) (sub : inside C ⊆ ball 0 1) (sub' : C ⊆ closedBall 0 1)
    (r : ∀ z : Plate, (z:ℂ) ∈ C → E z ∈ Δ) (d : ∀ z : Plate, (z:ℂ) ∈ inside C → E z ∉ Δ) :
    Cell Δ (E '' {z | (z:ℂ) ∈ inside C}) := by
  obtain ⟨f,hf,fi,rfl⟩ := h.map
  obtain ⟨G,Gi,Gc,Gr⟩ := fill_plate hf fi
  have Gall (z : Plate) : G z ∈ closedBall (0:ℂ) 1 := by
    have : z ∈ core ∪ rims := by rw [core_rims]; trivial
    rcases this with k | k
    · exact ball_subset_closedBall (sub (Gc ▸ ⟨z,k,rfl⟩))
    · rw [rims_range] at k
      obtain ⟨u,rfl⟩ := k
      rw [Gr]
      exact sub' ⟨u,rfl⟩
  refine ⟨⟨fun z => E ⟨G z,Gall z⟩,by fun_prop⟩,fun z w e => Gi (congrArg Subtype.val (i e)),
    ?_,?_,?_,?_⟩
  · ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨G z,Gall z⟩,Gc ▸ ⟨z,hz,rfl⟩,rfl⟩
    · rintro ⟨w,hw,rfl⟩
      have hw : (w:ℂ) ∈ inside (range f) := hw
      rw [← Gc] at hw
      obtain ⟨z,hz,e⟩ := hw
      exact ⟨z,hz,congrArg E (Subtype.ext e)⟩
  · rw [rims_range]
    rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
    exact r _ (by change G _ ∈ _; rw [Gr]; exact ⟨u,rfl⟩)
  · rintro _ ⟨z,hz,rfl⟩
    exact d z hz
  · have cl : IsClosed {z : Plate | (z:ℂ) ∈ inside (range f)}ᶜ :=
      ((inside_open h).preimage continuous_subtype_val).isClosed_compl
    have : E '' {z | (z:ℂ) ∈ inside (range f)} =
        E '' core \ E '' {z : Plate | (z:ℂ) ∈ inside (range f)}ᶜ := by
      rw [← image_sdiff i]
      congr 1
      ext z
      exact ⟨fun k => ⟨mem_ball_zero_iff.mp (sub k),fun n => n k⟩,fun k => not_not.mp k.2⟩
    rw [this]
    exact o.sdiff (cl.isCompact.image E.continuous).isClosed

/-- An arc across a cell cuts it into two cells. -/
theorem Cell.split [T2Space X] (h : Cell Γ U) {p q : X} (a : Arc A p q) (hp : p ∈ Γ) (hq : q ∈ Γ)
    (sub : A ⊆ U ∪ {p,q}) :
    ∃ V W, Cell (Γ ∪ A) V ∧ Cell (Γ ∪ A) W ∧ V ∪ W = U \ A := by
  obtain ⟨E,i,rfl,r,d,o⟩ := h
  have emb := E.continuous.isClosedEmbedding i
  have pU : p ∉ E '' core := fun k => d p k hp
  have qU : q ∉ E '' core := fun k => d q k hq
  have inside_range : A ⊆ range E := by
    obtain ⟨α,j,rfl,rfl,rfl⟩ := a
    have dense : closure (Ioo (0:unitInterval) 1) = univ := by
      rw [closure_Ioo zero_ne_one]
      exact eq_univ_of_forall fun t => ⟨t.2.1,t.2.2⟩
    rw [range_subset_iff]
    intro t
    have : t ∈ closure (Ioo (0:unitInterval) 1) := by rw [dense]; trivial
    refine map_mem_closure α.continuous this (fun s hs => ?_) |> emb.isClosed_range.closure_eq.subset
    rcases sub ⟨s,rfl⟩ with k | k | k
    · exact image_subset_range _ _ k
    · exact absurd (j k) hs.1.ne'
    · exact absurd (j k) hs.2.ne
  let e := emb.isEmbedding.toHomeomorph
  obtain ⟨z,hz⟩ := inside_range a.left
  obtain ⟨w,hw⟩ := inside_range a.right
  have up {v : Plate} (k : E v ∉ E '' core) : v ∈ rims := by
    have : v ∈ core ∪ rims := by rw [core_rims]; trivial
    exact this.resolve_left fun m => k ⟨v,m,rfl⟩
  have zr := up (hz ▸ pU)
  have wr := up (hw ▸ qU)
  let B : Set ℂ := Subtype.val '' (E ⁻¹' A)
  have b : Arc B (z:ℂ) (w:ℂ) := by
    obtain ⟨α,j,a0,a1,rfl⟩ := a
    have ev (t) : E (e.symm ⟨α t,inside_range ⟨t,rfl⟩⟩) = α t :=
      congrArg Subtype.val (e.apply_symm_apply _)
    refine ⟨⟨fun t => (e.symm ⟨α t,inside_range ⟨t,rfl⟩⟩ : Plate),?_⟩,?_,?_,?_,?_⟩
    · exact continuous_subtype_val.comp (e.symm.continuous.comp (by fun_prop))
    · intro s t k
      refine j ?_
      rw [← ev s,← ev t]
      exact congrArg E (Subtype.ext k)
    · exact congrArg Subtype.val (i ((ev 0).trans (a0.trans hz.symm)))
    · exact congrArg Subtype.val (i ((ev 1).trans (a1.trans hw.symm)))
    · ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨_,⟨t,(ev t).symm⟩,rfl⟩
      · rintro ⟨y,⟨t,ht⟩,rfl⟩
        exact ⟨t,congrArg Subtype.val (i ((ev t).trans ht))⟩
  have ne : (⟨z,mem_sphere_zero_iff_norm.mpr zr⟩ : Circle) ≠ ⟨w,mem_sphere_zero_iff_norm.mpr wr⟩ :=
    fun k => b.ne (congrArg (fun u : Circle => (u:ℂ)) k)
  obtain ⟨P,Q,hP,hQ,meet,cov⟩ := circle_arcs ne
  have cc : Continuous fun z : Circle => (z:ℂ) :=
    continuous_subtype_val (p := fun z : ℂ => z ∈ Submonoid.unitSphere ℂ)
  have ci : Injective fun z : Circle => (z:ℂ) := fun _ _ => Circle.ext
  have hP := hP.image cc ci.injOn
  have hQ := hQ.image cc ci.injOn
  have full : (fun z : Circle => (z:ℂ)) '' P ∪ (fun z : Circle => (z:ℂ)) '' Q = sphere 0 1 := by
    rw [← image_union,cov,image_univ]
    ext v
    exact ⟨by rintro ⟨u,rfl⟩; exact u.2,fun k => ⟨⟨v,k⟩,rfl⟩⟩
  have across : B ⊆ ball 0 1 ∪ {(z:ℂ),(w:ℂ)} := by
    rintro _ ⟨v,hv,rfl⟩
    rcases sub hv with ⟨u,hu,k⟩ | k | k
    · exact Or.inl (mem_ball_zero_iff.mpr (i k ▸ hu))
    · exact Or.inr (Or.inl (congrArg Subtype.val (i (k.trans hz.symm))))
    · exact Or.inr (Or.inr (congrArg Subtype.val (i (k.trans hw.symm))))
  obtain ⟨l1,l2,-,tot⟩ := theta hP hQ b (by
    rw [← image_inter ci]
    rintro _ ⟨u,hu,rfl⟩
    exact (meet hu).imp (congrArg Subtype.val) (congrArg Subtype.val))
    (by rw [full,circle_inside]; exact across)
  rw [full,circle_inside] at tot
  have Bs : B ⊆ closedBall 0 1 := by rintro _ ⟨v,-,rfl⟩; exact v.2
  have one {R : Set ℂ} (l : Loop (R ∪ B)) (hR : R ⊆ sphere 0 1)
      (k : inside (R ∪ B) ⊆ ball 0 1 \ B) :
      Cell (Γ ∪ A) (E '' {v | (v:ℂ) ∈ inside (R ∪ B)}) := by
    refine trim i o l (k.trans sdiff_subset) (union_subset (hR.trans sphere_subset_closedBall) Bs)
      ?_ ?_
    · rintro v (m | ⟨u,hu,m⟩)
      · exact Or.inl (r ⟨v,mem_sphere_zero_iff_norm.mp (hR m),rfl⟩)
      · exact Or.inr ((Subtype.ext m : u = v) ▸ hu)
    · rintro v m (n | n)
      · exact d _ ⟨v,mem_ball_zero_iff.mp (k m).1,rfl⟩ n
      · exact (k m).2 ⟨v,n,rfl⟩
  refine ⟨_,_,one l1 (full ▸ subset_union_left) (tot ▸ subset_union_left),
    one l2 (full ▸ subset_union_right) (tot ▸ subset_union_right),?_⟩
  rw [← image_union]
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    have hv := tot.subset hv
    exact ⟨⟨v,mem_ball_zero_iff.mp hv.1,rfl⟩,fun k => hv.2 ⟨v,k,rfl⟩⟩
  · rintro ⟨⟨v,hv,rfl⟩,n⟩
    refine ⟨v,tot.superset ⟨mem_ball_zero_iff.mpr hv,?_⟩,rfl⟩
    rintro ⟨u,hu,m⟩
    exact n ((Subtype.ext m : u = v) ▸ hu)

/-- Finitely many cells cover `S` off the curves. -/
def Patchwork (Γ S : Set X) : Prop := ∃ 𝓤 : Set (Set X), 𝓤.Finite ∧ (∀ U ∈ 𝓤, Cell Γ U) ∧
  S \ Γ ⊆ ⋃₀ 𝓤

lemma Patchwork.add_ear [T2Space X] (h : Patchwork Γ S) {p q : X} (a : Arc A p q) (hp : p ∈ Γ)
    (hq : q ∈ Γ) (meet : A ∩ Γ ⊆ {p,q}) : Patchwork (Γ ∪ A) S := by
  obtain ⟨𝓤,fin,cells,cov⟩ := h
  have one : ∀ U ∈ 𝓤, ∃ 𝓥 : Set (Set X), 𝓥.Finite ∧ (∀ V ∈ 𝓥, Cell (Γ ∪ A) V) ∧
      U \ A ⊆ ⋃₀ 𝓥 := by
    intro U hU
    have cU := cells U hU
    by_cases k : ∃ x ∈ A, x ∈ U
    · obtain ⟨x,xA,xU⟩ := k
      have sub : A ⊆ U ∪ {p,q} := by
        obtain ⟨α,j,rfl,rfl,rfl⟩ := a
        have c : IsPreconnected (α '' Ioo 0 1) :=
          isPreconnected_Ioo.image α α.continuous.continuousOn
        have inner {t} (n : α t ∉ ({α 0,α 1} : Set X)) : t ∈ Ioo 0 1 :=
          ⟨lt_of_le_of_ne t.2.1 fun e => n (Or.inl (congrArg α e.symm)),
            lt_of_le_of_ne t.2.2 fun e => n (Or.inr (congrArg α e))⟩
        have offΓ : ∀ y ∈ α '' Ioo 0 1, y ∉ Γ := by
          rintro _ ⟨t,ht,rfl⟩ m
          rcases meet ⟨⟨t,rfl⟩,m⟩ with e | e
          · exact ht.1.ne' (j e)
          · exact ht.2.ne (j e)
        obtain ⟨s,rfl⟩ := xA
        have hs := inner (t := s) fun e => cU.off _ xU
          (e.elim (fun e => e ▸ hp) fun e => (mem_singleton_iff.mp e) ▸ hq)
        have all := cU.catches c offΓ ⟨s,hs,rfl⟩ xU
        rintro _ ⟨t,rfl⟩
        by_cases n : α t ∈ ({α 0,α 1} : Set X)
        · exact Or.inr n
        · exact Or.inl (all ⟨t,inner n,rfl⟩)
      obtain ⟨V,W,hV,hW,e⟩ := cU.split a hp hq sub
      refine ⟨{V,W},by simp,by rintro _ (rfl | rfl) <;> assumption,?_⟩
      rw [sUnion_pair,e]
    · refine ⟨{U},finite_singleton U,?_,by simp⟩
      rintro _ rfl
      exact cU.widen subset_union_left fun x hx m => m.elim (cU.off x hx) fun m => k ⟨x,m,hx⟩
  choose! 𝓥 fV cV sV using one
  refine ⟨⋃ U ∈ 𝓤, 𝓥 U,fin.biUnion fV,?_,?_⟩
  · intro V hV
    obtain ⟨U,hU,hV⟩ := mem_iUnion₂.mp hV
    exact cV U hU V hV
  · rintro x ⟨hx,n⟩
    obtain ⟨U,hU,xU⟩ := cov ⟨hx,fun k => n (Or.inl k)⟩
    obtain ⟨V,hV,xV⟩ := sV U hU ⟨xU,fun k => n (Or.inr k)⟩
    exact ⟨V,mem_iUnion₂.mpr ⟨U,hU,hV⟩,xV⟩

lemma Patchwork.add_arc [T2Space X] (h : Patchwork Γ S) {p q : X} (a : Arc A p q) (hp : p ∈ Γ)
    (hq : q ∈ Γ) (fin : (A ∩ Γ).Finite) : Patchwork (Γ ∪ A) S := by
  induction n : (A ∩ Γ).ncard using Nat.strong_induction_on generalizing Γ A p q with
  | _ n ih =>
    by_cases k : A ∩ Γ ⊆ {p,q}
    · exact h.add_ear a hp hq k
    obtain ⟨r,⟨rA,rΓ⟩,nr⟩ := not_subset.mp k
    obtain ⟨B,C,b,c,meet,rfl⟩ := a.cut rA (fun e => nr (Or.inl e)) fun e => nr (Or.inr e)
    subst n
    have sB : B ∩ Γ ⊆ (B ∪ C) ∩ Γ := inter_subset_inter_left _ subset_union_left
    have sC : C ∩ Γ ⊆ (B ∪ C) ∩ Γ := inter_subset_inter_left _ subset_union_right
    have h1 := ih _ (ncard_lt_ncard (sB.ssubset_of_ne fun e => by
      have : q ∈ B ∩ Γ := e ▸ ⟨Or.inr c.right,hq⟩
      exact c.ne (meet ⟨this.1,c.right⟩).symm) fin) h b hp rΓ (fin.subset sB) rfl
    have e : C ∩ (Γ ∪ B) = C ∩ Γ := by
      rw [inter_union_distrib_left]
      refine union_eq_left.mpr ?_
      rintro x ⟨xC,xB⟩
      obtain rfl : x = r := meet ⟨xB,xC⟩
      exact ⟨xC,rΓ⟩
    have h2 := ih _ (by
      rw [e]
      exact ncard_lt_ncard (sC.ssubset_of_ne fun e => by
        have : p ∈ C ∩ Γ := e ▸ ⟨Or.inl b.left,hp⟩
        exact b.ne (meet ⟨b.left,this.1⟩)) fin) h1 c (Or.inl rΓ) (Or.inl hq)
        (by rw [e]; exact fin.subset sC) rfl
    rwa [union_assoc] at h2

/-- A closed curve which meets the others in finitely many points, and at least two. -/
theorem Patchwork.add_loop [T2Space X] (h : Patchwork Γ S) {C : Set X} (l : Loop C)
    (fin : (C ∩ Γ).Finite) (two : (C ∩ Γ).Nontrivial) : Patchwork (Γ ∪ C) S := by
  obtain ⟨p,hp,q,hq,ne⟩ := two
  obtain ⟨A,B,a,b,meet,rfl⟩ := l.split hp.1 hq.1 ne
  have h1 := h.add_arc a hp.2 hq.2 (fin.subset (inter_subset_inter_left _ subset_union_left))
  have h2 := h1.add_arc b (Or.inl hp.2) (Or.inl hq.2) (by
    refine (fin.union (finite_singleton q |>.insert p)).subset ?_
    rintro x ⟨xB,m | m⟩
    · exact Or.inl ⟨Or.inr xB,m⟩
    · exact Or.inr (meet ⟨m,xB⟩))
  rwa [union_assoc] at h2

lemma Patchwork.union {T : Set X} (h : Patchwork Γ S) (k : Patchwork Γ T) : Patchwork Γ (S ∪ T) := by
  obtain ⟨𝓤,f,c,s⟩ := h
  obtain ⟨𝓥,g,d,t⟩ := k
  refine ⟨𝓤 ∪ 𝓥,f.union g,fun U => Or.rec (c U) (d U),?_⟩
  rw [union_sdiff_distrib,sUnion_union]
  exact union_subset_union s t

lemma Patchwork.iUnion {ι : Type*} [Finite ι] {T : ι → Set X} (h : ∀ i, Patchwork Γ (T i)) :
    Patchwork Γ (⋃ i, T i) := by
  choose 𝓤 f c s using h
  refine ⟨⋃ i, 𝓤 i,finite_iUnion f,?_,?_⟩
  · intro U hU
    obtain ⟨i,hi⟩ := mem_iUnion.mp hU
    exact c i U hi
  · rintro x ⟨hx,n⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    obtain ⟨U,hU,xU⟩ := s i ⟨hi,n⟩
    exact ⟨U,mem_iUnion.mpr ⟨i,hU⟩,xU⟩

end
end Kinsey.TopologyOfSurfaces.Chapter04.Nets
