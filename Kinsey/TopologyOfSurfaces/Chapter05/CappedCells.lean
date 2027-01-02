import Kinsey.TopologyOfSurfaces.Chapter05.CappedCharts
import Kinsey.TopologyOfSurfaces.Chapter05.EulerInvariance
import Kinsey.TopologyOfSurfaces.Chapter04.WordSums

/-!
A cell complex on a surface with boundary extends over the discs that fill its
boundary circles, with one new 2-cell for each circle.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter05
open Set Function Topology Metric
open Chapter04
noncomputable section

section Push
variable {I J X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma closure_push {f : X → Y} (hf : IsClosedEmbedding f) (A : Set X) :
    closure (f '' A) = f '' closure A :=
  hf.isClosedMap.closure_image_eq_of_continuous hf.continuous A

/-- A cell keeps its properties in a larger space that contains the first one as a closed set. -/
lemma CellData.push {C : Cells I X} {C' : Cells J Y} {f : X → Y} (hf : IsClosedEmbedding f)
    {g : I → J} {i : I} (h : CellData C i) (dim : ∀ i, C'.dim (g i) = C.dim i)
    (core : ∀ i, C'.core (g i) = f '' C.core i) (faces : ∀ i, C'.faces (g i) = g '' C.faces i) :
    CellData C' (g i) := by
  obtain ⟨⟨e⟩,fin,low,cl⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · rw [core,dim]
    exact ⟨(hf.isEmbedding.homeomorphImage _).symm.trans e⟩
  · rw [faces]; exact fin.image g
  · rw [faces]
    rintro _ ⟨j,hj,rfl⟩
    rw [dim,dim,faces]
    exact ⟨(low j hj).1,image_mono (low j hj).2⟩
  · rw [core,closure_push hf,← image_sdiff hf.injective,cl,faces,biUnion_image,image_iUnion₂]
    exact iUnion₂_congr fun j _ => (core j).symm

end Push

section Cap
variable {I X : Type} [TopologicalSpace X] {k : ℕ}

def oldPart (b : BoundaryParam X k) (x : X) : definition_5_16 b := Quotient.mk _ (.inl x)

def newPart (b : BoundaryParam X k) (j : Fin k) (z : Chapter01.Disc) : definition_5_16 b :=
  Quotient.mk _ (.inr (j,z))

lemma cap_sewn (b : BoundaryParam X k) :
    Sewn (fun z => (.inl (b.rim z) : X ⊕ (Fin k × Chapter01.Disc)))
      (fun z => .inr (z.1,Chapter01.rim z.2)) (fun y => (Quotient.mk _ y : definition_5_16 b)) :=
  sewn (continuous_inl.comp b.embedding.continuous) (continuous_inr.comp
      (continuous_fst.prodMk (Chapter01.rim_continuous.comp continuous_snd)))
    (fun _ _ e => b.embedding.injective (Sum.inl_injective e))
    (fun x y e => by
      have := Sum.inr_injective e
      exact Prod.ext (Prod.mk.inj this).1 (rim_inj' (Prod.mk.inj this).2))
    (fun _ _ e => Sum.inl_ne_inr e)

lemma cap_join (b : BoundaryParam X k) (j : Fin k) (u : Circle) :
    oldPart b (b.rim (j,u)) = newPart b j (Chapter01.rim u) := (cap_sewn b).join (j,u)

lemma old_new (b : BoundaryParam X k) {x : X} {j : Fin k} {z : Chapter01.Disc}
    (e : oldPart b x = newPart b j z) : ∃ u, x = b.rim (j,u) ∧ z = Chapter01.rim u := by
  rcases ((cap_sewn b).fib _ _).mp e with h | ⟨⟨i,u⟩,h,h'⟩ | ⟨_,h,_⟩
  · exact absurd h Sum.inl_ne_inr
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr_injective h')
    exact ⟨u,Sum.inl_injective h,rfl⟩
  · exact absurd h Sum.inl_ne_inr

lemma new_new (b : BoundaryParam X k) {i j : Fin k} {y z : Chapter01.Disc}
    (e : newPart b i y = newPart b j z) : i = j ∧ y = z := by
  rcases ((cap_sewn b).fib _ _).mp e with h | ⟨_,h,_⟩ | ⟨_,_,h⟩
  · exact Prod.mk.inj (Sum.inr_injective h)
  · exact absurd h Sum.inr_ne_inl
  · exact absurd h Sum.inr_ne_inl

lemma old_embedding [T2Space X] (b : BoundaryParam X k) : IsClosedEmbedding (oldPart b) := by
  have s := cap_sewn b
  refine .of_continuous_injective_isClosedMap (s.quot.continuous.comp continuous_inl) ?_
    (s.closed.comp IsClosedEmbedding.inl.isClosedMap)
  intro x y e
  rcases (s.fib _ _).mp e with h | ⟨_,_,h⟩ | ⟨_,h,_⟩
  · exact Sum.inl_injective h
  · exact absurd h Sum.inl_ne_inr
  · exact absurd h Sum.inl_ne_inr

lemma new_embedding [T2Space X] (b : BoundaryParam X k) (j : Fin k) :
    IsClosedEmbedding (newPart b j) := by
  have s := cap_sewn b
  haveI := s.hausdorff
  exact (show Continuous (newPart b j) from s.quot.continuous.comp
    (continuous_inr.comp (continuous_const.prodMk continuous_id))).isClosedEmbedding
      fun y z e => (new_new b e).2

/-- The boundary circle with number `j`. -/
def circleAt (b : BoundaryParam X k) (j : Fin k) : Set X := range fun u => b.rim (j,u)

lemma circle_closed [T2Space X] (b : BoundaryParam X k) (j : Fin k) : IsClosed (circleAt b j) :=
  (isCompact_range (b.embedding.continuous.comp (continuous_const.prodMk continuous_id))).isClosed

/-- The old cells together with one 2-cell for every boundary circle. -/
def cappedCells (C : Cells I X) (K : Set I) (b : BoundaryParam X k) :
    Cells (I ⊕ Fin k) (definition_5_16 b) where
  dim := Sum.elim C.dim fun _ => 2
  core := Sum.elim (fun i => oldPart b '' C.core i) fun j => newPart b j '' {z | ‖z.val‖ < 1}
  faces := Sum.elim (fun i => .inl '' C.faces i) fun j => .inl '' {i ∈ K | C.core i ⊆ circleAt b j}

def cappedSet (K : Set I) (k : ℕ) : Set (I ⊕ Fin k) := .inl '' K ∪ range .inr

variable {C : Cells I X} {K : Set I}

/-- A cell that meets the boundary lies in one of the boundary circles. -/
lemma cell_on_rim [T2Space X] (hK : CellComplex C K) (hR : Realization C K = univ)
    (hd : ∀ i ∈ K, C.dim i ≤ 2) (b : BoundaryParam X k) {i : I} (hi : i ∈ K) {j : Fin k}
    (meet : (C.core i ∩ circleAt b j).Nonempty) : C.dim i ≤ 1 ∧ C.core i ⊆ circleAt b j := by
  have bd {z} : BoundaryPoint 1 (b.rim z) := b.cover.le ⟨z,rfl⟩
  have flat {i} (hi : i ∈ K) {z} (h : b.rim z ∈ C.core i) : C.dim i ≤ 1 := by
    by_contra n
    obtain ⟨ψ,hψ,rψ⟩ := Angles.face_chart hK hR hd hi (by have := hd i hi; omega)
    obtain ⟨w,hw⟩ := rψ.ge h
    refine Chapter10.boundary_not_round (bd (z := z)) (hw ▸ round_push hψ ?_)
    exact round_push (f := Subtype.val) isOpen_univ.isOpenEmbedding_subtypeVal
      (round_plane isOpen_univ (⟨w,trivial⟩ : (univ : Set ℂ)))
  have D := hK.2.1 i hi
  obtain ⟨y,hy,⟨u,rfl⟩⟩ := meet
  have le := flat hi hy
  refine ⟨le,?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp le with h0 | h1
  · obtain ⟨⟨x,hx⟩,-⟩ := definition_4_1_0 C D h0
    rw [hx] at hy ⊢
    rw [singleton_subset_iff,← (mem_singleton_iff.mp hy)]
    exact ⟨u,rfl⟩
  obtain ⟨e⟩ := D.1.1
  rw [h1] at e
  let l : Chapter02.Point 1 ≃L[ℝ] ℝ := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  let q : C.core i ≃ₜ ℝ := e.trans (Homeomorph.unitBall.symm.trans l.toHomeomorph)
  have conn : IsPreconnected (univ : Set (C.core i)) :=
    (q.symm.surjective.denseRange.preconnectedSpace q.symm.continuous).isPreconnected_univ
  let A : Set (C.core i) := Subtype.val ⁻¹' circleAt b j
  have cA : IsClosed A := (circle_closed b j).preimage continuous_subtype_val
  have oA : IsOpen A := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro ⟨x,hx⟩ ⟨v,ev⟩
    change b.rim (j,v) = x at ev
    let c : ℝ → X := fun t => b.rim (j,v*Circle.exp t)
    have cc : Continuous c := b.embedding.continuous.comp (continuous_const.prodMk
      (continuous_const.mul Circle.exp.continuous))
    have c0 : c 0 = x := by simp [c,ev]
    have away : IsClosed (⋃ l ∈ {l ∈ K | l ≠ i ∧ C.dim l ≤ 1}, closure (C.core l)) :=
      (hK.1.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure
    have out : c 0 ∉ ⋃ l ∈ {l ∈ K | l ≠ i ∧ C.dim l ≤ 1}, closure (C.core l) := by
      rw [c0]
      intro h
      obtain ⟨l,⟨hl,ne,dl⟩,m⟩ := mem_iUnion₂.mp h
      rcases (p062_l24 C (hK.2.1 l hl) x).mp m with m | ⟨f,hf,m⟩
      · exact disjoint_left.mp (hK.2.2.2 hl hi ne) m hx
      · have lt := ((hK.2.1 l hl).1.2.2.1 f hf).1
        exact disjoint_left.mp (hK.2.2.2 (hK.2.2.1 l hl hf) hi fun e => by rw [e] at lt; omega) m hx
    obtain ⟨ε,e0,hε⟩ := Metric.isOpen_iff.mp (away.isOpen_compl.preimage cc) 0 out
    have stay {t : ℝ} (ht : |t| < ε) : c t ∈ C.core i := by
      obtain ⟨l,⟨hl,m⟩,-⟩ := (p064_l16 C hK (c t)).mp (hR ▸ mem_univ _)
      by_contra n
      exact hε (show t ∈ ball 0 ε by rwa [mem_ball,Real.dist_eq,sub_zero])
        (mem_iUnion₂.mpr ⟨l,⟨hl,fun e => n (e ▸ m),flat hl m⟩,subset_closure m⟩)
    let δ := min ε 1
    have d0 : 0 < δ := lt_min e0 one_pos
    classical
    let ρ : ℝ → ℝ := fun t => if h : c t ∈ C.core i then q ⟨c t,h⟩ else 0
    have at' {t : ℝ} (ht : t ∈ ball (0:ℝ) δ) : ∃ h, ρ t = q ⟨c t,h⟩ := by
      rw [mem_ball,Real.dist_eq,sub_zero] at ht
      have h := stay (ht.trans_le (min_le_left _ _))
      exact ⟨h,dif_pos h⟩
    have cρ : ContinuousOn ρ (ball 0 δ) := by
      rw [continuousOn_iff_continuous_restrict]
      have : Continuous fun t : ball (0:ℝ) δ => q ⟨c t,(at' t.property).choose⟩ :=
        q.continuous.comp ((cc.comp continuous_subtype_val).subtype_mk _)
      exact this.congr fun t => (at' t.property).choose_spec.symm
    have iρ : InjOn ρ (ball 0 δ) := by
      intro s hs t ht e
      obtain ⟨m,es⟩ := at' hs
      obtain ⟨n,et⟩ := at' ht
      rw [es,et] at e
      have h : c s = c t := congrArg Subtype.val (q.injective e)
      have k {t : ℝ} (ht : t ∈ ball (0:ℝ) δ) : t ∈ Ioo (-1:ℝ) 1 := by
        rw [mem_ball,Real.dist_eq,sub_zero] at ht
        exact abs_lt.mp (ht.trans_le (min_le_right _ _))
      exact exp_near v (k hs) (k ht) (Prod.mk.inj (b.embedding.injective h)).2
    have op := (line_open cρ iρ isOpen_ball subset_rfl).preimage q.continuous
    refine Filter.mem_of_superset (op.mem_nhds ⟨0,mem_ball_self d0,?_⟩) ?_
    · obtain ⟨h,e⟩ := at' (mem_ball_self d0)
      rw [e]
      exact congrArg q (Subtype.ext c0)
    · rintro y ⟨t,ht,e⟩
      obtain ⟨h,e'⟩ := at' ht
      rw [e'] at e
      have := q.injective e
      exact ⟨v*Circle.exp t,congrArg Subtype.val this⟩
  have all := conn.subset_isClopen ⟨cA,oA⟩ ⟨⟨_,hy⟩,trivial,⟨u,rfl⟩⟩
  exact fun x hx => all (mem_univ ⟨x,hx⟩)

lemma circle_cells [T2Space X] (hK : CellComplex C K) (hR : Realization C K = univ)
    (hd : ∀ i ∈ K, C.dim i ≤ 2) (b : BoundaryParam X k) (j : Fin k) :
    circleAt b j = ⋃ i ∈ {i ∈ K | C.core i ⊆ circleAt b j}, C.core i := by
  refine Subset.antisymm (fun x hx => ?_) (iUnion₂_subset fun i hi => hi.2)
  obtain ⟨i,⟨hi,m⟩,-⟩ := (p064_l16 C hK x).mp (hR ▸ mem_univ x)
  exact mem_iUnion₂.mpr ⟨i,⟨hi,(cell_on_rim hK hR hd b hi ⟨x,m,hx⟩).2⟩,m⟩

/-- The open unit disc in the plane is the model open 2-cell. -/
def openDisc : {z : Chapter01.Disc | ‖z.val‖ < 1} ≃ₜ Chapter04.Disc 2 :=
  { toFun := fun z => ⟨Complex.orthonormalBasisOneI.repr z.val.val,by
      rw [mem_ball_zero_iff,LinearIsometryEquiv.norm_map]; exact z.property⟩
    invFun := fun p => ⟨⟨Complex.orthonormalBasisOneI.repr.symm p.val,by
      rw [mem_closedBall_zero_iff,LinearIsometryEquiv.norm_map]; exact (mem_ball_zero_iff.mp p.property).le⟩,by
      change ‖Complex.orthonormalBasisOneI.repr.symm p.val‖ < 1
      rw [LinearIsometryEquiv.norm_map]; exact mem_ball_zero_iff.mp p.property⟩
    left_inv := fun z => Subtype.ext (Subtype.ext (Complex.orthonormalBasisOneI.repr.symm_apply_apply _))
    right_inv := fun p => Subtype.ext (Complex.orthonormalBasisOneI.repr.apply_symm_apply _)
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact Complex.orthonormalBasisOneI.repr.continuous.comp
        (continuous_subtype_val.comp continuous_subtype_val)
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact Complex.orthonormalBasisOneI.repr.symm.continuous.comp continuous_subtype_val }

lemma closure_open_disc : closure {z : Chapter01.Disc | ‖z.val‖ < 1} = univ := by
  refine eq_univ_of_forall fun z => ?_
  have c : Continuous fun t : ℝ => (⟨((projIcc 0 1 zero_le_one t : ℝ) : ℂ)*z.val,by
      rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (projIcc 0 1 zero_le_one t).property.1]
      exact mul_le_one₀ (projIcc 0 1 zero_le_one t).property.2 (norm_nonneg _)
        (mem_closedBall_zero_iff.mp z.property)⟩ : Chapter01.Disc) :=
    Continuous.subtype_mk ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))).mul continuous_const) _
  have m : (1:ℝ) ∈ closure (Ico (0:ℝ) 1) := by
    rw [closure_Ico (zero_ne_one)]; exact right_mem_Icc.mpr zero_le_one
  have := map_mem_closure c m (t := {z : Chapter01.Disc | ‖z.val‖ < 1}) fun t ht => by
    change ‖((projIcc 0 1 zero_le_one t : ℝ) : ℂ)*z.val‖ < 1
    rw [projIcc_of_mem _ ⟨ht.1,ht.2.le⟩,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    exact mul_lt_one_of_nonneg_of_lt_one_left ht.1 ht.2 (mem_closedBall_zero_iff.mp z.property)
  convert this using 1
  refine Subtype.ext ?_
  change z.val = ((projIcc 0 1 zero_le_one (1:ℝ) : ℝ) : ℂ)*z.val
  rw [projIcc_right]; simp

lemma cap_data [T2Space X] (hK : CellComplex C K) (hR : Realization C K = univ)
    (hd : ∀ i ∈ K, C.dim i ≤ 2) (b : BoundaryParam X k) (j : Fin k) :
    CellData (cappedCells C K b) (.inr j) := by
  have hn := new_embedding b j
  refine ⟨⟨(hn.isEmbedding.homeomorphImage _).symm.trans openDisc⟩,
    (hK.1.subset fun _ h => h.1).image _,?_,?_⟩
  · rintro _ ⟨i,⟨hi,sub⟩,rfl⟩
    obtain ⟨x,hx⟩ := core_nonempty C (hK.2.1 i hi)
    refine ⟨Nat.lt_succ_of_le (cell_on_rim hK hR hd b hi ⟨x,hx,sub hx⟩).1,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨f,⟨hK.2.2.1 i hi hf,fun y hy => ?_⟩,rfl⟩
    have : y ∈ closure (C.core i) := (p062_l24 C (hK.2.1 i hi) y).mpr (.inr ⟨f,hf,hy⟩)
    exact closure_minimal sub (circle_closed b j) this
  · change closure (newPart b j '' {z | ‖z.val‖ < 1}) \ (newPart b j '' {z | ‖z.val‖ < 1}) =
      ⋃ i ∈ Sum.inl '' {i ∈ K | C.core i ⊆ circleAt b j}, (cappedCells C K b).core i
    have rhs : (⋃ i ∈ Sum.inl '' {i ∈ K | C.core i ⊆ circleAt b j}, (cappedCells C K b).core i) =
        oldPart b '' circleAt b j := by
      rw [biUnion_image]
      conv_rhs => rw [circle_cells hK hR hd b j,image_iUnion₂]
      rfl
    rw [rhs,closure_push hn,closure_open_disc,← image_sdiff hn.injective]
    ext y
    constructor
    · rintro ⟨z,⟨-,hz⟩,rfl⟩
      obtain ⟨u,rfl⟩ := rim_of ((mem_closedBall_zero_iff.mp z.property).antisymm (not_lt.mp hz))
      exact ⟨_,⟨u,rfl⟩,cap_join b j u⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      refine ⟨Chapter01.rim u,⟨trivial,?_⟩,(cap_join b j u).symm⟩
      change ¬ ‖(u : ℂ)‖ < 1
      rw [Circle.norm_coe]; exact lt_irrefl _

lemma old_data [T2Space X] (b : BoundaryParam X k) {i : I} (h : CellData C i) :
    CellData (cappedCells C K b) (.inl i) :=
  CellData.push (old_embedding b) (g := Sum.inl) h (fun _ => rfl) (fun _ => rfl) fun _ => rfl

/-- The old cells and the new discs form a cell complex. -/
lemma capped_complex [T2Space X] (hK : CellComplex C K) (hR : Realization C K = univ)
    (hd : ∀ i ∈ K, C.dim i ≤ 2) (b : BoundaryParam X k) :
    CellComplex (cappedCells C K b) (cappedSet K k) := by
  have dis : (cappedSet K k).Pairwise fun x y =>
      Disjoint ((cappedCells C K b).core x) ((cappedCells C K b).core y) := by
    have mix (i : I) (j : Fin k) :
        Disjoint ((cappedCells C K b).core (.inl i)) ((cappedCells C K b).core (.inr j)) := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x,-,rfl⟩ ⟨z,hz,e⟩
      obtain ⟨u,-,rfl⟩ := old_new b e.symm
      change ‖(u : ℂ)‖ < 1 at hz
      rw [Circle.norm_coe] at hz
      exact lt_irrefl _ hz
    rintro _ (⟨i,hi,rfl⟩ | ⟨i,rfl⟩) _ (⟨j,hj,rfl⟩ | ⟨j,rfl⟩) ne
    · exact (disjoint_image_iff (old_embedding b).injective).mpr
        (hK.2.2.2 hi hj fun e => ne (e ▸ rfl))
    · exact mix i j
    · exact (mix j i).symm
    · refine disjoint_left.mpr ?_
      rintro _ ⟨x,-,rfl⟩ ⟨z,-,e⟩
      exact ne (congrArg Sum.inr (new_new b e).1.symm)
  have closed : FaceClosed (cappedCells C K b) (cappedSet K k) := by
    rintro _ (⟨i,hi,rfl⟩ | ⟨j,rfl⟩) _ ⟨f,hf,rfl⟩
    · exact .inl ⟨f,hK.2.2.1 i hi hf,rfl⟩
    · exact .inl ⟨f,hf.1,rfl⟩
  have data : ∀ x ∈ cappedSet K k, CellData (cappedCells C K b) x := by
    rintro _ (⟨i,hi,rfl⟩ | ⟨j,rfl⟩)
    · exact old_data b (hK.2.1 i hi).1
    · exact cap_data hK hR hd b j
  exact ⟨(hK.1.image _).union (finite_range _),
    fun x hx => ⟨data x hx,fun y hy => data y (closed x hx hy),dis.mono (closed x hx)⟩,closed,dis⟩

lemma capped_fills (hK : CellComplex C K) (hR : Realization C K = univ)
    (b : BoundaryParam X k) :
    Realization (cappedCells C K b) (cappedSet K k) = univ := by
  have old (x : X) : oldPart b x ∈ Realization (cappedCells C K b) (cappedSet K k) := by
    obtain ⟨i,⟨hi,m⟩,-⟩ := (p064_l16 C hK x).mp (hR ▸ mem_univ x)
    exact mem_iUnion₂.mpr ⟨.inl i,.inl ⟨i,hi,rfl⟩,subset_closure ⟨x,m,rfl⟩⟩
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨x | ⟨j,z⟩,rfl⟩ := (cap_sewn b).quot.surjective y
  · exact old x
  · by_cases h : ‖z.val‖ < 1
    · exact mem_iUnion₂.mpr ⟨.inr j,.inr ⟨j,rfl⟩,subset_closure ⟨z,h,rfl⟩⟩
    · obtain ⟨u,rfl⟩ := rim_of ((mem_closedBall_zero_iff.mp z.property).antisymm (not_lt.mp h))
      have := old (b.rim (j,u))
      rw [cap_join] at this
      exact this

lemma capped_euler (hK : CellComplex C K) (b : BoundaryParam X k)
    (h : CellComplex (cappedCells C K b) (cappedSet K k)) :
    CellEuler (cappedCells C K b) (cappedSet K k) h = CellEuler C K hK+k := by
  classical
  have e : h.1.toFinset = hK.1.toFinset.disjSum (Finset.univ : Finset (Fin k)) := by
    ext (x | x) <;> simp [cappedSet]
  change alternating _ _ = alternating _ _+_
  rw [e]
  unfold alternating
  rw [Finset.sum_disjSum]
  simp [cappedCells]

/-- P. 108 (PDF 114). Filling the `k` boundary circles of a surface `S` with discs gives a surface
without boundary. Every cell structure on `S` extends to it with `k` new 2-cells, so its Euler
characteristic is `χ(S)+k`. -/
theorem p114_l08_topology [T2Space X] (hX : definition_4_6 1 X) (b : BoundaryParam X k)
    (hK : CellComplex C K) (hR : Realization C K = univ) (hd : ∀ i ∈ K, C.dim i ≤ 2) :
    Surface (definition_5_16 b) ∧
    ∃ h : CellComplex (cappedCells C K b) (cappedSet K k),
      Realization (cappedCells C K b) (cappedSet K k) = univ ∧
      CellEuler (cappedCells C K b) (cappedSet K k) h = CellEuler C K hK+k :=
  ⟨capped_surface hX b,capped_complex hK hR hd b,capped_fills hK hR b,capped_euler hK b _⟩

abbrev CappedSurfaceWithCells := @p114_l08_topology

/-- For a compact connected surface the count does not depend on the cells: whatever complexes fill
`S` and the surface with its holes patched, the second has `k` more. -/
theorem p114_l08_any [T2Space X] [CompactSpace X] [ConnectedSpace X] (hX : definition_4_6 1 X)
    (b : BoundaryParam X k) (hK : CellComplex C K) (hR : Realization C K = univ)
    (hd : HasDimension C K 2) {J : Type} {C' : Cells J (definition_5_16 b)} {K' : Set J}
    (hK' : CellComplex C' K') (hR' : Realization C' K' = univ) (hd' : HasDimension C' K' 2) :
    CellEuler C' K' hK' = CellEuler C K hK+k := by
  have le : ∀ i ∈ K, C.dim i ≤ 2 := fun i hi => hd.2 ⟨i,hi,rfl⟩
  have hL := capped_complex hK hR le b
  have fL := capped_fills hK hR b
  have s := cap_sewn b
  haveI : T2Space (definition_5_16 b) := s.hausdorff
  haveI : CompactSpace (definition_5_16 b) := Quotient.compactSpace
  haveI : ConnectedSpace (definition_5_16 b) := by
    obtain ⟨x⟩ : Nonempty X := inferInstance
    have old : IsPreconnected (range (oldPart b)) := isPreconnected_range (old_embedding b).continuous
    refine connectedSpace_iff_connectedComponent.mpr ⟨oldPart b x,eq_univ_of_forall fun y => ?_⟩
    have mem (x') : oldPart b x' ∈ connectedComponent (oldPart b x) :=
      old.subset_connectedComponent ⟨x,rfl⟩ ⟨x',rfl⟩
    obtain ⟨x' | ⟨j,z⟩,rfl⟩ := s.quot.surjective y
    · exact mem x'
    · have new : IsPreconnected (range (newPart b j)) :=
        haveI : PreconnectedSpace Chapter01.Disc :=
          isPreconnected_iff_preconnectedSpace.mp (convex_closedBall _ _).isPreconnected
        isPreconnected_range (new_embedding b j).continuous
      have e := mem (b.rim (j,1))
      rw [cap_join] at e
      rw [connectedComponent_eq e]
      exact new.subset_connectedComponent ⟨_,rfl⟩ ⟨z,rfl⟩
  have dL : HasDimension (cappedCells C K b) (cappedSet K k) 2 := by
    obtain ⟨i,hi,e⟩ := hd.1
    refine ⟨⟨.inl i,.inl ⟨i,hi,rfl⟩,e⟩,?_⟩
    rintro _ ⟨_,⟨i,hi,rfl⟩ | ⟨j,rfl⟩,rfl⟩
    · exact le i hi
    · exact le_rfl
  let f : definition_5_16 b ≃ₜ Realization C' K' := ((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr hR'.symm))
  let g : definition_5_16 b ≃ₜ Realization (cappedCells C K b) (cappedSet K k) :=
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr fL.symm))
  haveI := g.compactSpace
  haveI := g.symm.isEmbedding.t2Space
  haveI := g.surjective.connectedSpace g.continuous
  have surf : definition_4_6 1 (Realization (cappedCells C K b) (cappedSet K k)) := fun y =>
    .inl ((Surface.pull g.symm (capped_surface hX b)).2 y)
  rw [← theorem_5_13 hL hK' dL hd' surf (g.symm.trans f),capped_euler hK b hL]

end Cap
end
end Kinsey.TopologyOfSurfaces.Chapter05
