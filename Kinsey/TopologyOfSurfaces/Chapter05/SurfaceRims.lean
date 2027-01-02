import Kinsey.TopologyOfSurfaces.Chapter04.FreeSides
import Kinsey.TopologyOfSurfaces.Chapter04.Latitude
import Kinsey.TopologyOfSurfaces.Chapter05.BandOrientation
import Kinsey.TopologyOfSurfaces.Chapter05.CappedCells
import Kinsey.TopologyOfSurfaces.Chapter05.ClosedCurves
import Kinsey.TopologyOfSurfaces.Chapter05.DiscFamilies
import Kinsey.TopologyOfSurfaces.Chapter05.SameDiagram

/-!
Compact connected surfaces with boundary. Filling the boundary circles gives a closed surface, so
the classification of closed surfaces and the free choice of the removed discs classify them all.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter05
open Chapter03 Chapter04 Chapter04.Words Chapter04.FreeSides Set Topology Function Metric
noncomputable section

variable {X : Type} [TopologicalSpace X]

lemma capped_space [T2Space X] [CompactSpace X] [ConnectedSpace X] {k : ℕ} (b : BoundaryParam X k) :
    CompactSpace (definition_5_16 b) ∧ ConnectedSpace (definition_5_16 b) := by
  have s := cap_sewn b
  refine ⟨Quotient.compactSpace,?_⟩
  haveI : T2Space (definition_5_16 b) := s.hausdorff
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

/-- A surface with boundary is its associated surface with the added open discs removed. -/
theorem uncap [T2Space X] {k : ℕ} (b : BoundaryParam X k) : Holed X (definition_5_16 b) k := by
  have s := cap_sewn b
  have off {x : X} {j : Fin k} {z : Chapter01.Disc} (hz : ‖z.val‖ < 1) : oldPart b x ≠ newPart b j z := by
    intro e
    obtain ⟨u,-,rfl⟩ := old_new b e
    exact hz.ne (Circle.norm_coe u)
  have opened (j : Fin k) : IsOpen (newPart b j '' {z | ‖z.val‖ < 1}) := by
    rw [← s.quot.isOpen_preimage]
    have : (fun y => (Quotient.mk _ y : definition_5_16 b)) ⁻¹' (newPart b j '' {z | ‖z.val‖ < 1}) =
        Sum.inr '' ({j} ×ˢ {z : Chapter01.Disc | ‖z.val‖ < 1}) := by
      ext y
      rcases y with x | ⟨i,w⟩
      · refine ⟨?_,?_⟩
        · rintro ⟨z,hz,e⟩; exact absurd e.symm (off hz)
        · rintro ⟨_,_,e⟩; exact absurd e Sum.inr_ne_inl
      · refine ⟨?_,?_⟩
        · rintro ⟨z,hz,e⟩
          obtain ⟨rfl,rfl⟩ := new_new b e
          exact ⟨(_,_),⟨mem_singleton _,hz⟩,rfl⟩
        · rintro ⟨⟨i',w'⟩,⟨e,hw⟩,h⟩
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr_injective h)
          obtain rfl : i' = j := e
          exact ⟨w',hw,rfl⟩
    rw [this]
    exact isOpenMap_inr _ ((isOpen_discrete _).prod
      (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const))
  refine ⟨fun j => ⟨newPart b j,(new_embedding b j).isEmbedding,opened j⟩,fun i j ij => ?_,
    ⟨(old_embedding b).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr ?_)⟩⟩
  · refine disjoint_left.mpr ?_
    rintro _ ⟨y,rfl⟩ ⟨z,e⟩
    exact ij (new_new b e).1.symm
  · refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x,rfl⟩ h
      obtain ⟨j,z,hz,e⟩ := mem_iUnion.mp h
      exact off hz e.symm
    · obtain ⟨x | ⟨j,z⟩,rfl⟩ := s.quot.surjective y
      · exact ⟨x,rfl⟩
      · by_cases hz : ‖z.val‖ < 1
        · exact (hy (mem_iUnion.mpr ⟨j,z,hz,rfl⟩)).elim
        · obtain ⟨u,rfl⟩ := rim_of ((mem_closedBall_zero_iff.mp z.property).antisymm (not_lt.mp hz))
          exact ⟨b.rim (j,u),cap_join b j u⟩

/-- Every compact connected surface, with or without boundary, has a diagram. -/
theorem surface_diagram [T2Space X] [CompactSpace X] [ConnectedSpace X] (h : definition_4_6 1 X)
    {k : ℕ} (b : BoundaryParam X k) : ∃ a : Normal, a.holes = k ∧ HasDiagram X a := by
  obtain ⟨_,_⟩ := capped_space b
  obtain ⟨a,_,⟨e⟩⟩ := surface_normal (capped_surface h b)
  exact ⟨{a with holes := k},rfl,(uncap b).congr e,⟨b⟩⟩

/-- A nonempty compact connected surface with boundary is a sphere, a sum of tori or a sum of
projective planes with the interiors of finitely many separate closed discs removed.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem theorem_4_17_corrected [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (h : definition_4_6 1 X) : Perforated X := by
  obtain ⟨k,⟨b⟩⟩ := rims_exist h
  obtain ⟨_,_⟩ := capped_space b
  have s := capped_surface h b
  obtain ⟨p,dis,e⟩ := uncap b
  exact ⟨definition_5_16 b,inferInstance,k,p,s,inferInstance,inferInstance,
    theorem_4_14_corrected s,dis,e⟩
abbrev BorderedSurfacesAreStandard := @theorem_4_17_corrected

/-- The empty surface is no standard surface with discs removed: the rim of a removed disc, or any
point if none is removed, stays. -/
theorem theorem_4_17_counterexample : ¬ boundaryClassificationGoal := by
  intro all
  letI : TopologicalSpace Empty := ⊥
  obtain ⟨Y,t,n,p,_,_,conn,_,dis,⟨e⟩⟩ :=
    all Empty inferInstance (fun x => nomatch x) inferInstance inferInstance
  letI := t
  have full (y : Y) : y ∈ ⋃ i, (p i).core := by
    by_contra h
    exact (e.symm ⟨y,h⟩).elim
  obtain ⟨y⟩ : Nonempty Y := conn.toNonempty
  obtain ⟨i,-⟩ := mem_iUnion.mp (full y)
  obtain ⟨j,z,hz,h⟩ := mem_iUnion.mp (full ((p i).map (Chapter01.rim 1)))
  obtain rfl : i = j := by
    by_contra n
    exact disjoint_left.mp (dis n) ⟨_,rfl⟩ ⟨z,h⟩
  rw [(p i).embedding.injective h] at hz
  exact lt_irrefl (1:ℝ) (by simp [Chapter01.rim] at hz)
abbrev EmptySpaceObstructsLiteralBoundaryClassification := theorem_4_17_counterexample

/-- Surfaces with the same diagram are homeomorphic, whichever discs were removed. -/
theorem same_diagram [ConnectedSpace X] {Y : Type} [TopologicalSpace Y] {a : Normal}
    (ha : HasDiagram X a) (hb : HasDiagram Y a) : Nonempty (X ≃ₜ Y) := by
  haveI := ha.1.connected
  exact holed_unique (word_surface a) ha.1 hb.1

/-- A surface with holes contains a Möbius band exactly when its diagram has crosscaps. -/
theorem holed_twisted [CompactSpace X] [ConnectedSpace X] {a : Normal} (h : HasDiagram X a) :
    ContainsMobiusBand X ↔ a.twisted = true := by
  haveI := h.1.connected
  have hY := word_surface a
  letI := hY.1
  have whole : ContainsMobiusBand (Pasted [a.word]) ↔ a.twisted = true :=
    band_twisted (a := {a with holes := 0}) hY rfl (Homeomorph.refl _)
  rw [← whole]
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨p,_,⟨g⟩⟩ := h.1
    exact ⟨_,IsEmbedding.subtypeVal.comp (g.isEmbedding.comp hf)⟩
  · rintro ⟨f,hf⟩
    haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
    have ne : (range f)ᶜ.Nonempty := by
      by_contra n
      have r : range f = univ := compl_empty_iff.mp (not_nonempty_iff_eq_empty.mp n)
      let e : MobiusBand ≃ₜ Pasted [a.word] :=
        hf.toHomeomorph.trans ((Homeomorph.setCongr r).trans (Homeomorph.Set.univ _))
      exact figure_4_20_band.2.1 (hY.pull e)
    obtain ⟨q,dis,sub⟩ := discs_in hY (isCompact_range hf.continuous).isClosed.isOpen_compl ne a.holes
    obtain ⟨e⟩ := holed_unique hY h.1 ⟨q,dis,⟨Homeomorph.refl _⟩⟩
    have off (x) : f x ∈ (⋃ i, (q i).core)ᶜ := fun k => by
      obtain ⟨i,z,_,hz⟩ := mem_iUnion.mp k
      exact sub i ⟨z,hz⟩ ⟨x,rfl⟩
    exact ⟨_,e.symm.isEmbedding.comp (hf.codRestrict _ off)⟩

/-- The characteristic of any finite complex filling a surface with holes. -/
theorem holed_chi [T2Space X] [CompactSpace X] [ConnectedSpace X] (hX : definition_4_6 1 X)
    {a : Normal} (h : HasDiagram X a) {I : Type} {C : Cells I X} {K : Set I} (hK : CellComplex C K)
    (hR : Realization C K = univ) (hd : HasDimension C K 2) : CellEuler C K hK = a.chi := by
  obtain ⟨b⟩ := h.2
  have le : ∀ i ∈ K, C.dim i ≤ 2 := fun i hi => hd.2 ⟨i,hi,rfl⟩
  obtain ⟨s,hL,fL,eL⟩ := p114_l08_topology hX b hK hR le
  obtain ⟨_,_⟩ := capped_space b
  obtain ⟨e⟩ := capping_restores (word_surface a) h.1 b
  have dL : HasDimension (cappedCells C K b) (cappedSet K a.holes) 2 := by
    obtain ⟨i,hi,e⟩ := hd.1
    refine ⟨⟨.inl i,.inl ⟨i,hi,rfl⟩,e⟩,?_⟩
    rintro _ ⟨_,⟨i,hi,rfl⟩ | ⟨j,rfl⟩,rfl⟩
    · exact le i hi
    · exact le_rfl
  have c := cells_chi (a := {a with holes := 0}) s rfl e hL dL
    ((Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr fL.symm))
  rw [eL] at c
  simp only [Normal.chi] at c ⊢
  push_cast at c
  linarith

/-- The same for a complex whose realization is only homeomorphic to the surface. -/
theorem holed_euler [T2Space X] [CompactSpace X] [ConnectedSpace X] (hX : definition_4_6 1 X)
    {a : Normal} (h : HasDiagram X a) {I Z : Type} [TopologicalSpace Z] {C : Cells I Z} {K : Set I}
    (hK : CellComplex C K) (hd : HasDimension C K 2) (f : X ≃ₜ Realization C K) :
    CellEuler C K hK = a.chi := by
  have hR := boundary_transport f hX
  haveI : CompactSpace (Realization C K) := f.compactSpace
  haveI : T2Space (Realization C K) := f.symm.isEmbedding.t2Space
  haveI : ConnectedSpace (Realization C K) := f.surjective.connectedSpace f.continuous
  obtain ⟨k,⟨b⟩⟩ := rims_exist hR
  obtain ⟨a',_,h'⟩ := surface_diagram hR b
  obtain rfl := diagram_unique f h h'
  exact holed_chi hR h' (complex_inside hK) whole_inside hd

/-- Theorem 5.17. Two nonempty compact connected surfaces with boundary are homeomorphic exactly
when they have equally many boundary circles, the same Euler characteristic, and both or neither
contain a Möbius band. By `rims_exist` the boundary always is finitely many circles.
-- Nonempty (in `ConnectedSpace`): added because of Errata Kinsey-002. -/
theorem theorem_5_17_corrected {Y : Type} [TopologicalSpace Y] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    (hX : definition_4_6 1 X) (hY : definition_4_6 1 Y) {k l : ℕ} (b : BoundaryParam X k)
    (c : BoundaryParam Y l) {I J V W : Type} [TopologicalSpace V] [TopologicalSpace W]
    {C : Cells I V} {K : Set I} (hK : CellComplex C K) (dK : HasDimension C K 2)
    (f : X ≃ₜ Realization C K)
    {D : Cells J W} {L : Set J} (hL : CellComplex D L) (dL : HasDimension D L 2)
    (g : Y ≃ₜ Realization D L) :
    Nonempty (X ≃ₜ Y) ↔ k = l ∧ (ContainsMobiusBand X ↔ ContainsMobiusBand Y) ∧
      CellEuler C K hK = CellEuler D L hL := by
  obtain ⟨a,rfl,ha⟩ := surface_diagram hX b
  obtain ⟨a',rfl,ha'⟩ := surface_diagram hY c
  have same : Nonempty (X ≃ₜ Y) ↔ a = a' :=
    ⟨fun ⟨e⟩ => diagram_unique e ha ha',fun e => same_diagram ha (e ▸ ha')⟩
  rw [same,theorem_5_17_normal,holed_twisted ha,holed_twisted ha',holed_euler hX ha hK dK f,
    holed_euler hY ha' hL dL g,Bool.eq_iff_iff]
abbrev BorderedSurfaceClassification := @theorem_5_17_corrected

/-- A closed surface is its own diagram. -/
lemma closed_diagram (h : Surface X) {t : Bool} {g : ℕ} (p)
    (e : X ≃ₜ Pasted [(⟨t,g,0,p⟩ : Normal).word]) : HasDiagram X ⟨t,g,0,p⟩ := by
  refine ⟨⟨fun i => i.elim0,fun i => i.elim0,⟨e.trans ((Homeomorph.Set.univ _).symm.trans
    (Homeomorph.setCongr ?_))⟩⟩,⟨⟨fun z => z.1.elim0,⟨⟨?_⟩,fun z => z.1.elim0⟩,?_⟩⟩⟩
  · exact ((congrArg compl (iUnion_of_empty _)).trans compl_empty).symm
  · haveI : IsEmpty (Fin 0 × Circle) := ⟨fun z => z.1.elim0⟩
    exact Subsingleton.elim _ _
  · haveI : IsEmpty (Fin 0 × Circle) := ⟨fun z => z.1.elim0⟩
    refine (range_eq_empty _).trans (eq_empty_of_forall_notMem fun x hx => ?_).symm
    exact Chapter10.boundary_not_round hx (h.2 x)

lemma band_diagram : HasDiagram MobiusBand ⟨true,1,1,by simp⟩ := by
  haveI : CompactSpace MobiusBand := band_surj.compactSpace band_cont
  obtain ⟨p,⟨e⟩⟩ := exercise_4_20_band
  obtain ⟨g⟩ := plane_named 1 (by simp)
  have hole : Holed MobiusBand ProjectivePlane 1 :=
    ⟨fun _ => p,fun i j ij => absurd (Subsingleton.elim i j) ij,
      ⟨e.trans (Homeomorph.setCongr (congrArg compl (iUnion_const p.core).symm))⟩⟩
  have cont : Continuous fun z : Fin 1 × Circle => freeEdge z.2 :=
    p072_l15.1.continuous.comp continuous_snd
  refine ⟨hole.congr g.symm,⟨⟨fun z => freeEdge z.2,(cont.isClosedEmbedding ?_).isEmbedding,?_⟩⟩⟩
  · exact fun z w h => Prod.ext (Subsingleton.elim _ _) (p072_l15.1.injective h)
  · rw [figure_4_20_band.2.2]
    exact Subset.antisymm (fun _ ⟨z,e⟩ => ⟨z.2,e⟩) fun _ ⟨u,e⟩ => ⟨(0,u),e⟩

/-- A polar cap of the globe, as a closed disc. -/
lemma cap_disc (s : ℝ) (hs : s^2 = 1) : ∃ p : Patch Chapter01.Globe,
    p.core = {x | 1/2 < s*x.val.2} ∧ range p.map ⊆ {x | 0 < s*x.val.2} := by
  have low (z : Chapter01.Disc) : 1/4 ≤ 1-3/4*Complex.normSq z.val := by
    have := mem_closedBall_zero_iff.mp z.property
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z.val]
  have c2 : (√(3/4):ℝ)*√(3/4) = 3/4 := Real.mul_self_sqrt (by norm_num)
  have cn : ((√(3/4):ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  let f (z : Chapter01.Disc) : Chapter01.Globe :=
    ⟨(((√(3/4):ℝ):ℂ)*z.val,s*√(1-3/4*Complex.normSq z.val)),by
      change Complex.normSq _+(s*√(1-3/4*Complex.normSq z.val))^2 = 1
      rw [Complex.normSq_mul,Complex.normSq_ofReal,c2,mul_pow,hs,
        Real.sq_sqrt (by linarith [low z])]
      ring⟩
  have height (z) : s*(f z).val.2 = √(1-3/4*Complex.normSq z.val) := by
    change s*(s*_) = _
    rw [← mul_assoc,← sq,hs,one_mul]
  have cf : Continuous f := by
    refine Continuous.subtype_mk (.prodMk (by fun_prop) (continuous_const.mul
      (continuous_const.sub (continuous_const.mul
        (Complex.continuous_normSq.comp continuous_subtype_val))).sqrt)) _
  have inj : Injective f := fun z w e => Subtype.ext
    (mul_left_cancel₀ cn (congrArg (fun x : Chapter01.Globe => x.val.1) e))
  have core : f '' {z | ‖z.val‖ < 1} = {x | 1/2 < s*x.val.2} := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      change 1/2 < s*(f z).val.2
      rw [height]
      refine Real.lt_sqrt_of_sq_lt ?_
      have : ‖z.val‖ < 1 := hz
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg z.val]
    · intro hx
      have hx : 1/2 < s*x.val.2 := hx
      have unit : Complex.normSq x.val.1+x.val.2^2 = 1 := x.property
      have sq : (s*x.val.2)^2 = x.val.2^2 := by rw [mul_pow,hs,one_mul]
      have n : Complex.normSq (x.val.1/((√(3/4):ℝ):ℂ)) = (1-x.val.2^2)/(3/4) := by
        rw [Complex.normSq_div,Complex.normSq_ofReal,c2]
        congr 1
        linarith
      have small : ‖x.val.1/((√(3/4):ℝ):ℂ)‖ < 1 := by
        rw [← sq_lt_one_iff₀ (norm_nonneg _),← Complex.normSq_eq_norm_sq,n,
          div_lt_one (by norm_num)]
        nlinarith
      refine ⟨⟨_,mem_closedBall_zero_iff.mpr small.le⟩,small,Subtype.ext (Prod.ext ?_ ?_)⟩
      · exact mul_div_cancel₀ _ cn
      · change s*√(1-3/4*Complex.normSq (x.val.1/((√(3/4):ℝ):ℂ))) = x.val.2
        rw [n,show 1-3/4*((1-x.val.2^2)/(3/4)) = (s*x.val.2)^2 by rw [sq]; ring,
          Real.sqrt_sq (by linarith),← mul_assoc,← pow_two,hs,one_mul]
  refine ⟨⟨f,(cf.isClosedEmbedding inj).isEmbedding,?_⟩,core,?_⟩
  · rw [core]
    exact isOpen_lt continuous_const (by fun_prop)
  · rintro _ ⟨z,rfl⟩
    change 0 < s*(f z).val.2
    rw [height]
    exact Real.sqrt_pos.mpr (by linarith [low z])

lemma cylinder_diagram : HasDiagram Cylinder ⟨false,0,2,by simp⟩ := by
  obtain ⟨p,cp,rp⟩ := cap_disc 1 (by norm_num)
  obtain ⟨q,cq,rq⟩ := cap_disc (-1) (by norm_num)
  have apart : Disjoint (range p.map) (range q.map) := by
    refine disjoint_left.mpr fun x a b => ?_
    have a : 0 < 1*x.val.2 := rp a
    have b : 0 < -1*x.val.2 := rq b
    linarith
  have cont : Continuous zone := by
    have tall : Continuous (fun p : Cylinder => p.2.val - 1/2) := by fun_prop
    have wide : Continuous (fun p : Cylinder => latitude (p.2.val - 1/2)) :=
      (continuous_const.sub (tall.pow 2)).sqrt
    exact (((Complex.continuous_ofReal.comp wide).mul
      (continuous_subtype_val.comp continuous_fst)).prodMk tall).subtype_mk _
  have fill : range zone = (⋃ i, (![p,q] i).core)ᶜ := by
    ext x
    have mem : x ∈ (⋃ i, (![p,q] i).core)ᶜ ↔ x.val.2 ≤ 1/2 ∧ -(1/2) ≤ x.val.2 := by
      rw [mem_compl_iff,mem_iUnion,Fin.exists_fin_two]
      change ¬ (x ∈ p.core ∨ x ∈ q.core) ↔ _
      rw [cp,cq]
      simp only [mem_setOf_eq,not_or,not_lt]
      constructor <;> rintro ⟨a,b⟩ <;> constructor <;> linarith
    rw [mem]
    constructor
    · rintro ⟨⟨u,t⟩,rfl⟩
      change t.val-1/2 ≤ 1/2 ∧ -(1/2) ≤ t.val-1/2
      constructor <;> linarith [t.property.1,t.property.2]
    · intro hx
      let t : unitInterval := ⟨x.val.2+1/2,by constructor <;> linarith [hx.1,hx.2]⟩
      have lift : t.val-1/2 = x.val.2 := by dsimp [t]; ring
      refine ⟨(Circle.exp x.val.1.arg,t),Subtype.ext (Prod.ext ?_ lift)⟩
      have hn : latitude (t.val-1/2) = ‖x.val.1‖ := by
        have h : Complex.normSq x.val.1+x.val.2^2 = 1 := x.property
        unfold latitude
        rw [lift,show 1-x.val.2^2 = Complex.normSq x.val.1 by linarith,Complex.normSq_eq_norm_sq,
          Real.sqrt_sq (norm_nonneg _)]
      change ((latitude (t.val-1/2) : ℝ) : ℂ)*(Circle.exp x.val.1.arg : ℂ) = _
      rw [hn]
      exact Complex.norm_mul_exp_arg_mul_I _
  obtain ⟨g⟩ := sphere_named 2 (by simp)
  have hole : Holed Cylinder Chapter01.Globe 2 := by
    refine ⟨![p,q],?_,⟨(cont.isClosedEmbedding zone_inj).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr fill)⟩⟩
    intro i j ij
    fin_cases i <;> fin_cases j
    exacts [absurd rfl ij,apart,apart.symm,absurd rfl ij]
  have ends : Injective (![0,1] : Fin 2 → unitInterval) := by
    intro i j h
    fin_cases i <;> fin_cases j
    exacts [rfl,absurd h zero_ne_one,absurd h.symm zero_ne_one,rfl]
  have rc : Continuous fun z : Fin 2 × Circle => ((z.2,![0,1] z.1) : Cylinder) :=
    continuous_snd.prodMk (continuous_of_discreteTopology.comp continuous_fst)
  refine ⟨hole.congr g.symm,⟨⟨_,(rc.isClosedEmbedding ?_).isEmbedding,?_⟩⟩⟩
  · exact fun z w h => Prod.ext (ends (congrArg Prod.snd h)) (congrArg Prod.fst h)
  · rw [figure_4_20_cylinder.2.2]
    ext ⟨z,t⟩
    constructor
    · rintro ⟨⟨i,u⟩,h⟩
      obtain ⟨s,hs⟩ := loop_surj z
      refine ⟨(s,t),?_,Prod.ext hs rfl⟩
      have h : ![0,1] i = t := congrArg Prod.snd h
      subst h
      fin_cases i
      exacts [.inl rfl,.inr rfl]
    · rintro ⟨⟨s,r⟩,hr,h⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have hr : r = 0 ∨ r = 1 := hr
      rcases hr with rfl | rfl
      exacts [⟨(0,_),rfl⟩,⟨(1,_),rfl⟩]

/-- The empty surface and the torus have no boundary circles, characteristic zero and no Möbius
band, but are not homeomorphic. -/
theorem theorem_5_17_counterexample : ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [CompactSpace X] [PreconnectedSpace X] [T2Space Y] [CompactSpace Y]
    [PreconnectedSpace Y], definition_4_6 1 X → definition_4_6 1 Y → ∀ (k l : ℕ)
    (_ : BoundaryParam X k) (_ : BoundaryParam Y l) (m n m' n' : ℕ)
    (S : Triangulation (Fin m) (Fin n) X) (T : Triangulation (Fin m') (Fin n') Y),
    Nonempty (X ≃ₜ Y) ↔ k = l ∧ (ContainsMobiusBand X ↔ ContainsMobiusBand Y) ∧
      meshEuler S.labels = meshEuler T.labels := by
  intro all
  letI : TopologicalSpace Empty := ⊥
  have hs : Surface Empty := ⟨inferInstance,fun x => nomatch x⟩
  have := p071_l27.1
  obtain ⟨t,_,_⟩ := torus_normal
  obtain ⟨b⟩ := (closed_diagram p071_l27 _ t).2
  have e : BoundaryParam Empty 0 := ⟨fun z => z.1.elim0,
    haveI : IsEmpty (Fin 0 × Circle) := ⟨fun z => z.1.elim0⟩
    ⟨⟨Subsingleton.elim _ _⟩,fun z => z.1.elim0⟩,eq_of_subset_of_subset (fun x => nomatch x) fun x => nomatch x⟩
  obtain ⟨m,n,⟨S⟩⟩ := p083_l04 hs
  obtain ⟨m',n',⟨T⟩⟩ := p083_l04 p071_l27
  have count : meshEuler T.labels = 0 := by
    rw [triangulated_chi T (closed_incidence T p071_l27) rfl t]
    simp [Normal.chi]
  obtain ⟨u⟩ := (all Empty Torus (fun x => nomatch x) (fun x => .inl (p071_l27.2 x)) 0 0 e b
    m n m' n' S T).mpr
    ⟨rfl,iff_of_false empty_band torus_bandless,by rw [empty_count S,count]⟩
  exact (u.symm (Classical.arbitrary _)).elim
abbrev EmptySurfaceSharesBorderedInvariants := theorem_5_17_counterexample

/-- The list of Exercise 5.17 for a nonempty surface. -/
theorem flat_surfaces [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hX : definition_4_6 1 X) {I Z : Type} [TopologicalSpace Z] {C : Cells I Z} {K : Set I}
    (hK : CellComplex C K) (hd : HasDimension C K 2) (f : X ≃ₜ Realization C K) :
    CellEuler C K hK = 0 ↔ Nonempty (X ≃ₜ Torus) ∨ Nonempty (X ≃ₜ Cylinder) ∨
      Nonempty (X ≃ₜ MobiusBand) ∨ Nonempty (X ≃ₜ KleinBottle) := by
  obtain ⟨k,⟨b⟩⟩ := rims_exist hX
  obtain ⟨a,_,ha⟩ := surface_diagram hX b
  obtain ⟨t,-⟩ := torus_normal
  obtain ⟨w⟩ := klein_named 0 (by simp)
  have dt := closed_diagram p071_l27 _ t
  have dk := closed_diagram ((word_surface _).pull w.symm) _ w.symm
  have names (c : Normal) {Y : Type} [TopologicalSpace Y] (hc : HasDiagram Y c) :
      Nonempty (X ≃ₜ Y) ↔ a = c :=
    ⟨fun ⟨e⟩ => diagram_unique e ha hc,fun e => same_diagram (e ▸ ha) hc⟩
  rw [holed_euler hX ha hK hd f,names _ dt,names _ cylinder_diagram,names _ band_diagram,
    names _ dk,exercise_5_17_normal]
  rcases a with ⟨t,g,h,p⟩
  simp [Normal.mk.injEq]

/-- Exercise 5.17. A compact connected surface, with or without boundary, has Euler characteristic
zero exactly when it is a torus, a cylinder, a Möbius band or a Klein bottle, or empty. The empty
surface is connected by Definition 3.14, and its complex has no cells (Errata Kinsey-002). -/
theorem exercise_5_17 [T2Space X] [CompactSpace X] [PreconnectedSpace X]
    (hX : definition_4_6 1 X) {I Z : Type} [TopologicalSpace Z] {C : Cells I Z} {K : Set I}
    (hK : CellComplex C K) (hd : K.Nonempty → HasDimension C K 2) (f : X ≃ₜ Realization C K) :
    CellEuler C K hK = 0 ↔ IsEmpty X ∨ Nonempty (X ≃ₜ Torus) ∨ Nonempty (X ≃ₜ Cylinder) ∨
      Nonempty (X ≃ₜ MobiusBand) ∨ Nonempty (X ≃ₜ KleinBottle) := by
  rcases isEmpty_or_nonempty X with no | _
  · refine iff_of_true ?_ (.inl no)
    have : K = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
      obtain ⟨x,hx⟩ := core_nonempty C (hK.2.1 i hi)
      exact isEmptyElim (f.symm ⟨x,core_inside hi hx⟩)
    subst this
    simp [CellEuler,definition_5_9,alternating]
  · haveI : ConnectedSpace X := ⟨inferInstance⟩
    have ne : K.Nonempty := by
      obtain ⟨i,hi,-⟩ := mem_iUnion₂.mp (f (Classical.arbitrary X)).2
      exact ⟨i,hi⟩
    rw [flat_surfaces hX hK (hd ne) f]
    exact (or_iff_right (not_isEmpty_iff.mpr inferInstance)).symm
abbrev SurfacesOfCharacteristicZero := @exercise_5_17

end
end Kinsey.TopologyOfSurfaces.Chapter05
