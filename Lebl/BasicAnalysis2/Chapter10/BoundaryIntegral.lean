import Lebl.BasicAnalysis2.Chapter10.Side
import Lebl.BasicAnalysis2.Chapter10.GraphBoundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.GreenConsequences
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Orientation

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set Complex Filter Metric Bornology MeasureTheory
open Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open scoped Real Topology Classical
open Chapter08 hiding I
variable {s : Set Plane} {n : ℕ} {γ : ℝ → ℂ} {a b : ℝ}

namespace Contours

def curve (loop : Loop) : Track univ :=
  ⟨loop.a,loop.b,loop.complexPath,loop.complexSimple.1.1,fun _ _ => trivial⟩

def drawn (loop : Loop) := planeChart '' loop.trace

lemma image (loop : Loop) : loop.complexPath '' Icc loop.a loop.b = drawn loop := by
  rw [drawn,Loop.trace,image_image]; rfl

lemma characterized (loop : SimpleLoop γ a b) {z : ℂ} (off : z ∉ γ '' Icc a b) :
    Winding (loopChain loop) z ≠ 0 ↔ IsBounded (connectedComponentIn (γ '' Icc a b)ᶜ z) := by
  obtain ⟨inner,outer,⟨_,bounded⟩,⟨_,unbounded⟩,_,split,unit,zero⟩ := theorem_4_7_3 loop
  have here := mem_connectedComponentIn (show z ∈ (γ '' Icc a b)ᶜ from off)
  rcases split _ off with inside | outside
  · have index := unit.imp (fun h => h _ (inside.subset here)) (fun h => h _ (inside.subset here))
    rw [inside]
    exact iff_of_true (index.elim (fun h => h.symm ▸ one_ne_zero)
      (fun h => h.symm ▸ neg_ne_zero.mpr one_ne_zero)) bounded
  rw [zero _ (outside.subset here),outside]
  simp [unbounded]

lemma signedIndex {w : ℤ × Track univ} {S D U : Set ℂ} (choice : OrientedLoop U S w D)
    {z : ℂ} (off : z ∉ S) :
    Winding [w] z ≠ 0 ↔ IsBounded (connectedComponentIn Sᶜ z) := by
  have same : w.2.curve '' Icc w.2.start w.2.stop = S := choice.traceEq
  have h := characterized choice.simple (z := z) (by rwa [same])
  rw [same] at h
  have e : Winding [w] z = (w.1 : ℂ) * Winding (loopChain choice.simple) z := by
    simp [Winding,definition_4_1_1,loopChain,Along,p058_l90,Track.run]; ring
  rw [e,← h]
  rcases choice.once with first|second <;> simp [*]

lemma compare (domain : PiecewiseDomain s) (paths : Fin n → Loop)
    (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (i : Fin n)
    (positive : PositiveLoop s (paths i)) {term : ℤ × Track univ} {D : Set ℂ}
    (choice : OrientedLoop (planeChart '' s) (drawn (paths i)) term D)
    {z : ℂ} (off : z ∉ drawn (paths i)) :
    Winding (loopChain (paths i).complexSimple) z = Winding [term] z := by
  obtain ⟨x,hx⟩ := domain.2.1.nonempty
  have misses : x ∉ (paths i).trace := fun hit =>
    (boundary.symm.subset (mem_iUnion.mpr ⟨i,hit⟩)).2 (domain.2.2.1.interior_eq.symm ▸ hx)
  have drawnOff : z ∉ (paths i).complexPath '' Icc (paths i).a (paths i).b := by rwa [image]
  have level := characterized (paths i).complexSimple drawnOff
  rw [image] at level
  by_cases bounded : IsBounded (connectedComponentIn (drawn (paths i))ᶜ z)
  · have nonzero := (signedIndex choice off).mpr bounded
    have inside : Encloses (paths i) (planeChart.symm z) := by
      refine ⟨fun hit => off ⟨_,hit,planeChart.apply_symm_apply z⟩,?_⟩
      rw [planeChart.apply_symm_apply]; exact bounded
    have sign := (p129_l03 domain paths apart boundary i positive hx).2.2 _ inside
    rw [TurnIndex,planeChart.apply_symm_apply] at sign
    have position := choice.position _ (mem_image_of_mem planeChart hx)
    rw [choice.index z off] at nonzero ⊢
    by_cases hole : IsBounded D
    · rw [if_pos hole] at position
      have outside : ¬ Encloses (paths i) x := fun encl => position.2 encl.2
      rw [sign,if_neg outside,if_pos hole]
      split <;> simp_all only [if_true,if_false,zero_sub,sub_zero,ne_eq,not_true_eq_false]
    rw [if_neg hole] at position
    have surround : Encloses (paths i) x := ⟨misses,position.2⟩
    rw [sign,if_pos surround,if_neg hole]
    split <;> simp_all only [if_true,if_false,sub_self,sub_zero,ne_eq,not_true_eq_false]
  exact (not_ne_iff.mp (mt level.mp bounded)).trans
    (not_ne_iff.mp (mt (signedIndex choice off).mp bounded)).symm

def contours (paths : Fin n → Loop) : List (ℤ × Track univ) :=
  Finset.univ.toList.map fun i => (1,curve (paths i))

lemma contourSum (paths : Fin n → Loop) (f : ℂ → ℂ) :
    Along (contours paths) f = ∑ i, (curve (paths i)).run f := by
  simp only [contours,Along,p058_l90,List.map_map,Function.comp_def,Int.cast_one,one_mul]
  rw [← List.sum_toFinset _ (Finset.univ : Finset (Fin n)).nodup_toList,Finset.toList_toFinset]

lemma contourIndex (paths : Fin n → Loop) (z : ℂ) :
    Winding (contours paths) z = ∑ i, Winding (loopChain (paths i).complexSimple) z := by
  simp only [Winding,definition_4_1_1,contourSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp [curve,loopChain,Along,p058_l90,Track.run]

lemma oriented (domain : PiecewiseDomain s) (paths : Fin n → Loop)
    (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace)
    (positive : ∀ i, PositiveLoop s (paths i)) :
    OrientedBoundary (planeChart '' s) (contours paths) := by
  let S := fun i => drawn (paths i)
  let B := Finset.univ.image S
  let D := planeChart '' s
  have opened : IsOpen D := planeChart.isOpenMap s domain.2.2.1
  have connected : IsConnected D := domain.2.1.image planeChart planeChart.continuous.continuousOn
  have edge : frontier D = ⋃ i, S i := by
    rw [← planeChart.image_frontier,boundary,image_iUnion]
    rfl
  have coverage : frontier D = ⋃ T ∈ B, T := by
    rw [edge]
    ext z; simp [B]
  have disjoint : Pairwise (Function.onFun Disjoint S) := by
    intro i j ne
    exact (apart ne).image planeChart.injective.injOn (subset_univ _) (subset_univ _)
  have injective : Function.Injective S := by
    intro i j h
    by_contra ne
    have span := (paths i).complexSimple.1.1.lt.le
    have hit : (paths i).complexPath (paths i).a ∈ S i := by
      rw [show S i = _ from (image (paths i)).symm]
      exact mem_image_of_mem _ (left_mem_Icc.mpr span)
    exact disjoint_left.mp (disjoint ne) hit (h ▸ hit)
  have jordan : ∀ T ∈ B, JordanTrace T := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ⟨_,_,_,(paths i).complexSimple,image (paths i)⟩
  have piecewise : PiecewiseBoundary D := by
    have bounded := domain.1.isCompact_closure.image planeChart.continuous
    rw [planeChart.image_closure] at bounded
    refine ⟨bounded.isBounded.subset subset_closure,opened,⟨B,jordan,?_,coverage⟩,?_⟩
    · intro A ha T ht ne
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
      exact disjoint (fun e => ne (congrArg S e))
    unfold D
    rw [← planeChart.image_frontier,← planeChart.image_closure,← planeChart.image_compl,
      ← planeChart.image_closure]
    exact image_mono domain.2.2.2.1
  obtain ⟨chosen,other,outer,member,assigned,holes,inside⟩ :=
    p120_l17 piecewise connected jordan coverage
  have same (z : ℂ) (hz : z ∉ frontier D) :
      Winding (contours paths) z = Winding (boundaryChain B chosen) z := by
    rw [contourIndex,boundarySum,show B = Finset.univ.image S from rfl,
      Finset.sum_image injective.injOn]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact compare domain paths apart boundary i (positive i)
      (assigned _ (Finset.mem_image_of_mem S (Finset.mem_univ i)))
      (fun hit => hz (edge.symm.subset (mem_iUnion.mpr ⟨i,hit⟩)))
  refine ⟨⟨_,fun _ _ => rfl,?_⟩,?_,?_,?_⟩
  · intro term member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    exact (paths i).complexSimple.1.2
  · rw [edge]
    ext z
    simp only [trace,mem_iUnion,contours,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨w,⟨i,rfl⟩,hit⟩
      exact ⟨i,(image (paths i)).subset hit⟩
    rintro ⟨i,hit⟩
    exact ⟨_,⟨i,rfl⟩,(image (paths i)).symm.subset hit⟩
  · intro z hz
    exact (same z (fun h => h.2 (opened.interior_eq.symm ▸ hz))).trans (inside z hz)
  intro z hz
  exact (same z (fun h => hz h.1)).trans
    (p121_l03 piecewise connected coverage assigned member holes hz).2

end Contours

namespace RealCoordinates
open Lebl.BasicAnalysis1.Chapter05

def coefficient (P : Plane → ℝ) (z : ℂ) : ℂ := P (planeChart.symm z)
def form (P Q : Plane → ℝ) : Chapter09.Form 2 := fun z => ![P (xy z),Q (xy z)]

lemma derivative (loop : Loop) (t : ℝ) :
    deriv loop.complexPath t = planeChart (xy (deriv loop.path t)) := by
  by_cases h : DifferentiableAt ℝ loop.path t
  · have first := (((coord 0 : E 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt)).ofReal_comp
    have second := (((coord 1 : E 2 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt)).ofReal_comp
    have coordinates : loop.complexPath = fun y =>
        ((coord 0 (loop.path y) : ℝ) : ℂ) + ((coord 1 (loop.path y) : ℝ) : ℂ) * I :=
      funext fun y => (Complex.re_add_im (loop.complexPath y)).symm
    rw [coordinates,← Complex.re_add_im (planeChart (xy (deriv loop.path t)))]
    exact (first.add (second.mul_const I)).deriv
  have fails : ¬ DifferentiableAt ℝ loop.complexPath t := by
    intro diff
    apply h
    apply (differentiableAt_piLp 2).mpr
    intro i
    fin_cases i
    · exact reCLM.differentiableAt.comp t diff
    · exact imCLM.differentiableAt.comp t diff
  rw [deriv_zero_of_not_differentiableAt fails,deriv_zero_of_not_differentiableAt h]
  rfl

lemma work (loop : Loop) {P Q : Plane → ℝ} (p : ContinuousOn P loop.trace)
    (q : ContinuousOn Q loop.trace) :
    RealFormLine loop.complexPath loop.a loop.b (coefficient P) (coefficient Q) =
      (Chapter09.Work (form P Q) loop.path loop.a loop.b : ℂ) := by
  have xyCont : Continuous (xy : E 2 → Plane) := continuous_pi fun i => (coord i).continuous
  have charts : MapsTo xy (Chapter09.Trace loop.path loop.a loop.b) loop.trace := by
    rintro _ ⟨t,ht,rfl⟩; exact ⟨t,ht,rfl⟩
  have coefs : Chapter09.OneFormOn (form P Q) (Chapter09.Trace loop.path loop.a loop.b) := by
    intro i
    fin_cases i
    · exact p.comp xyCont.continuousOn charts
    · exact q.comp xyCont.continuousOn charts
  let L := Chapter09.pairing (form P Q)
  have ri : RI (Chapter09.pull L loop.path) loop.a loop.b :=
    Chapter09.p074_l73 loop.pieces (Chapter09.workOn coefs) (mapsTo_image _ _)
  have path := loop.complexSimple.1.1
  have continuous : ContinuousOn (xy ∘ loop.path) (Icc loop.a loop.b) :=
    xyCont.comp_continuousOn (Chapter09.exercise_9_2_1 loop.pieces)
  let pull := fun t (v : ℂ) => P (xy (loop.path t)) * v.re + Q (xy (loop.path t)) * v.im
  have eq (t : ℝ) : pull t (deriv loop.complexPath t) = Chapter09.pull L loop.path t := by
    rw [derivative]
    simp only [pull,L,Chapter09.pull,Chapter09.pairing,form,Fin.sum_univ_two,
      Matrix.cons_val_zero,Matrix.cons_val_one]
    rfl
  have integrable : IntervalIntegrable (Chapter09.pull L loop.path) volume loop.a loop.b := by
    simp_rw [← funext eq]
    apply path.integrable pull
    intro a b v sub cv
    exact (((p.comp continuous (mapsTo_image _ _)).mono sub).mul (continuous_re.comp_continuousOn cv)).add
      (((q.comp continuous (mapsTo_image _ _)).mono sub).mul (continuous_im.comp_continuousOn cv))
  change RealFormLine _ _ _ _ _ = (area (Chapter09.pull L loop.path) loop.a loop.b : ℂ)
  rw [p185_l60 ri integrable,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [← eq,pull,coefficient,Loop.complexPath,Function.comp_apply,Homeomorph.symm_apply_apply,ofReal_add,ofReal_mul]

def coordinates : ℂ →L[ℝ] Plane := ContinuousLinearMap.pi ![reCLM,imCLM]

lemma chartInv (z : ℂ) : planeChart.symm z = coordinates z := by
  ext i; fin_cases i <;> rfl

lemma smooth {V : Set Plane} {P : Plane → ℝ} (p : ContDiffOn ℝ 1 P V) :
    ContDiffOn ℝ 1 (coefficient P) (planeChart '' V) := by
  have map : MapsTo coordinates (planeChart '' V) V := by
    rintro _ ⟨x,hx,rfl⟩
    rwa [← chartInv,planeChart.symm_apply_apply]
  have equal : coefficient P = ofRealCLM ∘ P ∘ coordinates := by
    funext z; rw [coefficient,chartInv]; rfl
  rw [equal]
  exact ofRealCLM.contDiff.comp_contDiffOn (p.comp coordinates.contDiff.contDiffOn map)

lemma directional {P : Plane → ℝ} {x : Plane} (p : DifferentiableAt ℝ P x) (v : ℂ) :
    lineDeriv ℝ (coefficient P) (planeChart x) v = (fderiv ℝ P x (coordinates v) : ℂ) := by
  have back : coordinates (planeChart x) = x := by rw [← chartInv,planeChart.symm_apply_apply]
  have d : HasFDerivAt P (fderiv ℝ P x) (coordinates (planeChart x)) := by
    rw [back]; exact p.hasFDerivAt
  have equal : coefficient P = ofRealCLM ∘ P ∘ coordinates := by
    funext z; rw [coefficient,chartInv]; rfl
  rw [equal]
  exact ((ofRealCLM.hasFDerivAt.comp _ (d.comp _ coordinates.hasFDerivAt)).hasLineDerivAt v).lineDeriv

lemma areaChange (domain : PiecewiseDomain s) (g : ℂ → ℂ) :
    ∫ z in planeChart '' s, g z = ∫ x in s, g (planeChart x) := by
  have volumeChart : MeasurePreserving planeChart :=
    Complex.volume_preserving_equiv_real_prod.symm.comp (volume_preserving_finTwoArrow ℝ)
  have measurable := (planeChart.isOpenMap _ domain.2.2.1).measurableSet
  rw [← integral_indicator measurable,← volumeChart.integral_comp
    planeChart.isClosedEmbedding.measurableEmbedding,← integral_indicator domain.2.2.1.measurableSet]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases h : x ∈ s <;> simp [indicator,planeChart.injective.mem_set_image,h]

def curl (P Q : Plane → ℝ) (x : Plane) :=
  fderiv ℝ Q x ![1,0] - fderiv ℝ P x ![0,1]

lemma partialBound {V : Set Plane} (domain : PiecewiseDomain s) (opened : IsOpen V)
    (inside : closure s ⊆ V) {f : Plane → ℝ} (d : ContDiffOn ℝ 1 f V) (v : Plane) :
    Limited s (fun x => fderiv ℝ f x v) ∧ ContinuousOn (fun x => fderiv ℝ f x v) s := by
  have cont : ContinuousOn (fun x => fderiv ℝ f x v) (closure s) :=
    ((d.continuousOn_fderiv_of_isOpen opened le_rfl).clm_apply continuousOn_const).mono inside
  obtain ⟨M,h⟩ := domain.1.isCompact_closure.exists_bound_of_continuousOn cont
  exact ⟨⟨|M|,abs_nonneg _,fun x hx => (h x (subset_closure hx)).trans (le_abs_self _)⟩,
    cont.mono subset_closure⟩

lemma proper {V : Set Plane} (domain : PiecewiseDomain s) (opened : IsOpen V)
    (inside : closure s ⊆ V) {P Q : Plane → ℝ} (p : ContDiffOn ℝ 1 P V)
    (q : ContDiffOn ℝ 1 Q V) : OnRegion s (curl P Q) := by
  obtain ⟨⟨M,m,left⟩,l⟩ := partialBound domain opened inside q ![1,0]
  obtain ⟨⟨N,n,right⟩,r⟩ := partialBound domain opened inside p ![0,1]
  apply proposition_10_5_5 (proposition_10_6_3 domain) _ (l.sub r)
  exact ⟨M+N,add_nonneg m n,fun x hx => (abs_sub _ _).trans (add_le_add (left x hx) (right x hx))⟩

end RealCoordinates

open RealCoordinates Contours

/-- 129:23–36. The two graph computations in GraphBoundary are Lebl's direct proof in the
type III case. To cover arbitrary piecewise smooth domains without presupposing
a finite subdivision, use the integral identity for cycles in the Guide, §4.6. -/
theorem theorem_10_6_4 (domain : PiecewiseDomain s) (paths : Fin n → Loop)
    (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (positive : ∀ i, PositiveLoop s (paths i))
    {V : Set Plane} (opened : IsOpen V) (inside : closure s ⊆ V)
    {P Q : Plane → ℝ} (p : ContDiffOn ℝ 1 P V) (q : ContDiffOn ℝ 1 Q V) :
    OnRegion s (curl P Q) ∧
    (∑ i, Chapter09.Work (form P Q) (paths i).path (paths i).a (paths i).b) =
      RegionInt s (curl P Q) := by
  have orientation := oriented domain paths apart boundary positive
  obtain ⟨cycle,fill⟩ := filledOfBoundary (planeChart.isOpenMap _ domain.2.2.1) orientation
  have sub : Filled (contours paths) ∪ trace (contours paths) ⊆ planeChart '' V := by
    rw [fill,orientation.2.1]
    apply (union_subset subset_closure frontier_subset_closure).trans
    rw [← planeChart.image_closure]
    exact image_mono inside
  have identity := (theorem_4_6_1 cycle (planeChart.isOpenMap _ opened) sub (smooth p) (smooth q)).1
  have first := (smooth p).continuousOn.mono (subset_union_right.trans sub)
  have second := (smooth q).continuousOn.mono (subset_union_right.trans sub)
  have c : ContinuousOn (complexF (coefficient P) (coefficient Q)) (trace (contours paths)) :=
    (first.sub (continuousOn_const.mul second)).div_const _
  have d : ContinuousOn (complexG (coefficient P) (coefficient Q)) (trace (contours paths)) :=
    (first.add (continuousOn_const.mul second)).div_const _
  rw [RealGreen,fill,areaChange domain,mixedFormula c d] at identity
  simp only [contours,List.map_map,Function.comp_def,Int.cast_one,one_mul] at identity
  rw [← List.sum_toFinset _ (Finset.univ : Finset (Fin n)).nodup_toList,
    Finset.toList_toFinset] at identity
  have ri := proper domain opened inside p q
  refine ⟨ri,ofReal_injective ?_⟩
  rw [ofReal_sum,regionBridge (proposition_10_6_3 domain) ri,← integral_complex_ofReal]
  refine Eq.trans ?_ (identity.trans ?_)
  · refine Finset.sum_congr rfl fun i _ => ?_
    have onPath : (paths i).trace ⊆ V := by
      apply Subset.trans _ (frontier_subset_closure.trans inside)
      rw [boundary]
      exact subset_iUnion (fun j => (paths j).trace) i
    have convert := p114_l41 (paths i).complexPath (paths i).a (paths i).b
      (coefficient P) (coefficient Q)
    rw [(p114_l41 _ _ _ _ _).1,convert.2.1,convert.2.2.1]
    exact (work _ (p.continuousOn.mono onPath) (q.continuousOn.mono onPath)).symm
  apply setIntegral_congr_fun domain.2.2.1.measurableSet
  intro x hx
  have around := opened.mem_nhds (inside (subset_closure hx))
  have horizontal : coordinates 1 = ![1,0] := by ext i; fin_cases i <;> rfl
  have vertical : coordinates I = ![0,1] := by ext i; fin_cases i <;> rfl
  change lineDeriv ℝ (coefficient Q) (planeChart x) 1 - lineDeriv ℝ (coefficient P) (planeChart x) I = (curl P Q x : ℂ)
  rw [directional ((q.contDiffAt around).differentiableAt one_ne_zero),
    directional ((p.contDiffAt around).differentiableAt one_ne_zero),horizontal,vertical,curl,ofReal_sub]

abbrev GreenTheorem := @theorem_10_6_4


/-- The graphs need only bound nonempty sections over the actual projection.
Restrict any longer witness interval to that projection before integrating. -/
lemma profileOfTypeI (connected : IsConnected s) (opened : IsOpen s) (vertical : TypeI s) :
    ∃ A : Profile, s = A.region := by
  obtain ⟨a,b,f,g,_,lower,upper,description⟩ := vertical
  let coords : Set ℝ := (fun p : Plane => p 0) '' s
  have interval : IsConnected coords := connected.image _ (continuous_apply _).continuousOn
  have openCoords : IsOpen coords := isOpenMap_eval (X := fun _ : Fin 2 => ℝ) 0 _ opened
  have within : coords ⊆ Ioo a b := by
    rintro _ ⟨p,hp,rfl⟩
    rw [description] at hp
    exact hp.1
  have left : BddBelow coords := ⟨a,fun _ h => (within h).1.le⟩
  have right : BddAbove coords := ⟨b,fun _ h => (within h).2.le⟩
  have interior : coords ⊆ Ioo (sInf coords) (sSup coords) := by
    intro x hx
    obtain ⟨l,u,⟨hl,hu⟩,included⟩ := mem_nhds_iff_exists_Ioo_subset.mp (openCoords.mem_nhds hx)
    obtain ⟨y,ly,yx⟩ := exists_between hl
    obtain ⟨z,xz,zu⟩ := exists_between hu
    exact ⟨lt_of_le_of_lt (csInf_le left (included ⟨ly,yx.trans hu⟩)) yx,
      lt_of_lt_of_le xz (le_csSup right (included ⟨hl.trans xz,zu⟩))⟩
  obtain ⟨x,hx⟩ := interval.nonempty
  have smaller : Icc (sInf coords) (sSup coords) ⊆ Icc a b :=
    Icc_subset_Icc (le_csInf interval.nonempty (fun _ h => (within h).1.le)) (csSup_le interval.nonempty (fun _ h => (within h).2.le))
  have gap (y : ℝ) (hy : y ∈ Ioo (sInf coords) (sSup coords)) : f y < g y := by
    obtain ⟨p,hp,rfl⟩ := interval.Ioo_csInf_csSup_subset left right hy
    rw [description] at hp
    exact hp.2.1.trans hp.2.2
  refine ⟨⟨_,_,f,g,(interior hx).1.trans (interior hx).2,lower.mono smaller,upper.mono smaller,gap⟩,?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨interior ⟨p,hp,rfl⟩,(description.subset hp).2⟩
  intro hp
  exact description.symm.subset ⟨within (interval.Ioo_csInf_csSup_subset left right hp.1),hp.2⟩

lemma profilesOfTypeIII (domain : PiecewiseDomain s) (both : TypeIII s) :
    ∃ A B : Profile, s = A.region ∧ turnAxes ⁻¹' s = B.region := by
  have swap : Continuous turnAxes := by
    apply continuous_pi
    intro i; fin_cases i <;> exact continuous_apply _
  have same : turnAxes ⁻¹' s = turnAxes '' s := by
    have twice (z : Plane) : turnAxes (turnAxes z) = z := by ext i; fin_cases i <;> rfl
    ext z
    constructor
    · exact fun hz => ⟨_,hz,twice z⟩
    rintro ⟨x,hx,rfl⟩
    rwa [mem_preimage,twice]
  have connected : IsConnected (turnAxes ⁻¹' s) := by
    rw [same]; exact domain.2.1.image _ swap.continuousOn
  obtain ⟨A,vertical⟩ := profileOfTypeI domain.2.1 domain.2.2.1 both.1
  obtain ⟨B,horizontal⟩ := profileOfTypeI connected (domain.2.2.1.preimage swap) both.2
  exact ⟨A,B,vertical,horizontal⟩

/-- 129:58–130:124. The two signed trace integrals give the work of the actual
boundary loops, with no assumptions on the speed of their projections. -/
theorem p129_l60 (domain : PiecewiseDomain s) (paths : Fin n → Loop)
    (apart : Pairwise (Function.onFun Disjoint fun j => (paths j).trace))
    (boundary : frontier s = ⋃ j, (paths j).trace) (positive : ∀ i, PositiveLoop s (paths i))
    {V : Set Plane} (opened : IsOpen V) (inside : closure s ⊆ V)
    {P Q : Plane → ℝ} (p : ContDiffOn ℝ 1 P V) (q : ContDiffOn ℝ 1 Q V)
    {A B : Profile} (vertical : s = A.region) (horizontal : turnAxes ⁻¹' s = B.region) :
    (∑ i, Chapter09.Work (form P Q) (paths i).path (paths i).a (paths i).b) =
      GraphCirculation A B P Q := by
  subst s
  exact (theorem_10_6_4 domain paths apart boundary positive opened inside p q).2.trans
    (p130_l105 horizontal opened inside p q).2.symm

abbrev PositiveBoundaryGraphWork := @p129_l60

end Lebl.BasicAnalysis2.Chapter10
