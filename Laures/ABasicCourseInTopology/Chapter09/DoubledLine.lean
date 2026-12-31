import Laures.ABasicCourseInTopology.Chapter05.DoubleOrigin
import Laures.ABasicCourseInTopology.Chapter09.BundleOperations
import Mathlib.LinearAlgebra.Orientation
import Mathlib.Topology.Order.LeftRightNhds

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter05 Module Set Filter Topology

namespace DoubledLine

abbrev V (_ : Doubled) := ℝ
abbrev Total := Σ b, V b
abbrev DualV (b : Doubled) := Dual ℝ (V b)
abbrev DualTotal := Σ b, DualV b

def sheet : Bool → ℝ → Doubled
  | false => πd ∘ side
  | true => πd ∘ other

def region (i : Bool) := range (sheet i)

lemma parameter (i : Bool) (t : ℝ) : invariant (sheet i t) = t := by
  cases i
  · exact one_mul _
  · exact mul_one _

lemma along (i : Bool) : Continuous (sheet i) := by
  cases i
  · exact doubleOriginSheets.1
  · exact doubleOriginSheets.2.1

lemma opened (i : Bool) : IsOpen (region i) := by
  have sectionMap : invariant ∘ sheet i = id := funext (parameter i)
  exact (exercise_5_3_96_local.1.isOpenEmbedding_of_comp
    (show IsOpenEmbedding (invariant ∘ sheet i) by rw [sectionMap]; exact .id) (along i)).isOpen_range

lemma common {t : ℝ} : sheet false t = sheet true t ↔ t ≠ 0 :=
  doubleOriginSheets.2.2.2 t

lemma overlap (p : Doubled) (h : p ∈ region false ∩ region true) : invariant p ≠ 0 := by
  obtain ⟨⟨t,rfl⟩,⟨s,hs⟩⟩ := h
  have eq := congrArg invariant hs
  rw [parameter,parameter] at eq
  subst s
  rw [parameter]
  exact common.mp hs.symm

-- Off the overlap the two origins have independent frames. On it the
-- second vector is t times the first, where t is the quotient coordinate.
def scale (t : ℝ) : ℝˣ := if h : t = 0 then 1 else Units.mk0 t h

def frame : Bool → FrameField V ℝ 1
  | false => fun _ => Basis.singleton (Fin 1) ℝ
  | true => fun b => (Basis.singleton (Fin 1) ℝ).unitsSMul (fun _ => scale (invariant b))

lemma first (b : Doubled) (j : Fin 1) : frame false b j = 1 :=
  Basis.singleton_apply _ _ _

lemma second (b : Doubled) (j : Fin 1) : frame true b j = ↑(scale (invariant b)) := by
  simp [frame,Basis.unitsSMul_apply,Units.smul_def,Basis.singleton_apply]

lemma crossing (b : Doubled) (h : invariant b ≠ 0) (j : Fin 1) :
    frame true b j = invariant b := by
  rw [second,scale,dif_neg h]
  rfl

abbrev LocalBasis := Basis (Fin 1) ℝ ℝ

lemma expand (e : LocalBasis) (x : ℝ) : e.repr x 0 * e 0 = x := by
  simpa only [Fin.sum_univ_one,smul_eq_mul] using e.sum_repr x

lemma nonzero (e f : LocalBasis) : e.repr (f 0) 0 ≠ 0 := by
  intro h
  exact f.ne_zero 0 (by simpa [h] using (expand e (f 0)).symm)

lemma bundle : RealizesFrames V region frame := by
  apply glueFrames V region frame opened
  · intro b
    exact (doubleOriginSheets.2.2.1 b).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  intro i j r c
  have hr : r = 0 := Subsingleton.elim _ _
  have hc : c = 0 := Subsingleton.elim _ _
  subst r
  subst c
  have coord := exercise_5_3_96_local.1.continuous
  cases i <;> cases j
  · simp [Basis.repr_self]
    exact continuous_const
  · refine (coord.comp continuous_subtype_val).congr fun b => ?_
    rw [crossing _ (overlap _ b.property)]
    exact (Basis.singleton_repr _ _ _ _).symm
  · have nz (b : ↥(region true ∩ region false)) := overlap b.val ⟨b.property.2,b.property.1⟩
    refine ((coord.comp continuous_subtype_val).inv₀ nz).congr fun b => ?_
    change (invariant b.val)⁻¹ = _
    apply mul_right_cancel₀ (nz b)
    rw [inv_mul_cancel₀ (nz b)]
    have e := expand (frame true b.val) (frame false b.val 0)
    rw [crossing _ (nz b)] at e
    exact (first b.val 0).symm.trans e.symm
  · simp [Basis.repr_self]
    exact continuous_const

section
variable [TopologicalSpace Total]

-- Relative to each continuous local frame the chosen ray must have
-- locally constant sign. No topology on the set of all frames is needed.
def Orientable : Prop :=
  ∃ o : (b : Doubled) → Orientation ℝ (V b) (Fin 1),
    ∀ p : FramePatch V ℝ 1, ∀ b ∈ p.region,
      ∀ᶠ x in 𝓝 b, (o x = (p.frame x).orientation) ↔ (o b = (p.frame b).orientation)

lemma noOrientation (charts : ∀ i, FrameChart V (frame i) (region i)) : ¬ Orientable := by
  rintro ⟨o,compatible⟩
  have sign (i : Bool) : IsLocallyConstant (fun t => o (sheet i t) = (frame i (sheet i t)).orientation) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have h := compatible ⟨region i,opened i,frame i,charts i⟩ (sheet i t) (mem_range_self t)
    exact ((along i).continuousAt.eventually h).mono fun _ eq => propext eq
  have same (t : ℝ) :
      (o (sheet false t) = (frame false (sheet false t)).orientation) ↔
      (o (sheet true t) = (frame true (sheet true t)).orientation) := by
    rw [(sign false).apply_eq_of_preconnectedSpace t 1,
      (sign true).apply_eq_of_preconnectedSpace t 1,← common.mpr one_ne_zero]
    have equal : frame true (sheet false 1) = frame false (sheet false 1) := by
      apply Basis.eq_of_apply_eq
      intro j
      rw [second,first,parameter]
      norm_num [scale]
    rw [equal]
  have opposite : frame true (sheet false (-1)) =
      (frame false (sheet false (-1))).unitsSMul (Function.update 1 0 (-1)) := by
    apply Basis.eq_of_apply_eq
    intro j
    rw [show j = 0 from Subsingleton.elim _ _,second,parameter,Basis.unitsSMul_apply,
      Function.update_self,first,Units.smul_def]
    norm_num [scale]
  have conflict := same (-1)
  rw [← common.mpr (show (-1 : ℝ) ≠ 0 by norm_num),opposite,Basis.orientation_neg_single,
    ← Basis.orientation_ne_iff_eq_neg] at conflict
  exact iff_not_self conflict

def SelfDual [TopologicalSpace DualTotal] : Prop :=
  ∃ e : (b : Doubled) → V b ≃ₗ[ℝ] DualV b,
    Continuous (fun x : Total => (⟨x.1,e x.1 x.2⟩ : DualTotal))

lemma noDual [TopologicalSpace DualTotal]
    (charts : ∀ i, FrameChart V (frame i) (region i))
    (dualCharts : ∀ p : FramePatch V ℝ 1,
      FrameChart DualV (fun b => (p.frame b).dualBasis) p.region) : ¬ SelfDual := by
  rintro ⟨e,he⟩
  let value (i : Bool) (t : ℝ) :=
    e (sheet i t) (frame i (sheet i t) 0) (frame i (sheet i t) 0)
  have cont (i : Bool) : Continuous (value i) := by
    let unit : Fin 1 → ℝ := Pi.single 0 1
    have column := (charts i).2.comp_continuous ((along i).prodMk (continuous_const (y := unit)))
      (fun t => mem_range_self t)
    let patch : FramePatch V ℝ 1 := ⟨region i,opened i,frame i,charts i⟩
    have read := (dualCharts patch).1.comp_continuous (he.comp column) (fun t => mem_range_self t)
    refine ((continuous_apply (0 : Fin 1)).comp read).congr ?_
    intro t
    simp [Function.comp_def,readFrame,writeFrame,patch,unit,Basis.equivFun_symm_apply,
      Basis.equivFun_apply,Basis.dualBasis_repr,value]
  have eq : value true = fun t => t^2 * value false t := by
    apply Continuous.ext_on (dense_compl_singleton (0 : ℝ)) (cont true)
      ((continuous_id.pow 2).mul (cont false))
    intro t ht
    have nz : t ≠ 0 := ht
    have secondAt : frame true (sheet false t) 0 = t := by
      rw [crossing _ (by rw [parameter]; exact nz),parameter]
    change value true t = t^2 * value false t
    unfold value
    rw [← common.mpr nz,secondAt]
    have bilinear (b : Doubled) (x : ℝ) : e b x x = x^2 * e b 1 1 := by
      have scaleVector : e b x = x • e b 1 := by
        simpa only [smul_eq_mul,mul_one] using (e b).map_smul x (1 : ℝ)
      have scaleArgument : e b 1 x = x * e b 1 1 := by
        simpa only [smul_eq_mul,mul_one] using (e b 1).map_smul x (1 : ℝ)
      rw [scaleVector,LinearMap.smul_apply,smul_eq_mul,scaleArgument,pow_two,mul_assoc]
    exact (bilinear (sheet false t) t).trans
      (congrArg (fun u : ℝ => t^2 * e (sheet false t) u u) (first (sheet false t) 0).symm)
  have vanish : e (sheet true 0) 1 1 = 0 := by
    have atZero := congrFun eq 0
    simpa [value,second,parameter,scale] using atZero
  have zero : e (sheet true 0) 1 = 0 := by
    apply LinearMap.ext
    intro y
    simpa [vanish] using (e (sheet true 0) 1).map_smul y (1 : ℝ)
  exact one_ne_zero ((e (sheet true 0)).injective (zero.trans (map_zero _).symm))

lemma entryAt (i : Bool) (p : FramePatch V ℝ 1) (hp : sheet i 0 ∈ p.region)
    (charts : ∀ j, FrameChart V (frame j) (region j)) :
    ContinuousAt (fun t => (frame i (sheet i t)).repr (p.frame (sheet i t) 0) 0) 0 := by
  let patch : FramePatch V ℝ 1 := ⟨region i,opened i,frame i,charts i⟩
  let U := sheet i ⁻¹' p.region
  have h : ContinuousOn (fun t => (frame i (sheet i t)).repr (p.frame (sheet i t) 0) 0) U :=
    continuousOn_iff_continuous_restrict.mpr
      (patch.entry p ((along i).comp continuous_subtype_val) (fun t => mem_range_self t.val)
        (fun t => t.property) 0 0)
  exact h.continuousAt ((p.isOpen.preimage (along i)).mem_nhds hp)

lemma noFlat (charts : ∀ i, FrameChart V (frame i) (region i)) : ¬ FlatAtlasExists V ℝ 1 := by
  rintro ⟨atlas,cover,valid,_,constant⟩
  obtain ⟨l,hl,memL⟩ := cover (sheet false 0)
  obtain ⟨r,hr,memR⟩ := cover (sheet true 0)
  let L : FramePatch V ℝ 1 := ⟨l.1,(valid l hl).1,l.2,(valid l hl).2⟩
  let R : FramePatch V ℝ 1 := ⟨r.1,(valid r hr).1,r.2,(valid r hr).2⟩
  let A (t : ℝ) := (frame false (sheet false t)).repr (l.2 (sheet false t) 0) 0
  let B (t : ℝ) := (frame true (sheet true t)).repr (r.2 (sheet true t) 0) 0
  let k (t : ℝ) := (l.2 (sheet false t)).repr (r.2 (sheet false t) 0) 0
  have hA : ContinuousAt A 0 := entryAt false L memL charts
  have hB : ContinuousAt B 0 := entryAt true R memR charts
  have inside : ∀ᶠ t in 𝓝 (0 : ℝ), sheet false t ∈ l.1 ∧ sheet true t ∈ r.1 :=
    ((along false).continuousAt.eventually (L.isOpen.mem_nhds memL)).and
      ((along true).continuousAt.eventually (R.isOpen.mem_nhds memR))
  obtain ⟨a,b,⟨ha,hb⟩,sub⟩ := inside.exists_Ioo_subset
  let J := Ioo (0 : ℝ) b
  have fixed : IsLocallyConstant (fun t : ↥J => k t.val) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro t
    have inBoth : sheet false t.val ∈ l.1 ∩ r.1 := by
      obtain ⟨left,right⟩ := sub (show t.val ∈ Ioo a b from ⟨ha.trans t.property.1,t.property.2⟩)
      exact ⟨left,by rw [common.mpr t.property.1.ne']; exact right⟩
    have near := constant l hl r hr _ inBoth
    filter_upwards [((along false).comp (continuous_subtype_val :
      Continuous (fun x : ↥J => x.val))).continuousAt.eventually near] with x hx
    exact congrArg (fun m : Matrix (Fin 1) (Fin 1) ℝ => m 0 0) hx
  letI : PreconnectedSpace ↥J := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  obtain ⟨u,hu⟩ := exists_between hb
  have relation : (fun t => k u * A t) =ᶠ[𝓝[>] 0] (fun t => B t * t) := by
    filter_upwards [Ioo_mem_nhdsGT hb] with t ht
    have kt : k u = k t := fixed.apply_eq_of_preconnectedSpace ⟨u,hu⟩ ⟨t,ht⟩
    have ea : A t = l.2 (sheet false t) 0 := Basis.singleton_repr _ _ _ _
    have eb : B t * t = r.2 (sheet true t) 0 := by
      have e := expand (frame true (sheet true t)) (r.2 (sheet true t) 0)
      rw [crossing _ (by rw [parameter]; exact ht.1.ne'),parameter] at e
      exact e
    rw [kt,ea,eb,← common.mpr ht.1.ne']
    exact expand _ _
  have left : ContinuousAt (fun t => k u * A t) 0 := continuousAt_const.mul hA
  have right : ContinuousAt (fun t => B t * t) 0 := hB.mul continuousAt_id
  have vanish : k u * A 0 = B 0 * 0 :=
    tendsto_nhds_unique_of_eventuallyEq (left.tendsto.mono_left nhdsWithin_le_nhds)
      (right.tendsto.mono_left nhdsWithin_le_nhds) relation
  have hk : k u ≠ 0 := nonzero _ _
  have ha₀ : A 0 ≠ 0 := nonzero _ _
  exact mul_ne_zero hk ha₀ (vanish.trans (mul_zero _))

end
end DoubledLine

open DoubledLine

theorem p205_l10 : ∃ t : TopologicalSpace Total, letI := t;
    FixedRankVectorBundle V ℝ 1 ∧ ¬ Orientable := by
  obtain ⟨t,h,charts⟩ := DoubledLine.bundle
  letI := t
  exact ⟨t,h,noOrientation charts⟩
abbrev NonorientableRealLineBundle := p205_l10

theorem p205_l12 : ∃ t : TopologicalSpace Total, letI := t;
    FixedRankVectorBundle V ℝ 1 ∧ ∃ d : TopologicalSpace DualTotal, letI := d;
      FixedRankVectorBundle DualV ℝ 1 ∧
      (∀ p : FramePatch V ℝ 1, FrameChart DualV (fun b => (p.frame b).dualBasis) p.region) ∧
      ¬ SelfDual := by
  obtain ⟨t,h,charts⟩ := DoubledLine.bundle
  letI := t
  obtain ⟨d,dual,dualCharts⟩ := p205_l06_dual h
  letI := d
  exact ⟨t,h,d,dual,dualCharts,noDual charts dualCharts⟩
abbrev LineBundleNotSelfDual := p205_l12

theorem p205_l40 : ∃ t : TopologicalSpace Total, letI := t;
    FixedRankVectorBundle V ℝ 1 ∧ ¬ FlatAtlasExists V ℝ 1 := by
  obtain ⟨t,h,charts⟩ := DoubledLine.bundle
  letI := t
  exact ⟨t,h,noFlat charts⟩
abbrev NonflatRealLineBundle := p205_l40

end Laures.ABasicCourseInTopology.Chapter09
