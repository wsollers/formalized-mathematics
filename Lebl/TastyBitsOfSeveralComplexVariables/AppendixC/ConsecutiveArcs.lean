import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.CurveDirections

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Curve
open Set Function Filter
open scoped Topology ContDiff

variable {n : ℕ} {M K : Set (R n)}

def param (t : ℝ) : R 1 := fun _ => t
lemma param_eq (x : R 1) : param (x 0) = x := by
  ext i
  exact congrArg x (Subsingleton.elim 0 i)

lemma lineDerivative (t : ℝ) : HasDerivAt param (1 : R 1) t := by
  have eq : param = fun t : ℝ => t • (1 : R 1) := by
    ext t i
    simp [param]
  rw [eq]
  simpa using (hasDerivAt_id' t).smul_const (1 : R 1)

/-- A parameter interval joining two consecutive marked points.
The endpoints may include a boundary point of the curve. -/
structure Step (M K : Set (R n)) where
  c : Patch M 1
  a : ℝ
  b : ℝ
  lt : a < b
  valid : ∀ t ∈ Icc a b, param t ∈ source c
  first : c.φ (param a) ∈ K
  last : c.φ (param b) ∈ K
  clear : ∀ t ∈ Ioo a b, c.φ (param t) ∉ K

namespace Step
variable (A B : Step M K)

def path (t : ℝ) := A.c.φ (param t)
def interiorArc := A.path '' Ioo A.a A.b
def closedArc := A.path '' Icc A.a A.b
/-- Both incident directions point into the interval. -/
def start := (A.path A.a,direction A.c (A.path A.a))
def finish := (A.path A.b,-direction A.c (A.path A.b))

lemma within {t} (h : t ∈ Icc A.a A.b) : A.path t ∈ M ∩ A.c.W :=
  A.c.into (A.valid _ h)

lemma continuous {t} (h : t ∈ Icc A.a A.b) : ContinuousAt A.path t :=
  (A.c.smooth _ (A.valid _ h)).continuousAt.comp (lineDerivative t).continuousAt

lemma segmentContinuous : ContinuousOn A.path (Icc A.a A.b) :=
  fun _ h => (A.continuous h).continuousWithinAt

lemma endsDistinct : A.path A.a ≠ A.path A.b := by
  intro h
  have eq := congrArg A.c.back h
  unfold path at eq
  rw [A.c.left (A.valid _ (left_mem_Icc.mpr A.lt.le)),
    A.c.left (A.valid _ (right_mem_Icc.mpr A.lt.le))] at eq
  exact A.lt.ne (congrFun eq 0)

lemma closedImage : IsClosed A.closedArc :=
  (isCompact_Icc.image_of_continuousOn A.segmentContinuous).isClosed

lemma openWindow : ∃ W : Set (R n), IsOpen W ∧ M ∩ W = A.interiorArc := by
  let V : Set (source A.c) := {x | x.val 0 ∈ Ioo A.a A.b}
  have opened : IsOpen V :=
    isOpen_Ioo.preimage ((continuous_apply 0).comp continuous_subtype_val)
  obtain ⟨W,hW,eq⟩ := isOpen_induced_iff.mp (p216_l36 A.c V opened)
  refine ⟨W,hW,?_⟩
  ext p
  constructor
  · rintro ⟨hp,hw⟩
    have mem : (⟨p,hp⟩ : M) ∈ Subtype.val ⁻¹' W := hw
    rw [eq] at mem
    obtain ⟨x,hx,e⟩ := mem
    refine ⟨x.val 0,hx,?_⟩
    rw [path,param_eq]
    exact congrArg Subtype.val e
  rintro ⟨t,ht,rfl⟩
  have src := A.valid t (Ioo_subset_Icc_self ht)
  refine ⟨(A.c.into src).1,?_⟩
  change (⟨A.path t,(A.c.into src).1⟩ : M) ∈ Subtype.val ⁻¹' W
  rw [eq]
  exact ⟨⟨_,src⟩,ht,rfl⟩

/-- An interior arc is open in the curve and closed away from the
marked points. Any other unmarked interior meeting it stays in it. -/
lemma interiorIncluded (meet : (A.interiorArc ∩ B.interiorArc).Nonempty) :
    A.interiorArc ⊆ B.interiorArc := by
  obtain ⟨W,opened,window⟩ := B.openWindow
  have inCurve : A.interiorArc ⊆ M := by
    rintro _ ⟨t,ht,rfl⟩
    exact (A.within (Ioo_subset_Icc_self ht)).1
  have unmarked : ∀ p ∈ A.interiorArc, p ∉ K := by
    rintro _ ⟨t,ht,rfl⟩
    exact A.clear t ht
  have connected : IsPreconnected A.interiorArc :=
    isPreconnected_Ioo.image A.path (A.segmentContinuous.mono Ioo_subset_Icc_self)
  have cover : A.interiorArc ⊆ W ∪ B.closedArcᶜ := by
    intro p hp
    by_cases inside : p ∈ B.closedArc
    · left
      obtain ⟨t,ht,rfl⟩ := inside
      have middle : t ∈ Ioo B.a B.b := by
        refine ⟨lt_of_le_of_ne ht.1 ?_,lt_of_le_of_ne ht.2 ?_⟩
        · rintro rfl
          exact unmarked _ hp B.first
        · rintro rfl
          exact unmarked _ hp B.last
      have mem : B.path t ∈ M ∩ W := by rw [window]; exact ⟨t,middle,rfl⟩
      exact mem.2
    exact Or.inr inside
  intro p hp
  rw [← window]
  refine ⟨inCurve hp,?_⟩
  by_contra out
  rw [← window] at meet
  obtain ⟨q,hq,_,qw⟩ := meet
  obtain ⟨x,hx,hW,hout⟩ := connected W B.closedArcᶜ opened B.closedImage.isOpen_compl
    cover ⟨q,hq,qw⟩ ⟨p,hp,(cover hp).resolve_left out⟩
  apply hout
  have openArc : x ∈ B.interiorArc := window ▸ (show x ∈ M ∩ W from ⟨inCurve hx,hW⟩)
  exact image_mono Ioo_subset_Icc_self openArc

lemma closedIncluded (meet : (A.interiorArc ∩ B.interiorArc).Nonempty) :
    A.closedArc ⊆ B.closedArc := by
  rintro _ ⟨t,ht,rfl⟩
  apply closure_minimal ((A.interiorIncluded B meet).trans
    (show B.interiorArc ⊆ B.closedArc from image_mono Ioo_subset_Icc_self)) B.closedImage
  exact (A.continuous ht).continuousWithinAt.mem_closure_image (by rwa [closure_Ioo A.lt.ne])

/-- Equal initial directions imply that the transition increases
immediately to the right. Thus these arcs share interior points. -/
lemma meet (same : A.start = B.start) : (A.interiorArc ∩ B.interiorArc).Nonempty := by
  have left := left_mem_Icc.mpr A.lt.le
  have right := left_mem_Icc.mpr B.lt.le
  have point : A.path A.a = B.path B.a := congrArg Prod.fst same
  have equal : direction A.c (A.path A.a) = direction B.c (B.path B.a) :=
    congrArg Prod.snd same
  rw [← point] at equal
  have common : A.path A.a ∈ M ∩ B.c.W := point.symm ▸ B.within right
  have overlap : param A.a ∈ Overlap A.c B.c := ⟨A.valid _ left,common⟩
  let f (t) := Transition A.c B.c (param t) 0
  have startValue : f A.a = B.a := by
    change B.c.back (A.path A.a) 0 = B.a
    rw [point,path,B.c.left (B.valid _ right)]
    rfl
  have near : ∀ᶠ t in 𝓝[>] A.a, t ∈ Ioo A.a A.b ∧ param t ∈ Overlap A.c B.c := by
    have target := (A.continuous left).preimage_mem_nhds (B.c.openW.mem_nhds common.2)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds A.lt),
      mem_nhdsWithin_of_mem_nhds target] with t ht hu hw
    have inside : t ∈ Ioo A.a A.b := ⟨ht,hu⟩
    have valid := A.valid t (Ioo_subset_Icc_self inside)
    exact ⟨inside,valid,(A.c.into valid).1,hw⟩
  let D := fderivWithin ℝ (Transition A.c B.c) (Overlap A.c B.c) (param A.a)
  have positive : 0 < D 1 0 := by
    have pos : 0 < LinearMap.det D.toLinearMap := (sameDirection A.c B.c overlap).1.mpr equal
    rw [scalarLine]
    simpa using pos
  have derivative : HasDerivWithinAt f (D 1 0) (Ioi A.a) A.a := by
    have diff := ((p218_l35 A.c B.c) _ overlap).differentiableWithinAt (by simp)
    have comp := diff.hasFDerivWithinAt.comp_hasDerivWithinAt A.a
      ((lineDerivative A.a).hasDerivWithinAt (s := param ⁻¹' Overlap A.c B.c))
      (mapsTo_preimage _ _)
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp_hasDerivWithinAt
      A.a comp).mono_of_mem_nhdsWithin (near.mono (fun _ h => h.2))
  have lower := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp derivative
  have upper := derivative.continuousWithinAt (gt_mem_nhds (startValue.trans_lt B.lt))
  obtain ⟨t,⟨ht,shared⟩,up,down⟩ := (near.and ((lower.eventually (lt_mem_nhds positive)).and
    (show ∀ᶠ t in 𝓝[>] A.a, f t < B.b from upper))).exists
  rw [slope_pos_iff_of_le ht.1.le,startValue] at up
  refine ⟨A.path t,⟨t,ht,rfl⟩,f t,⟨up,down⟩,?_⟩
  change B.c.φ (param (B.c.back (A.path t) 0)) = A.path t
  rw [param_eq]
  exact B.c.right shared.2

lemma sameEnd (same : A.start = B.start) : A.path A.b = B.path B.b := by
  have startEq : A.path A.a = B.path B.a := congrArg Prod.fst same
  obtain ⟨t,ht,eq⟩ := A.closedIncluded B (A.meet B same)
    (show A.path A.b ∈ A.closedArc from ⟨_,right_mem_Icc.mpr A.lt.le,rfl⟩)
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,← startEq] at eq
    exact (A.endsDistinct eq).elim
  rcases ht.2.eq_or_lt with e|e
  · rwa [e,eq_comm] at eq
  exact (B.clear t ⟨h,e⟩ (show B.path t ∈ K by rw [eq]; exact A.last)).elim

/-- The two unit directions agree or differ by sign at every point
of the shared arc. Their distance is therefore zero or two, so it
cannot change along the arc. -/
lemma sameFinalDirection (same : A.start = B.start) :
    direction A.c (A.path A.b) = direction B.c (A.path A.b) := by
  have maps : MapsTo A.path (Icc A.a A.b) (M ∩ B.c.W) := by
    intro t ht
    obtain ⟨u,hu,eq⟩ := A.closedIncluded B (A.meet B same) ⟨t,ht,rfl⟩
    rw [← eq]
    exact B.within hu
  let gap (t) := ‖direction A.c (A.path t) - direction B.c (A.path t)‖
  have cont : ContinuousOn gap (Icc A.a A.b) :=
    (((directionContinuous A.c).comp A.segmentContinuous (fun _ h => A.within h)).sub
      ((directionContinuous B.c).comp A.segmentContinuous maps)).norm
  have discrete (t) (ht : t ∈ Icc A.a A.b) : gap t = 0 ∨ gap t = 2 := by
    rcases compare A.c B.c (A.within ht) (maps ht) with agrees|opposed
    · left
      simp [gap,agrees]
    right
    unfold gap
    rw [← neg_eq_iff_eq_neg.mpr opposed,sub_neg_eq_add,← two_smul ℝ,norm_smul,unit A.c (A.within ht)]
    norm_num
  have initial : gap A.a = 0 := by
    have point : A.path A.a = B.path B.a := congrArg Prod.fst same
    have agrees : direction A.c (A.path A.a) = direction B.c (B.path B.a) :=
      congrArg Prod.snd same
    rw [← point] at agrees
    simp [gap,agrees]
  have final := right_mem_Icc.mpr A.lt.le
  rcases discrete _ final with zero|two
  · exact sub_eq_zero.mp (norm_eq_zero.mp zero)
  obtain ⟨t,ht,one⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr A.lt.le) final cont (show (1 : ℝ) ∈ Icc (gap A.a) (gap A.b) by
      rw [initial,two]; norm_num)
  rcases discrete t ht with h|h <;> linarith

/-- The reverse interval is traversed by reflecting the parameter. -/
def reflectedStep (A : Step M K) : Step M K where
  c := reverse A.c
  a := -A.b
  b := -A.a
  lt := neg_lt_neg A.lt
  valid := by
    intro t ht
    have valid := A.valid (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨valid.1,(reflected A.c.model _).mpr valid.2⟩
  first := by
    change A.c.φ (-param (-A.b)) ∈ K
    rw [show -param (-A.b) = param A.b by ext i; simp [param]]
    exact A.last
  last := by
    change A.c.φ (-param (-A.a)) ∈ K
    rw [show -param (-A.a) = param A.a by ext i; simp [param]]
    exact A.first
  clear := fun t ht => A.clear (-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩

lemma reversedStart : A.reflectedStep.start = A.finish := by
  have point : A.reflectedStep.path A.reflectedStep.a = A.path A.b := by
    change A.c.φ (-param (-A.b)) = _
    rw [show -param (-A.b) = param A.b by ext i; simp [param]]
    rfl
  rw [start,point,finish]
  exact Prod.ext rfl (reverseDirection A.c (A.within (right_mem_Icc.mpr A.lt.le)))

lemma reversedFinish : A.reflectedStep.finish = A.start := by
  have point : A.reflectedStep.path A.reflectedStep.b = A.path A.a := by
    change A.c.φ (-param (-A.a)) = _
    rw [show -param (-A.a) = param A.a by ext i; simp [param]]
    rfl
  rw [finish,point,start]
  exact Prod.ext rfl ((congrArg Neg.neg (reverseDirection A.c
    (A.within (left_mem_Icc.mpr A.lt.le)))).trans (neg_neg _))

end Step

/-- Pair the directions pointing into each unmarked interval. -/
def joins (M K : Set (R n)) (u v : R n × R n) :=
  ∃ A : Step M K, A.start = u ∧ A.finish = v

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Curve

namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Curve

/-- For the supplied proof of curve orientability, with an arbitrary
set of marked points, the consecutive arcs pair their incident
directions. Each direction has at most one partner. -/
theorem p218_l38_arcs {n : ℕ} (M K : Set (R n)) :
    (∀ ⦃u v⦄, joins M K u v → joins M K v u) ∧
    ∀ ⦃u v w⦄, joins M K u v → joins M K u w → v = w := by
  constructor
  · rintro _ _ ⟨A,rfl,rfl⟩
    exact ⟨A.reflectedStep,A.reversedStart,A.reversedFinish⟩
  rintro _ _ _ ⟨A,rfl,rfl⟩ ⟨B,same,rfl⟩
  have endEq := A.sameEnd B same.symm
  have dir := A.sameFinalDirection B same.symm
  unfold Step.finish
  rw [dir,endEq]

abbrev UniqueCurveNeighbor := @p218_l38_arcs

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
