import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Charts
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Analysis.Convex.Topology

/-!
# The manifold structure supplied by embedded patches

On p. 217 Lebl explains how the inverses of the local parametrizations
give charts. We use the topology already present on the subtype M.
One half-space model suffices, including for patches centered at
interior points. Transition smoothness comes from the book's
argument on p. 218.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped Topology ContDiff Manifold
namespace AbstractCharts
variable {k n : ℕ} {M : Set (R n)}

/-- The last coordinate is nonnegative. In dimension zero the condition
is vacuous. -/
def half (k : ℕ) := {x : R k | ∀ i, i.val + 1 = k → 0 ≤ x i}

-- Clamp the last coordinate only. This continuous retraction supplies
-- the total inverse map for the model with corners.
def retract (x : R k) : half k :=
  ⟨fun i => if i.val + 1 = k then max (x i) 0 else x i,
    fun i hi => by simp [hi]⟩

lemma fixed {x : R k} (member : x ∈ half k) : (retract x).val = x := by
  ext i
  by_cases last : i.val + 1 = k
  · simp [retract,last,max_eq_left (member i last)]
  simp [retract,last]

lemma continuousRetract : Continuous (retract (k := k)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases last : i.val + 1 = k
  · simp only [last,if_true]
    exact (continuous_apply i).max continuous_const
  simp only [last,if_false]
  exact continuous_apply i

lemma convexHalf : Convex ℝ (half k) := by
  intro x hx y hy a b ha hb _ i last
  exact add_nonneg (mul_nonneg ha (hx i last)) (mul_nonneg hb (hy i last))

lemma inside : (fun _ : Fin k => (1:ℝ)) ∈ interior (half k) := by
  rw [mem_interior_iff_mem_nhds]
  have all : ∀ᶠ x : R k in 𝓝 (fun _ => 1), ∀ i, 0 < x i :=
    eventually_all.mpr fun i => (isOpen_lt (continuous_const (y := (0:ℝ)))
      (continuous_apply i)).mem_nhds (show (0:ℝ) < 1 from one_pos)
  exact all.mono fun x hx i _ => (hx i).le

def model (k : ℕ) : ModelWithCorners ℝ (R k) (half k) :=
  ModelWithCorners.ofConvexRange
    { toFun := Subtype.val
      invFun := retract
      source := univ
      target := half k
      map_source' := fun x _ => x.property
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun x _ => Subtype.ext (fixed x.property)
      right_inv' := fun _ hx => fixed hx }
    rfl convexHalf continuous_subtype_val continuousRetract ⟨_,inside⟩

/-- Near x use a translation into the open half-space for a full
chart, the identity for an upper chart and reflection for a terminal
chart on a curve. -/
lemma normalize (m : Model k) (x : R k) :
    ∃ (e : R k ≃ₜ R k) (T : Set (R k)), IsOpen T ∧ x ∈ T ∧
      ContDiff ℝ ∞ e ∧ ContDiff ℝ ∞ e.symm ∧
      ∀ y ∈ T, y ∈ m.region ↔ e y ∈ half k := by
  cases m with
  | full k =>
    let v : R k := fun i => 1 - x i
    let e := Homeomorph.addRight v
    refine ⟨e,e ⁻¹' interior (half k),isOpen_interior.preimage e.continuous,?_,?_,?_,?_⟩
    · have eq : e x = fun _ => 1 := by
        ext i
        change x i + (1-x i) = 1
        ring
      exact show e x ∈ interior (half k) by rw [eq]; exact inside
    · exact contDiff_id.add contDiff_const
    · exact contDiff_id.sub contDiff_const
    exact fun _ hy => ⟨fun _ => interior_subset hy,fun _ => mem_univ _⟩
  | upper k =>
    refine ⟨Homeomorph.refl _,univ,isOpen_univ,mem_univ _,contDiff_id,contDiff_id,?_⟩
    intro y _
    change 0 ≤ y (Fin.last k) ↔ ∀ i, i.val+1 = k+1 → 0 ≤ y i
    constructor
    · intro last i hi
      rwa [show i = Fin.last k from Fin.ext (Nat.succ.inj hi)]
    exact fun h => h (Fin.last k) rfl
  | terminal =>
    refine ⟨Homeomorph.neg _,univ,isOpen_univ,mem_univ _,contDiff_id.neg,contDiff_id.neg,?_⟩
    intro y _
    change y 0 ≤ 0 ↔ ∀ i : Fin 1, i.val+1 = 1 → 0 ≤ -y i
    exact ⟨fun h i _ => by rw [Subsingleton.elim i 0]; exact neg_nonneg.mpr h,
      fun h => neg_nonneg.mp (h 0 rfl)⟩

/-- An ambient change of parameter e with the local region agreement
needed on an open set T. All such adjustments are admitted. -/
structure Adjusted (M : Set (R n)) (k : ℕ) where
  original : Patch M k
  point : M
  e : R k ≃ₜ R k
  T : Set (R k)
  opened : IsOpen T
  forward : ContDiff ℝ ∞ e
  backward : ContDiff ℝ ∞ e.symm
  agrees : ∀ y ∈ T, y ∈ original.model.region ↔ e y ∈ half k

namespace Adjusted
variable (a : Adjusted M k)

def window := {y : M | y.val ∈ a.original.W ∧ a.original.back y.val ∈ a.T}
def coordinates := {x : half k | a.e.symm x.val ∈ a.original.V ∩ a.T}

def out (y : M) := retract (a.e (a.original.back y.val))

def param (x : half k) := a.original.φ (a.e.symm x.val)

-- The total inverse is only used on the chart target. There its value
-- is exactly the old parametrization evaluated at the old coordinates.
def back (x : half k) : M := by
  classical
  exact if present : a.param x ∈ M then ⟨a.param x,present⟩ else a.point

lemma inSource {x : half k} (hx : x ∈ a.coordinates) :
    a.e.symm x.val ∈ source a.original :=
  ⟨hx.1,(a.agrees _ hx.2).mpr (by rw [Homeomorph.apply_symm_apply]; exact x.property)⟩

lemma back_eq {x : half k} (hx : x ∈ a.coordinates) : (a.back x).val = a.param x := by
  have present : a.param x ∈ M := (a.original.into (a.inSource hx)).1
  simp [back,present]

lemma out_eq {y : M} (hy : y ∈ a.window) :
    (a.out y).val = a.e (a.original.back y.val) :=
  fixed ((a.agrees _ hy.2).mp (a.original.onto ⟨y.property,hy.1⟩).2)

lemma maps_out {y : M} (hy : y ∈ a.window) : a.out y ∈ a.coordinates := by
  change a.e.symm (a.out y).val ∈ a.original.V ∩ a.T
  rw [a.out_eq hy,Homeomorph.symm_apply_apply]
  exact ⟨(a.original.onto ⟨y.property,hy.1⟩).1,hy.2⟩

lemma maps_back {x : half k} (hx : x ∈ a.coordinates) : a.back x ∈ a.window := by
  change (a.back x).val ∈ a.original.W ∧ a.original.back (a.back x).val ∈ a.T
  rw [a.back_eq hx,param,a.original.left (a.inSource hx)]
  exact ⟨(a.original.into (a.inSource hx)).2,hx.2⟩

def chart : OpenPartialHomeomorph M (half k) where
  toFun := a.out
  invFun := a.back
  source := a.window
  target := a.coordinates
  map_source' := fun _ hy => a.maps_out hy
  map_target' := fun _ hx => a.maps_back hx
  left_inv' := by
    intro y hy
    apply Subtype.ext
    rw [a.back_eq (a.maps_out hy),param,a.out_eq hy,Homeomorph.symm_apply_apply]
    exact a.original.right ⟨y.property,hy.1⟩
  right_inv' := by
    intro x hx
    apply Subtype.ext
    rw [a.out_eq (a.maps_back hx),a.back_eq hx,param,a.original.left (a.inSource hx),
      Homeomorph.apply_symm_apply]
  open_source := by
    have cont : ContinuousOn (a.original.back ∘ Subtype.val) {y : M | y.val ∈ a.original.W} :=
      a.original.backCont.comp continuous_subtype_val.continuousOn (fun y hy => ⟨y.property,hy⟩)
    exact cont.isOpen_inter_preimage (a.original.openW.preimage continuous_subtype_val) a.opened
  open_target :=
    (a.original.openV.inter a.opened).preimage (a.e.symm.continuous.comp continuous_subtype_val)
  continuousOn_toFun := by
    exact continuousRetract.comp_continuousOn (a.e.continuous.comp_continuousOn
      (a.original.backCont.comp continuous_subtype_val.continuousOn (fun y hy => ⟨y.property,hy.1⟩)))
  continuousOn_invFun := by
    apply Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    have cont : ContinuousOn a.original.φ (source a.original) := fun _ hx =>
      (a.original.smooth _ hx).continuousAt.continuousWithinAt
    exact (cont.comp (a.e.symm.continuous.comp continuous_subtype_val).continuousOn
      (fun _ hx => a.inSource hx)).congr (fun _ hx => a.back_eq hx)

-- On the actual overlap the model retraction acts as the identity.
-- The change of coordinates is b.e composed with the original
-- transition and the inverse of a.e.
lemma compatible (b : Adjusted M k) :
    ContDiffOn ℝ ∞ (model k ∘ (a.chart.symm ≫ₕ b.chart) ∘ (model k).symm)
      ((model k).symm ⁻¹' (a.chart.symm ≫ₕ b.chart).source ∩ range (model k)) := by
  let S := (model k).symm ⁻¹' (a.chart.symm ≫ₕ b.chart).source ∩ range (model k)
  have data (x : R k) (hx : x ∈ S) :
      a.e.symm x ∈ Overlap a.original b.original ∧
      (model k ∘ (a.chart.symm ≫ₕ b.chart) ∘ (model k).symm) x =
        b.e (Transition a.original b.original (a.e.symm x)) := by
    let u := (model k).symm x
    have cancel : u.val = x := (model k).right_inv hx.2
    have here : u ∈ a.coordinates := hx.1.1
    have there : a.back u ∈ b.window := hx.1.2
    have value : (a.back u).val = a.original.φ (a.e.symm x) := by
      rw [a.back_eq here,param,cancel]
    constructor
    · have member := a.inSource here
      rw [cancel] at member
      refine ⟨member,?_⟩
      change a.original.φ (a.e.symm x) ∈ M ∩ b.original.W
      rw [← value]
      exact ⟨(a.back u).property,there.1⟩
    change (b.out (a.back u)).val = b.e (b.original.back (a.original.φ (a.e.symm x)))
    rw [b.out_eq there,value]
  have smooth := (p218_l35 a.original b.original).comp a.backward.contDiffOn
    (show MapsTo a.e.symm S (Overlap a.original b.original) from fun x hx => (data x hx).1)
  exact (b.forward.comp_contDiffOn smooth).congr (fun x hx => (data x hx).2)

lemma interior_iff {p : M} (whereAt : p ∈ a.window) :
    model k (a.chart p) ∈ interior (range (model k)) ↔ p.val ∉ Boundary M k := by
  let x := a.original.back p.val
  have member : x ∈ source a.original := a.original.onto ⟨p.property,whereAt.1⟩
  have right : a.original.φ x = p.val := a.original.right ⟨p.property,whereAt.1⟩
  have criterion := boundary_in_chart a.original member
  rw [right] at criterion
  have image : range (model k) = half k := Subtype.range_val
  change (a.out p).val ∈ interior (range (model k)) ↔ _
  rw [a.out_eq whereAt,image,mem_interior_iff_mem_nhds,← a.e.map_nhds_eq,Filter.mem_map,
    criterion,not_not]
  constructor
  · intro near
    filter_upwards [near,a.opened.mem_nhds whereAt.2,a.original.openV.mem_nhds member.1]
      with y hy fit inside
    exact ⟨inside,(a.agrees y fit).mpr hy⟩
  intro near
  filter_upwards [near,a.opened.mem_nhds whereAt.2] with y hy fit
  exact (a.agrees y fit).mp hy.2

end Adjusted

lemma covers (embedded : EmbeddedWithBoundary M k) (p : M) :
    ∃ a : Adjusted M k, p ∈ a.window := by
  obtain ⟨c,whereAt⟩ := embedded p p.property
  obtain ⟨e,T,opened,member,forward,backward,agrees⟩ := normalize c.model (c.back p.val)
  exact ⟨⟨c,p,e,T,opened,forward,backward,agrees⟩,whereAt,member⟩

@[reducible] def charts (embedded : EmbeddedWithBoundary M k) : ChartedSpace (half k) M where
  atlas := range (Adjusted.chart (M := M) (k := k))
  chartAt p := (covers embedded p).choose.chart
  mem_chart_source p := (covers embedded p).choose_spec
  chart_mem_atlas _ := mem_range_self _

end AbstractCharts
open AbstractCharts

/-- Every embedded submanifold with boundary admits a smooth manifold
structure in its relative topology. Its intrinsic boundary agrees with
the boundary computed by the charts of Definition C.1. -/
theorem p217_l34 {n k : ℕ} {M : Set (R n)} (embedded : EmbeddedWithBoundary M k) :
    letI := charts embedded
    IsManifold (model k) ∞ M ∧
      (model k).boundary M = Subtype.val ⁻¹' Boundary M k := by
  letI := charts embedded
  constructor
  · apply isManifold_of_contDiffOn
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    exact a.compatible b
  ext p
  change (model k).IsBoundaryPoint p ↔ p.val ∈ Boundary M k
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint]
  have criterion := (covers embedded p).choose.interior_iff (covers embedded p).choose_spec
  exact (not_congr criterion).trans not_not

abbrev EmbeddedAbstractManifold := @p217_l34

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
