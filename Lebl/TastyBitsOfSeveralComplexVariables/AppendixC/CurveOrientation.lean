import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.FiniteDirections

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped Topology ContDiff

namespace Curve
variable {n : ℕ} {M : Set (R n)}

/-- A choice alternates under reversal and is constant along any
one chart interval. This is a condition on pairs of values. -/
structure Choice (M : Set (R n)) where
  value : Node n → Bool
  flip : ∀ x, turn x ≠ x → value (turn x) = !(value x)
  interval : ∀ (c : Patch M 1) (a b : ℝ), a < b →
    (∀ t ∈ Icc a b, param t ∈ source c) → value (node c a) = value (node c b)

/-- Take a cluster point of choices indexed by all finite sets of
marks, ordered by inclusion. A neighborhood of the cluster point
can fix both endpoint values while we require both ends to be marked. -/
theorem globalChoice (M : Set (R n)) : Nonempty (Choice M) := by
  classical
  choose assignment flip interval using fun s : Finset (R n) => p218_l38_finite M s.finite_toSet
  obtain ⟨value,_,cluster⟩ := isCompact_univ.exists_mapClusterPt
    (f := atTop) (u := assignment) (by simp)
  have fixed (x : Node n) : ∀ᶠ w in 𝓝 value, w x = value x :=
    (continuous_apply x).continuousAt.preimage_mem_nhds
      ((isOpen_discrete ({value x} : Set Bool)).mem_nhds (mem_singleton _))
  refine ⟨⟨value,?_,?_⟩⟩
  · intro x nx
    obtain ⟨s,first,second⟩ := (cluster.frequently ((fixed (turn x)).and (fixed x))).exists
    rw [← first,← second,flip s x nx]
  intro c a b lt valid
  have occurs := cluster.frequently ((fixed (node c a)).and (fixed (node c b)))
  let K : Finset (R n) := {c.φ (param a),c.φ (param b)}
  obtain ⟨s,⟨left,right⟩,larger⟩ := (occurs.and_eventually (eventually_ge_atTop K)).exists
  rw [← left,← right]
  apply interval s c a b lt valid
  · exact larger (show c.φ (param a) ∈ K by simp [K])
  · exact larger (show c.φ (param b) ∈ K by simp [K])

lemma intervalInModel (m : Model 1) {a b t : ℝ} (left : param a ∈ m.region)
    (right : param b ∈ m.region) (between : t ∈ Icc a b) : param t ∈ m.region := by
  cases m with
  | full => exact mem_univ _
  | upper => exact show 0 ≤ t from le_trans left between.1
  | terminal => exact show t ≤ 0 from le_trans between.2 right

namespace Choice
variable (s : Choice M) (c d : Patch M 1) {p : R n}

lemma orientationAt (hp : p ∈ M ∩ c.W) :
    s.value (node c (c.back p 0)) = s.value (p,direction c p) := by
  rw [node,param_eq,c.right hp]

/-- In a small interval of the parameter line, intersected with
either ray when necessary, the sign is constant. -/
lemma locallyConstant (hp : p ∈ M ∩ c.W) :
    ∀ᶠ q in 𝓝[M ∩ c.W] p, s.value (q,direction c q) = s.value (p,direction c p) := by
  let a := c.back p 0
  have inside : param a ∈ source c := by
    unfold a
    rw [param_eq]
    exact c.onto hp
  obtain ⟨l,u,ha,window⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((lineDerivative a).continuousAt.preimage_mem_nhds (c.openV.mem_nhds inside.1))
  have inverse : ContinuousWithinAt (fun q => c.back q 0) (M ∩ c.W) p :=
    (continuous_apply 0).continuousAt.comp_continuousWithinAt (c.backCont p hp)
  filter_upwards [inverse (Ioo_mem_nhds ha.1 ha.2),self_mem_nhdsWithin] with q hq h
  rw [← s.orientationAt c h,← s.orientationAt c hp]
  let b := c.back q 0
  have valid : param b ∈ source c := by
    unfold b
    rw [param_eq]
    exact c.onto h
  change s.value (node c b) = s.value (node c a)
  have hb : b ∈ Ioo l u := hq
  rcases lt_trichotomy b a with lt|eq|gt
  · exact s.interval c b a lt (fun t ht =>
      ⟨window (ordConnected_Ioo.out hb ha ht),intervalInModel _ valid.2 inside.2 ht⟩)
  · rw [eq]
  exact (s.interval c a b gt (fun t ht =>
    ⟨window (ordConnected_Ioo.out ha hb ht),intervalInModel _ inside.2 valid.2 ht⟩)).symm

/-- Keep the chart direction when selected, and negate it otherwise.
Negating the input direction also flips the choice, so the result
will be independent of the chart used. -/
def tangent (p : R n) : R n :=
  if s.value (p,direction c p) then direction c p else -direction c p

lemma independent (hc : p ∈ M ∩ c.W) (hd : p ∈ M ∩ d.W) :
    s.tangent c p = s.tangent d p := by
  unfold tangent
  rcases compare c d hc hd with same|neg
  · rw [same]
  have nz : turn (p,direction d p) ≠ (p,direction d p) :=
    fun eq => opposite d hd (congrArg Prod.snd eq).symm
  have rev : s.value (p,-direction d p) = !(s.value (p,direction d p)) := s.flip _ nz
  rw [neg,rev,neg_neg]
  cases s.value (p,direction d p) <;> rfl

lemma tangentContinuous : ContinuousOn (s.tangent c) (M ∩ c.W) := by
  intro p hp
  have continuous := directionContinuous c p hp
  cases h : s.value (p,direction c p) with
  | true =>
    apply continuous.congr_of_eventuallyEq _ (by simp [tangent,h])
    filter_upwards [s.locallyConstant c hp] with q hq
    simp [tangent,hq,h]
  | false =>
    apply continuous.neg.congr_of_eventuallyEq _ (by simp [tangent,h])
    filter_upwards [s.locallyConstant c hp] with q hq
    simp [tangent,hq,h]

lemma field (s : Choice M) (curve : EmbeddedWithBoundary M 1) :
    ∃ v, ContinuousOn v M ∧ follows M v := by
  classical
  choose chart covers using curve
  let v (p : R n) := if h : p ∈ M then s.tangent (chart p h) p else 0
  have onChart (c : Patch M 1) : EqOn v (s.tangent c) (M ∩ c.W) := by
    intro p hp
    unfold v
    rw [dif_pos hp.1]
    exact s.independent _ c ⟨hp.1,covers p hp.1⟩ hp
  refine ⟨v,?_,?_⟩
  · intro p hp
    apply (continuousWithinAt_inter ((chart p hp).openW.mem_nhds (covers p hp))).mp
    exact ((s.tangentContinuous _).congr (onChart _)) p ⟨hp,covers p hp⟩
  intro c p hp
  rw [onChart c hp,tangent]
  split <;> simp

end Choice
end Curve

/-- Every embedded curve admits an orientation (p. 218, lines 37–40).
The supplied proof uses consistent choices on finite sets of marked
points. Compactness of the product of the two-point spaces makes
these choices simultaneously consistent on all chart intervals. -/
theorem p218_l38 {n : ℕ} {M : Set (R n)} (curve : EmbeddedWithBoundary M 1) :
    Orientable M 1 := by
  obtain ⟨choice⟩ := Curve.globalChoice M
  exact (p218_l38_direction curve).mpr (choice.field curve)

abbrev EveryCurveOrientable := @p218_l38

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
