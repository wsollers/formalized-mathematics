import Zorich.MathematicalAnalysis2.Chapter09.HomeomorphismProblems
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Order.Interval.Set.IsoIoo
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.ProjIcc

namespace Zorich.MathematicalAnalysis2.Chapter09
noncomputable section
open Set Metric Real

-- PDF 51:3–5. Use an affine change of coordinates on the bounded interval.
private def rescaleInterval {a b : ℝ} (ordered : a < b) :
    Ioo (-1 : ℝ) 1 ≃ₜ Ioo a b where
  toFun x := ⟨(a + b + (b-a) * x.val) / 2, by
    have smaller := mul_lt_mul_of_pos_left x.property.1 (sub_pos.mpr ordered)
    have larger := mul_lt_mul_of_pos_left x.property.2 (sub_pos.mpr ordered)
    constructor <;> linarith⟩
  invFun y := ⟨(2 * y.val - a - b) / (b-a), by
    rw [mem_Ioo, lt_div_iff₀ (sub_pos.mpr ordered), div_lt_iff₀ (sub_pos.mpr ordered)]
    constructor <;> linarith [y.property.1, y.property.2]⟩
  left_inv x := by
    apply Subtype.ext
    dsimp
    field_simp [(sub_pos.mpr ordered).ne']
    ring
  right_inv y := by
    apply Subtype.ext
    dsimp
    field_simp [(sub_pos.mpr ordered).ne']
    ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop (disch := exact (sub_pos.mpr ordered).ne')

theorem p051_l03 {a b : ℝ} (ordered : a < b) : definition_9_6_6 ℝ (Ioo a b) :=
  ⟨(orderIsoIooNegOneOne ℝ).toHomeomorph.trans (rescaleInterval ordered)⟩

-- The line and the open interval are excluded from each of the three
-- compact types by the continuous-image theorem.
theorem p051_l04 {K : Type*} [TopologicalSpace K] [CompactSpace K] {a b : ℝ}
    (ordered : a < b) :
    ¬ definition_9_6_6 ℝ K ∧ ¬ definition_9_6_6 (Ioo a b) K := by
  have impossible : ¬ definition_9_6_6 ℝ K := by
    rintro ⟨h⟩
    have compact := theorem_9_6_2 (isCompact_univ : IsCompact (univ : Set K))
      h.symm.continuous.continuousOn
    rw [image_univ, h.symm.surjective.range_eq] at compact
    exact not_compactSpace_iff.mpr (inferInstanceAs (NoncompactSpace ℝ)) ⟨compact⟩
  exact ⟨impossible, fun h => impossible (p048_l43 (p051_l03 ordered) h)⟩

namespace HomeomorphismTypes

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Sphere (n : ℕ) := sphere (0 : Space (n+1)) 1
abbrev Torus := Circle × Circle

variable {n : ℕ}

local instance : Fact (Module.finrank ℝ (Space (n+1)) = n+1) := ⟨by simp [Space]⟩

private def chart (p : Sphere n) : OpenPartialHomeomorph (Sphere n) (Space n) :=
  stereographic' n p

private theorem source (p : Sphere n) : (chart p).source = {p}ᶜ := by
  unfold chart
  exact stereographic'_source _

private theorem target (p : Sphere n) : (chart p).target = univ := by
  unfold chart
  exact stereographic'_target _

private theorem inverseContinuous (p : Sphere n) : Continuous (chart p).symm := by
  have continuous := (chart p).continuousOn_symm
  rwa [target, continuousOn_univ] at continuous

-- Delete the midpoint. The punctured sphere is parametrized by a
-- Euclidean space, so an image containing both endpoints cannot miss it.
theorem segmentNotSphere {a b : ℝ} (ordered : a ≤ b) :
    ¬ definition_9_6_6 (Icc a b) (Sphere n) := by
  rintro ⟨h⟩
  rcases ordered.eq_or_lt with rfl | ordered
  · let point : Icc a a := ⟨a, le_rfl, le_rfl⟩
    let pole := h point
    have avoids := (chart pole).map_target (show (0 : Space n) ∈ (chart pole).target by
      rw [target]
      trivial)
    rw [source] at avoids
    apply avoids
    change (chart pole).symm 0 = h point
    apply h.symm.injective
    rw [h.symm_apply_apply]
    have bounds := (h.symm ((chart pole).symm 0)).property
    exact Subtype.ext (le_antisymm bounds.2 bounds.1)
  let mid : Icc a b := ⟨(a+b)/2, by constructor <;> linarith⟩
  let pole := h mid
  let height : Space n → ℝ := fun x => (h.symm ((chart pole).symm x)).val
  have continuous : Continuous height :=
    continuous_subtype_val.comp (h.symm.continuous.comp (inverseContinuous pole))
  have reached (x : Icc a b) (different : x ≠ mid) : x.val ∈ range height := by
    have inside : h x ∈ (chart pole).source := by
      rw [source]
      exact fun same => different (h.injective same)
    exact ⟨chart pole (h x), by simp [height, (chart pole).left_inv inside]⟩
  obtain ⟨x, first⟩ := reached ⟨a, left_mem_Icc.mpr ordered.le⟩ (by
    intro same
    have equality : a = (a+b)/2 := congrArg Subtype.val same
    linarith)
  obtain ⟨y, last⟩ := reached ⟨b, right_mem_Icc.mpr ordered.le⟩ (by
    intro same
    have equality : b = (a+b)/2 := congrArg Subtype.val same
    linarith)
  have between : mid.val ∈ Icc (height x) (height y) := by rw [first, last]; exact mid.property
  obtain ⟨z, value⟩ := intermediate_value_univ x y continuous between
  have hits : (chart pole).symm z = pole := by
    apply h.symm.injective
    rw [show pole = h mid from rfl, h.symm_apply_apply]
    exact Subtype.ext value
  have avoids := (chart pole).map_target (show z ∈ (chart pole).target by rw [target]; trivial)
  rw [source] at avoids
  exact avoids hits

-- A continuous retraction onto a circle would lift to a real argument.
-- On composing with exp this argument must equal the identity, but it
-- is periodic. This distinguishes both the line and the plane from
-- spaces admitting a circle as a retract.
private theorem noCircleRetract {E : Type*} [TopologicalSpace E]
    [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
    (i : Circle → E) (g : E → Circle) (inclusion : Continuous i)
    (projection : Continuous g) (inverse : Function.LeftInverse g i) : False := by
  obtain ⟨arg, ⟨base, lift⟩, _⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨g, projection⟩ (i 1) 0 (Circle.exp_zero.trans (inverse 1).symm)
  let angle : ℝ → ℝ := fun t => arg (i (Circle.exp t))
  have continuous : Continuous angle := arg.continuous.comp (inclusion.comp Circle.exp.continuous)
  have recovers : Circle.exp ∘ angle = Circle.exp ∘ id := by
    funext t
    exact (congrFun lift (i (Circle.exp t))).trans (inverse _)
  have same : angle = id := Circle.isCoveringMap_exp.eq_of_comp_eq continuous
    continuous_id recovers 0 (by simpa [angle] using base)
  have periodic : angle (2 * π) = angle 0 := by simp [angle]
  rw [same, id_eq, id_eq] at periodic
  exact two_pi_pos.ne' periodic

-- A torus retracts to its first circle. Extend the inverse along the
-- projection from the line onto the segment.
theorem segmentNotTorus {a b : ℝ} (ordered : a ≤ b) :
    ¬ definition_9_6_6 (Icc a b) Torus := by
  rintro ⟨h⟩
  apply noCircleRetract (fun z => (h.symm (z, 1)).val)
    (fun t => (h (projIcc a b ordered t)).1)
  · exact continuous_subtype_val.comp
      (h.symm.continuous.comp (continuous_id.prodMk continuous_const))
  · exact continuous_fst.comp (h.continuous.comp continuous_projIcc)
  intro z
  simp

-- Remove a point off the chosen circle of the torus. If the torus
-- were a sphere, stereographic projection would give a circle retract
-- of a Euclidean space.
theorem sphereNotTorus : ¬ definition_9_6_6 (Sphere n) Torus := by
  rintro ⟨h⟩
  have distinct : (-1 : Circle) ≠ 1 := by
    intro same
    have equality := congrArg (fun z : Circle => (z : ℂ)) same
    norm_num at equality
  let pole := h.symm (1, -1)
  let equator := fun z : Circle => h.symm (z, 1)
  have inside (z : Circle) : equator z ∈ (chart pole).source := by
    rw [source]
    intro same
    exact distinct (congrArg Prod.snd (h.symm.injective same)).symm
  apply noCircleRetract (fun z => chart pole (equator z))
    (fun x => (h ((chart pole).symm x)).1)
  · exact (chart pole).continuousOn.comp_continuous
      (h.symm.continuous.comp (continuous_id.prodMk continuous_const)) inside
  · exact continuous_fst.comp (h.continuous.comp (inverseContinuous pole))
  intro z
  dsimp only
  rw [(chart pole).left_inv (inside z)]
  exact congrArg Prod.fst (h.apply_symm_apply (z, 1))

end HomeomorphismTypes

open HomeomorphismTypes

-- PDF 51:3–5. The ten unordered pairs, with independent choices of
-- the open and closed intervals and arbitrary unit sphere dimension.
theorem exercise_9_6_3 (n : ℕ) {a b c d : ℝ} (opened : a < b) (closed : c ≤ d) :
    definition_9_6_6 ℝ (Ioo a b) ∧
    (¬ definition_9_6_6 ℝ (Icc c d) ∧ ¬ definition_9_6_6 (Ioo a b) (Icc c d)) ∧
    (¬ definition_9_6_6 ℝ (Sphere n) ∧ ¬ definition_9_6_6 (Ioo a b) (Sphere n)) ∧
    (¬ definition_9_6_6 ℝ Torus ∧ ¬ definition_9_6_6 (Ioo a b) Torus) ∧
    ¬ definition_9_6_6 (Icc c d) (Sphere n) ∧ ¬ definition_9_6_6 (Icc c d) Torus ∧
    ¬ definition_9_6_6 (Sphere n) Torus :=
  ⟨p051_l03 opened, p051_l04 opened, p051_l04 opened, p051_l04 opened,
    segmentNotSphere closed, segmentNotTorus closed, sphereNotTorus⟩

abbrev LineHomeomorphicToOpenInterval := @p051_l03
abbrev CompactSpacesDifferFromLineAndOpenInterval := @p051_l04
abbrev LineIntervalsSphereAndTorus := @exercise_9_6_3

end
end Zorich.MathematicalAnalysis2.Chapter09
