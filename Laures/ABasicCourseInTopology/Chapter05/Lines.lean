import Laures.ABasicCourseInTopology.Chapter05.Grassmann
import Mathlib.Analysis.Normed.Module.Ball.Action

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter05
open Set Topology Projectivization

variable {K : Type*} [RCLike K] {n : ℕ}

abbrev UnitVectors (K : Type*) [RCLike K] (n : ℕ) := Metric.sphere (0 : Coord K n) 1
abbrev Directions (K : Type*) [RCLike K] (n : ℕ) := Projectivization K (Coord K n)

local instance directionTopology : TopologicalSpace (Directions K n) :=
  Chapter02.lineTopology K (Coord K n)

def p101_l15 (x : UnitVectors K n) : Directions K n :=
  mk K x.val (ne_zero_of_mem_unit_sphere x)
abbrev HomogeneousCoordinates := @p101_l15

theorem p101_l20 :
    IsQuotientMap (mk' K : {v : Coord K n // v ≠ 0} → Directions K n) ∧
      ∀ x y : {v : Coord K n // v ≠ 0},
        mk' K x = mk' K y ↔ ∃ a : Kˣ, a • y.val = x.val :=
  ⟨Chapter02.lineProjection K _,fun x y => mk_eq_mk_iff K _ _ _ _⟩
abbrev NonzeroVectorQuotient := @p101_l20

theorem unitProjection : IsQuotientMap (p101_l15 (K := K) (n := n)) := by
  let P := {v : Coord K n // v ≠ 0}
  let c : P → K := fun x => ((‖x.val‖⁻¹ : ℝ) : K)
  let r : P → UnitVectors K n := fun x => ⟨c x • x.val, by
    apply mem_sphere_zero_iff_norm.mpr
    rw [norm_smul,show ‖c x‖ = ‖x.val‖⁻¹ from
      (RCLike.norm_ofReal _).trans (abs_of_nonneg (by positivity)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr x.property)]⟩
  have hc : Continuous c := RCLike.continuous_ofReal.comp
    (continuous_subtype_val.norm.inv₀ (fun x : P => norm_ne_zero_iff.mpr x.property))
  have hr : Continuous r := (hc.smul continuous_subtype_val).subtype_mk _
  have hq := (p101_l20 (K := K) (n := n)).1
  refine IsQuotientMap.of_comp hr
    (hq.continuous.comp (continuous_subtype_val.subtype_mk
      (fun x : UnitVectors K n => ne_zero_of_mem_unit_sphere x))) ?_
  rw [show p101_l15 ∘ r = mk' K from funext fun x =>
    (mk_eq_mk_iff' K _ _ _ _).mpr ⟨c x,rfl⟩]
  exact hq

-- `n` coordinates give projective dimension `n - 1` because of Errata Laures-013.
theorem p101_l16 (x y : UnitVectors K n) :
    p101_l15 x = p101_l15 y ↔ ∃ a : Metric.sphere (0 : K) 1, a • y = x := by
  rw [p101_l15,p101_l15,mk_eq_mk_iff']
  constructor
  · rintro ⟨a,ha⟩
    have h : ‖a‖ = 1 := by
      simpa [norm_smul,mem_sphere_zero_iff_norm.mp x.property,
        mem_sphere_zero_iff_norm.mp y.property] using congrArg norm ha
    exact ⟨⟨a,mem_sphere_zero_iff_norm.mpr h⟩,Subtype.ext ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,congrArg Subtype.val ha⟩
abbrev UnitPhaseCriterion := @p101_l16

theorem p101_l14 (n : ℕ) :
    ∃ e : OrbitSpace (Metric.sphere (0 : ℂ) 1) (UnitVectors ℂ (n+1)) ≃ₜ
      Chapter02.ComplexProjective n, ∀ x, e (project _ x) = p101_l15 x :=
  orbitHomeo _ unitProjection p101_l16
abbrev ComplexSphereQuotient := p101_l14

theorem p101_l26 (n : ℕ) :
    ∃ e : OrbitSpace (Metric.sphere (0 : ℝ) 1) (UnitVectors ℝ (n+1)) ≃ₜ
      Chapter02.RealProjective n, ∀ x, e (project _ x) = p101_l15 x :=
  orbitHomeo _ unitProjection p101_l16
abbrev RealSphereQuotient := p101_l26

theorem p101_l22 : CompactSpace (Directions K n) := unitProjection.surjective.compactSpace
  unitProjection.continuous
abbrev CompactProjective := @p101_l22

def p101_l11 (K : Type*) [RCLike K] (n : ℕ) : Directions K n ≃ₜ Planes K n 1 := by
  let e := equivSubmodule K (Coord K n)
  have h : Continuous e := by
    apply unitProjection.continuous_iff.mpr
    have he : e ∘ p101_l15 = frameSpan ∘ (oneFrameSphere (K := K) (n := n)).symm := by
      funext x
      apply Subtype.ext
      change (mk K x.val _).submodule = Submodule.span K (range (fun _ : Fin 1 => x.val))
      rw [submodule_mk,Set.range_const]
    rw [he]
    exact p101_l04.continuous.comp oneFrameSphere.symm.continuous
  haveI := p101_l22 (K := K) (n := n)
  haveI := exercise_5_2_91_grassmann (K := K) (n := n) (k := 1)
  exact (isHomeomorph_iff_continuous_bijective.mpr ⟨h,e.bijective⟩).homeomorph e
abbrev ProjectiveGrassmannian := p101_l11

end Laures.ABasicCourseInTopology.Chapter05
