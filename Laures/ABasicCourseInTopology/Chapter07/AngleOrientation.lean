import Laures.ABasicCourseInTopology.Chapter07.Lattice
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter07
open Chapter06 Filter Topology

namespace TorusAngles

abbrev Plane := ℝ × ℝ

def param (z : Torus) (u : Plane) : Torus := (z.1 * Wrap u.1,z.2 * Wrap u.2)

theorem charts (z : Torus) : IsLocalHomeomorph (param z) := by
  have pair : IsLocalHomeomorph (fun u : Plane => (Wrap u.1,Wrap u.2)) := by
    intro u
    obtain ⟨e,he,first⟩ := figure_6_6.isLocalHomeomorph u.1
    obtain ⟨f,hf,second⟩ := figure_6_6.isLocalHomeomorph u.2
    refine ⟨e.prod f,⟨he,hf⟩,?_⟩
    exact funext fun v => Prod.ext (congrFun first v.1) (congrFun second v.2)
  exact (Homeomorph.mulLeft z).isLocalHomeomorph.comp pair

-- Changing the center merely translates the angle coordinates on a sheet.
theorem translate (z : Torus) (u v : Plane) : param (param z u) v = param z (u + v) := by
  simp [param,wrap_add,mul_assoc]

def area (u v : Plane) : ℝ := u.1 * v.2 - u.2 * v.1

def Preserves (e : Torus ≃ₜ Torus) : Prop :=
  ∀ z : Torus, ∃ (F : Plane → Plane) (D : Plane →L[ℝ] Plane),
    F 0 = 0 ∧ (∀ᶠ u in 𝓝 0, param (e z) (F u) = e (param z u)) ∧
    HasFDerivAt F D 0 ∧ ∀ u v, 0 < area u v → 0 < area (D u) (D v)

private lemma wrapScale (n : ℤ) (t : ℝ) : Wrap (n * t) = Wrap t ^ n := by
  change AddCircle.homeomorphCircle one_ne_zero ((↑n * t : ℝ) : AddCircle (1 : ℝ)) =
    (AddCircle.homeomorphCircle one_ne_zero (t : AddCircle (1 : ℝ))) ^ n
  rw [← zsmul_eq_mul,AddCircle.coe_zsmul,AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_zsmul,AddCircle.homeomorphCircle_apply]

def lift (a b c d : ℤ) : Plane →L[ℝ] Plane :=
  let x := ContinuousLinearMap.fst ℝ ℝ ℝ
  let y := ContinuousLinearMap.snd ℝ ℝ ℝ
  ((a : ℝ) • x + (b : ℝ) • y).prod ((c : ℝ) • x + (d : ℝ) • y)

lemma lifts (a b c d : ℤ) (z : Torus) (u : Plane) :
    param (matrixMap a b c d z) (lift a b c d u) = matrixMap a b c d (param z u) := by
  apply Prod.ext
  · change (z.1^a * z.2^b) * Wrap (a * u.1 + b * u.2) =
      (z.1 * Wrap u.1)^a * (z.2 * Wrap u.2)^b
    rw [wrap_add,wrapScale,wrapScale,mul_zpow,mul_zpow]
    ac_rfl
  · change (z.1^c * z.2^d) * Wrap (c * u.1 + d * u.2) =
      (z.1 * Wrap u.1)^c * (z.2 * Wrap u.2)^d
    rw [wrap_add,wrapScale,wrapScale,mul_zpow,mul_zpow]
    ac_rfl

lemma signedArea (a b c d : ℤ) (u v : Plane) :
    area (lift a b c d u) (lift a b c d v) = ((a*d-b*c : ℤ) : ℝ) * area u v := by
  change (a * u.1 + b * u.2) * (c * v.1 + d * v.2) -
    (c * u.1 + d * u.2) * (a * v.1 + b * v.2) = _
  unfold area
  push_cast
  ring

end TorusAngles

open TorusAngles in
theorem p159_l14 (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1) :
    Preserves (p159_l05 a b c d h) ↔ 0 < a*d-b*c := by
  let e := p159_l05 a b c d h
  let A := TorusAngles.lift a b c d
  have formula (z : Torus) (u : Plane) : param (e z) (A u) = e (param z u) :=
    lifts a b c d z u
  constructor
  · intro preserves
    obtain ⟨F,D,center,agrees,deriv,positive⟩ := preserves 1
    obtain ⟨U,opened,contains,injective⟩ := (charts (e 1)).isLocallyInjective 0
    have same : F =ᶠ[𝓝 0] A := by
      filter_upwards [agrees,deriv.continuousAt.preimage_mem_nhds
        (opened.mem_nhds (show F 0 ∈ U by rw [center]; exact contains)),
        A.continuous.continuousAt.preimage_mem_nhds
          (opened.mem_nhds (show A 0 ∈ U by rw [map_zero]; exact contains))] with u eq hu hv
      exact injective hu hv (eq.trans (formula 1 u).symm)
    have unique : D = A := deriv.unique (A.hasFDerivAt.congr_of_eventuallyEq same)
    have sign := positive (1,0) (0,1) (by norm_num [area])
    rw [unique] at sign
    dsimp only [A] at sign
    rw [signedArea] at sign
    norm_num [area] at sign
    apply sub_pos.mpr
    exact_mod_cast sign
  intro positive z
  refine ⟨A,A,map_zero A,Eventually.of_forall (formula z),A.hasFDerivAt,?_⟩
  intro u v huv
  dsimp only [A]
  rw [signedArea]
  exact mul_pos (by exact_mod_cast positive) huv
abbrev TorusOrientationByDeterminant := p159_l14

namespace TorusAngles
open Lattice

-- The oriented fundamental parallelogram is the alternating pairing
-- of the two positive circle generators. This test needs no derivative.
def pairing (x y : Z × Z) : ℤ := x.1.toAdd * y.2.toAdd - x.2.toAdd * y.1.toAdd

def signOnLoops (g : LatticeAutomorphism) := a g * d g - b g * c g

lemma windingArea (g : LatticeAutomorphism) (x y : Z × Z) :
    pairing (g x) (g y) = signOnLoops g * pairing x y := by
  change pairing (g (pair x.1.toAdd x.2.toAdd)) (g (pair y.1.toAdd y.2.toAdd)) = _
  rw [columns,columns]
  have unwrap (n : ℤ) : (Multiplicative.ofAdd n).toAdd = n := rfl
  simp only [pairing,pair,unwrap,signOnLoops]
  ring

def PreservesPairing (e : Torus ≃ₜ Torus) (z : Torus) :=
  ∀ x y, pairing (windAt e z x) (windAt e z y) = pairing x y

theorem topologicalSign (e : Torus ≃ₜ Torus) (z : Torus) :
    PreservesPairing e z ↔ 0 < signOnLoops (windAt e z) := by
  let g := windAt e z
  let x := pair 1 0
  let y := pair 0 1
  have unit : pairing x y = 1 := by simp [x,y,pair,pairing]
  constructor
  · intro h
    have eq : pairing (g x) (g y) = pairing x y := h x y
    rw [windingArea,unit,mul_one] at eq
    change 0 < signOnLoops g
    rw [eq]
    decide
  intro pos u v
  have inverse := windingArea g.symm (g x) (g y)
  rw [g.symm_apply_apply,g.symm_apply_apply,windingArea,unit,mul_one] at inverse
  have isUnit : IsUnit (signOnLoops g) :=
    ⟨⟨signOnLoops g,signOnLoops g.symm,(mul_comm _ _).trans inverse.symm,inverse.symm⟩,rfl⟩
  have positive : 0 < signOnLoops g := pos
  have one : signOnLoops g = 1 := (Int.isUnit_iff.mp isUnit).resolve_right (by omega)
  exact (windingArea g u v).trans (by rw [one,one_mul])

theorem agree (a b c d : ℤ) (h : a*d-b*c = 1 ∨ a*d-b*c = -1) :
    Preserves (p159_l05 a b c d h) ↔ PreservesPairing (p159_l05 a b c d h) 1 := by
  let e := p159_l05 a b c d h
  have action (m n : ℤ) :
      windAt e 1 (pair m n) = pair (a*m+b*n) (c*m+d*n) := by
    unfold windAt
    simp only [MulEquiv.trans_apply,show (p154_l36 1).symm (pair m n) =
      ⟦(wind m).prod (wind n)⟧ from (p154_l36 1).symm_apply_eq.mpr (p155_l12 _ _).symm]
    exact p159_l07 a b c d m n
  rw [p159_l14,topologicalSign]
  change 0 < a*d-b*c ↔ 0 < signOnLoops (windAt e 1)
  unfold signOnLoops Lattice.a Lattice.b Lattice.c Lattice.d
  rw [action,action]
  simp [pair]

end TorusAngles

end Laures.ABasicCourseInTopology.Chapter07
