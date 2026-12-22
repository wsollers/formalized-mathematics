import Kinsey.TopologyOfSurfaces.Chapter11.Cohomology
import Kinsey.TopologyOfSurfaces.Chapter06.Boundary
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

namespace Kinsey.TopologyOfSurfaces.Chapter11
open Chapter02 Chapter06 Set MeasureTheory
open scoped ContDiff
noncomputable section

variable {N d k : ℕ} {M : Set (Point N)} {H : SmoothSubmanifold d M}

def axes (k : ℕ) (i : Fin k) : Domain k := Pi.single i 1

def insertFace (i : Fin (k+1)) (t : ℝ) (x : Domain k) : Domain (k+1) :=
  i.insertNth t x

lemma smoothFace (i : Fin (k+1)) (t : ℝ) : ContDiff ℝ ∞ (insertFace i t) := by
  apply contDiff_pi.mpr
  intro j
  by_cases h : j = i
  · subst j; simp only [insertFace,Fin.insertNth_apply_same]; exact contDiff_const
  obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [insertFace,Fin.insertNth_apply_succAbove]
  fun_prop

lemma faceFrame (i : Fin (k+1)) (t : ℝ) (x : Domain k) :
    fderiv ℝ (insertFace i t) x ∘ axes k = i.removeNth (axes (k+1)) := by
  have hd := (smoothFace i t).differentiable (by simp) x
  funext j l
  change ((ContinuousLinearMap.proj l).comp (fderiv ℝ (insertFace i t) x)) (axes k j) =
    axes (k+1) (i.succAbove j) l
  rw [← fderiv_apply hd]
  by_cases h : l = i
  · subst l
    simp [insertFace,axes,Pi.single_apply,Fin.ne_succAbove,Fin.succAbove_ne]
  obtain ⟨m,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [insertFace,Fin.insertNth_apply_succAbove]
  rw [(hasFDerivAt_apply (𝕜 := ℝ) m x).fderiv]
  simp [axes,Pi.single_apply,Fin.succAbove_right_inj]

def side (p : Param M (k+1)) (i : Fin (k+1)) (t : ℝ) : Param M k :=
  restrictParam p (insertFace i t) (smoothFace i t)

/-- Coordinate order orients each cube. Move the outgoing normal to the first slot. -/
def border (M : Set (Point N)) (k : ℕ) : Chain (Param M (k+1)) →ₗ[ℤ] Chain (Param M k) :=
  ExtendCells fun p => ∑ i : Fin (k+1), (-1 : ℤ)^i.val •
    (atom (side p i 1) - atom (side p i 0))

lemma integrablePlot (a : Form H k) (p : Param M k) :
    IntegrableOn (fun x => a.val k p x (axes k)) (Icc 0 1) :=
  ((paramDerivative a p).continuousAlternatingMap_apply_const (axes k)).continuous.integrableOn_Icc

def pair (a : Form H k) : Chain (Param M k) →ₗ[ℤ] ℝ :=
  ExtendCells fun p => ∫ x in Icc (0 : Domain k) 1, a.val k p x (axes k)

lemma pairing_atom (a : Form H k) (p : Param M k) :
    pair a (atom p) = ∫ x in Icc (0 : Domain k) 1, a.val k p x (axes k) :=
  onAtom _ _

lemma faceValue (a : Form H k) (p : Param M (k+1)) (i : Fin (k+1)) (t : ℝ) (x : Domain k) :
    a.val k (side p i t) x (axes k) =
      a.val (k+1) p (insertFace i t x) (i.removeNth (axes (k+1))) := by
  unfold side
  rw [a.property.2,ContinuousAlternatingMap.compContinuousLinearMap_apply,faceFrame]

lemma stokesCube (a : Form H k) (p : Param M (k+1)) :
    pair (Exterior H k a) (atom p) = pair a (border M k (atom p)) := by
  let signedComponent (i : Fin (k+1)) (x : Domain (k+1)) :=
    (-1 : ℝ)^i.val • a.val (k+1) p x (i.removeNth (axes (k+1)))
  have componentDifferentiable (i : Fin (k+1)) :=
    (paramDerivative a p).continuousAlternatingMap_apply_const
      (i.removeNth (axes (k+1)))
  have signedDifferentiable (i) : Differentiable ℝ (signedComponent i) :=
    (componentDifferentiable i).const_smul ((-1 : ℝ)^i.val)
  have exteriorAsDivergence (x : Domain (k+1)) :
      (Exterior H k a).val (k+1) p x (axes (k+1)) =
        ∑ i : Fin (k+1), fderiv ℝ (signedComponent i) x (Pi.single i 1) := by
    change extDeriv (a.val (k+1) p) x (axes (k+1)) = _
    rw [extDeriv_apply (paramDerivative a p x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold signedComponent
    rw [fderiv_fun_const_smul (componentDifferentiable i x)]
    simp [axes,zsmul_eq_mul]
  have divergenceIntegrable := integrablePlot (Exterior H k a) p
  simp_rw [exteriorAsDivergence] at divergenceIntegrable
  have divergenceIntegral := integral_divergence_of_hasFDerivAt_off_countable'
    (0 : Domain (k+1)) 1 zero_le_one signedComponent
    (fun i => fderiv ℝ (signedComponent i)) ∅ countable_empty
    (fun i => (signedDifferentiable i).continuous.continuousOn)
    (fun x _ i => (signedDifferentiable i x).hasFDerivAt) divergenceIntegrable
  rw [pairing_atom]
  simp_rw [exteriorAsDivergence]
  rw [divergenceIntegral]
  unfold border ExtendCells
  rw [onAtom,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,map_sub,pairing_atom,pairing_atom]
  simp_rw [faceValue]
  change ((∫ x in Icc (0 : Domain k) 1, signedComponent i (insertFace i 1 x)) -
    ∫ x in Icc (0 : Domain k) 1, signedComponent i (insertFace i 0 x)) = _
  simp [signedComponent,smul_eq_mul,zsmul_eq_mul,integral_const_mul,mul_sub]

theorem theorem_11_26_cubical (a : Form H k) (c : Chain (Param M (k+1))) :
    pair (Exterior H k a) c = pair a (border M k c) := by
  have he : pair (Exterior H k a) = (pair a).comp (border M k) :=
    cells_ext (stokesCube a)
  exact DFunLike.congr_fun he c
abbrev StokesOnSmoothCubes := @theorem_11_26_cubical

lemma zero_pair : pair (0 : Form H k) = 0 := by
  apply cells_ext; intro p
  rw [pairing_atom]
  change (∫ _ in Icc (0 : Domain k) 1, (0 : ℝ)) = 0
  simp

theorem p251_l17 (a : Form H k) (ha : a ∈ ClosedForms H k) (e : Chain (Param M (k+1))) :
    pair a (border M k e) = 0 := by
  change Exterior H k a = 0 at ha
  rw [← theorem_11_26_cubical,ha,zero_pair] <;> rfl
abbrev ClosedOnBoundary := @p251_l17

theorem p251_l09 (a : Form H k) (ha : a ∈ ClosedForms H k) (c b : Chain (Param M k))
    (he : ∃ e, c-b = border M k e) : pair a c = pair a b := by
  obtain ⟨e,h⟩ := he
  rw [← sub_eq_zero,← map_sub,h,p251_l17 a ha]
abbrev HomologousIntegrals := @p251_l09

theorem p251_l21 (a : Form H (k+1)) (ha : a ∈ ExactForms H (k+1))
    (c : Chain (Param M (k+1))) (hc : border M k c = 0) : pair a c = 0 := by
  obtain ⟨b,rfl⟩ := ha
  rw [theorem_11_26_cubical,hc,map_zero]
abbrev ExactOnCycle := @p251_l21

end
end Kinsey.TopologyOfSurfaces.Chapter11
