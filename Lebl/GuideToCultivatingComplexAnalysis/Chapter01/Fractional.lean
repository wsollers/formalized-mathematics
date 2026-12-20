import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Infinity
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.Polar
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter01
open OnePoint Complex Matrix
open scoped ComplexConjugate LinearAlgebra.Projectivization

abbrev p022_l41 := ℙ ℂ (Fin 2 → ℂ)
abbrev ProjectiveLine := p022_l41

abbrev p023_l65 (v : Fin 2 → ℂ) (hv : v ≠ 0) := Projectivization.mk ℂ v hv
abbrev Project := p023_l65

theorem p022_l38 (v w : Fin 2 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0) :
    Project v hv = Project w hw ↔ ∃ u : ℂˣ, u • w = v :=
  Projectivization.mk_eq_mk_iff ℂ v w hv hw
abbrev EqualProjectivePoints := p022_l38

abbrev p023_l03 := Projectivization.equivSubmodule ℂ (Fin 2 → ℂ)
abbrev LinesThroughZero := p023_l03

abbrev p023_l07 := OnePoint.equivProjectivization ℂ
abbrev Psi := p023_l07

theorem p023_l10 (z : ℂ) :
    Psi (finPt z) = Project ![z,1] (by simp) ∧ Psi ∞ = Project ![1,0] (by simp) :=
  ⟨rfl,rfl⟩
abbrev HomogeneousCoordinates := p023_l10

theorem exercise_1_4_5 : Function.Bijective Psi := Psi.bijective
abbrev ProjectiveChartBijection := exercise_1_4_5

abbrev LFT := GL (Fin 2) ℂ

def p021_l17 (a b c d : ℂ) (h : a*d ≠ b*c) : LFT :=
  GeneralLinearGroup.mkOfDetNeZero !![a,b;c,d] (by rw [det_fin_two_of]; exact sub_ne_zero.mpr h)
abbrev Fractional := p021_l17

-- Auxiliary evaluator; projective applications certify that the two entries are not both zero.
def ratio (n d : ℂ) : RiemannSphere := if d = 0 then ∞ else finPt (n/d)

theorem ratio_scale (n d : ℂ) {k : ℂ} (hk : k ≠ 0) : ratio (k*n) (k*d) = ratio n d := by
  simp only [ratio, mul_eq_zero, hk, false_or, mul_div_mul_left _ _ hk]

theorem p021_l20 (g : LFT) (z : ℂ) :
    g • finPt z = ratio (g 0 0*z + g 0 1) (g 1 0*z + g 1 1) := smul_some_eq_ite
abbrev FractionalEvaluation := p021_l20

theorem p021_l24 (g : LFT) (hc : g 1 0 ≠ 0) :
    g • finPt (-g 1 1 / g 1 0) = ∞ ∧ g • (∞ : RiemannSphere) = finPt (g 0 0 / g 1 0) ∧
    ∀ z : ℂ, g 1 0*z + g 1 1 = 0 ↔ z = -g 1 1 / g 1 0 := by
  have e (z : ℂ) : g 1 0*z + g 1 1 = 0 ↔ z = -g 1 1 / g 1 0 := by
    rw [eq_div_iff hc, mul_comm z, add_eq_zero_iff_eq_neg]
  rw [p021_l20, ratio, if_pos ((e _).mpr rfl), smul_infty_eq_ite, if_neg hc]
  exact ⟨rfl,rfl,e⟩
abbrev PoleAndInfinity := p021_l24

theorem p021_l39 (g : LFT) : g • (∞ : RiemannSphere) = ∞ ↔ g 1 0 = 0 :=
  smul_infty_eq_self_iff
abbrev AffineInfinity := p021_l39

theorem exercise_1_4_1 (g : LFT) : Function.Bijective (fun z : RiemannSphere => g • z) :=
  (MulAction.toPerm g : Equiv.Perm RiemannSphere).bijective
abbrev FractionalBijection := exercise_1_4_1

theorem p021_l22 (g : LFT) : g • finPt 0 ≠ g • (∞ : RiemannSphere) ∧
    ∀ z : ℂ, g 1 0*z + g 1 1 = 0 → g 0 0*z + g 0 1 ≠ 0 := by
  refine ⟨fun e => coe_ne_infty _ ((exercise_1_4_1 g).1 e), fun z h k => g.det_ne_zero ?_⟩
  rw [det_fin_two]
  linear_combination (g 0 0) * h - (g 1 0) * k
abbrev NonconstantNoCancellation := p021_l22

theorem p023_l15 (g : LFT) (p : RiemannSphere) :
    g.val.det ≠ 0 ∧ Psi (g • p) = g • Psi p :=
  ⟨g.det_ne_zero, equivProjectivization_smul p⟩
abbrev MatrixIntertwining := p023_l15

theorem p023_l42 (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Psi.symm (Project v hv) = ratio (v 0) (v 1) := by
  simp [Psi, p023_l07, Project, p023_l65, equivProjectivization_symm_apply_mk,
    ratio, finPt, div_eq_inv_mul]
abbrev Dehomogenize := p023_l42

theorem p023_l56 (g : LFT) (v : Fin 2 → ℂ) (hv : v ≠ 0) :
    Psi (g • Psi.symm (Project v hv)) = Project (g • v) ((smul_ne_zero_iff_ne g).mpr hv) ∧
    g • v = ![g 0 0 * v 0 + g 0 1 * v 1, g 1 0 * v 0 + g 1 1 * v 1] := by
  rw [(p023_l15 g _).2, Equiv.apply_symm_apply]
  exact ⟨rfl, GeneralLinearGroup.fin_two_smul _ _⟩
abbrev ProjectiveDiagram := p023_l56

theorem p023_l29 (g : LFT) (z : ℂ) :
    Psi (g • finPt z) = Project (g • ![z,1]) ((smul_ne_zero_iff_ne g).mpr (by simp)) := by
  rw [(p023_l15 g _).2, (p023_l10 z).1]
  rfl
abbrev HomogeneousEvaluationAtPoleToo := p023_l29

theorem p023_l63 (a b c d k : ℂ) (h : a*d ≠ b*c) (hk : k ≠ 0) :
    ∃ h' : (k*a)*(k*d) ≠ (k*b)*(k*c),
      ∀ z : RiemannSphere, Fractional (k*a) (k*b) (k*c) (k*d) h' • z =
        Fractional a b c d h • z := by
  refine ⟨fun e => h (mul_left_cancel₀ (mul_ne_zero hk hk) (by linear_combination e)), ?_⟩
  intro z
  cases z using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite, smul_infty_eq_ite]
    exact ratio_scale _ _ hk
  | coe z =>
    rw [p021_l20, p021_l20]
    change ratio (k*a*z+k*b) (k*c*z+k*d) = ratio (a*z+b) (c*z+d)
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add, ratio_scale _ _ hk]
abbrev CommonScalarInvisible := p023_l63

def p021_l42 (b : ℂ) := Fractional 1 b 0 1 (by simp)
abbrev Translation := p021_l42

def p021_l45 (a : ℂ) (h : a ≠ 0) := Fractional a 0 0 1 (by simpa using h)
abbrev Dilation := p021_l45

def p021_l48 := Fractional 0 1 1 0 (by simp)
abbrev Inversion := p021_l48

@[simp] theorem translateFin (b z : ℂ) : Translation b • finPt z = finPt (z+b) := by
  rw [p021_l20]
  change ratio (1*z+b) (0*z+1) = _
  simp [ratio]

@[simp] theorem dilateFin (a : ℂ) (h : a ≠ 0) (z : ℂ) :
    Dilation a h • finPt z = finPt (a*z) := by
  rw [p021_l20]
  change ratio (a*z+0) (0*z+1) = _
  simp [ratio]

@[simp] theorem translateInf (b : ℂ) : Translation b • (∞ : RiemannSphere) = ∞ :=
  (p021_l39 _).mpr rfl
@[simp] theorem dilateInf (a : ℂ) (h : a ≠ 0) : Dilation a h • (∞ : RiemannSphere) = ∞ :=
  (p021_l39 _).mpr rfl

theorem p022_l18 (p : RiemannSphere) : Inversion • p = Reciprocal p := by
  cases p using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    change ratio 0 1 = finPt 0
    simp [ratio]
  | coe z =>
    rw [p021_l20]
    change ratio (0*z+1) (1*z+0) = if z = 0 then ∞ else finPt z⁻¹
    simp [ratio]
abbrev InversionAction := p022_l18

theorem p021_l51 (a b c d : ℂ) (h : a*d ≠ b*c) (hc : c ≠ 0) :
    ∃ hk : (b*c-a*d)/c^2 ≠ 0, ∀ p : RiemannSphere,
      Fractional a b c d h • p =
        Translation (a/c) • (Dilation ((b*c-a*d)/c^2) hk •
          (Inversion • (Translation (d/c) • p))) := by
  refine ⟨div_ne_zero (sub_ne_zero.mpr h.symm) (pow_ne_zero _ hc), ?_⟩
  intro p
  cases p using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite, translateInf, p022_l18, recipInf, dilateFin, translateFin]
    change ratio a c = _
    simp [ratio, hc]
  | coe z =>
    rw [p021_l20, translateFin, p022_l18]
    change ratio (a*z+b) (c*z+d) = _
    have e : c*z+d = c*(z+d/c) := by field_simp
    by_cases k : z+d/c = 0
    · rw [k, recipZero, dilateInf, translateInf, e, k, mul_zero]
      exact if_pos rfl
    · rw [recipFin k, dilateFin, translateFin, ratio, e, if_neg (mul_ne_zero hc k)]
      apply congrArg finPt
      let t := z + d/c
      have ht : t ≠ 0 := k
      rw [show z + d/c = t from rfl]
      have ht' : z = t - d/c := by unfold t; ring
      rw [ht']
      field_simp
      <;> ring
abbrev FactorThroughPole := p021_l51

theorem p022_l03 (a b d : ℂ) (h : a*d ≠ b*0) :
    ∃ ha : a/d ≠ 0, ∀ p : RiemannSphere, Fractional a b 0 d h • p =
      Translation (b/d) • (Dilation (a/d) ha • p) := by
  have k : a ≠ 0 ∧ d ≠ 0 := by simpa [mul_ne_zero_iff] using h
  refine ⟨div_ne_zero k.1 k.2, ?_⟩
  intro p
  cases p using OnePoint.rec with
  | infty => rw [dilateInf, translateInf]; exact (p021_l39 _).mpr rfl
  | coe z =>
    rw [p021_l20, dilateFin, translateFin]
    change ratio (a*z+b) (0*z+d) = _
    rw [zero_mul, zero_add, ratio, if_neg k.2]
    apply congrArg finPt
    ring
abbrev AffineFactorization := p022_l03

theorem p022_l09 (a z : ℂ) : a*z = polar (‖a‖*‖z‖) (a.arg + z.arg) := by
  rw [← p016_l07, (p015_l36 a).1, (p015_l36 z).1]
abbrev RotateAndRescale := p022_l09

theorem p022_l14 (z : ℂ) (hz : z ≠ 0) :
    polar (1/‖z‖) z.arg = 1 / conj z ∧ conj (1 / conj z) = 1 / z := by
  refine ⟨?_, by simp⟩
  have k : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr hz)
  have e : exp (z.arg * I) = z / ‖z‖ :=
    (eq_div_iff k).mpr (by rw [mul_comm]; exact norm_mul_exp_arg_mul_I z)
  rw [polar, e, ofReal_div, ofReal_one, ← mul_div_mul_comm,
    one_mul, ← sq, (p010_l19 z).1]
  field_simp
abbrev CircleInversionBeforeReflection := p022_l14

theorem p022_l26 (P : LFT → Prop)
    (invariant : ∀ g h : LFT, (∀ p : RiemannSphere, g • p = h • p) → P h → P g)
    (mul : ∀ g h, P g → P h → P (g*h)) (T : ∀ a, P (Translation a))
    (D : ∀ a ha, P (Dilation a ha)) (J : P Inversion) (g : LFT) : P g := by
  have aux (a b c d : ℂ) (h : a*d ≠ b*c) : P (Fractional a b c d h) := by
    by_cases hc : c = 0
    · subst c
      obtain ⟨ha,e⟩ := p022_l03 a b d h
      refine invariant _ (Translation (b/d) * Dilation (a/d) ha) ?_ (mul _ _ (T _) (D _ ha))
      intro p; rw [mul_smul, e]
    obtain ⟨hk,e⟩ := p021_l51 a b c d h hc
    refine invariant _ (Translation (a/c) * (Dilation ((b*c-a*d)/c^2) hk *
      (Inversion * Translation (d/c)))) ?_ (mul _ _ (T _) (mul _ _ (D _ hk) (mul _ _ J (T _))))
    intro p; simp only [mul_smul, e]
  have k := g.det_ne_zero
  rw [det_fin_two] at k
  have e : g = Fractional (g 0 0) (g 0 1) (g 1 0) (g 1 1) (sub_ne_zero.mp k) := by
    rw [GeneralLinearGroup.ext_iff]
    intro i j
    fin_cases i <;> fin_cases j <;> rfl
  exact (congrArg P e).mpr (aux _ _ _ _ (sub_ne_zero.mp k))
abbrev GeneratorInduction := p022_l26

theorem exercise_1_4_2 (g : LFT) : Continuous (fun p : RiemannSphere => g • p) := by
  refine p022_l26 (fun h => Continuous (fun p : RiemannSphere => h • p)) ?_ ?_ ?_ ?_ ?_ g
  · intro a b h k; simp only [h]; exact k
  · intro a b i j; simpa only [mul_smul, Function.comp_def] using i.comp j
  · intro a
    have e : (fun p : RiemannSphere => Translation a • p) =
        (Homeomorph.addRight a).onePointCongr := by
      funext p; cases p using OnePoint.rec with
      | infty => exact translateInf _
      | coe z => exact translateFin _ _
    rw [e]; exact Homeomorph.continuous _
  · intro a ha
    have e : (fun p : RiemannSphere => Dilation a ha • p) =
        (Homeomorph.mulLeft₀ a ha).onePointCongr := by
      funext p; cases p using OnePoint.rec with
      | infty => exact dilateInf _ _
      | coe z => exact dilateFin _ _ _
    rw [e]; exact Homeomorph.continuous _
  · simp only [p022_l18]; exact recipContinuous
abbrev FractionalContinuity := exercise_1_4_2

abbrev p024_l53 := (MulAction.toPermHom LFT RiemannSphere).range
abbrev MobiusGroup := p024_l53

theorem p024_l54 (H : Subgroup (Equiv.Perm RiemannSphere))
    (ht : ∀ b, MulAction.toPermHom LFT RiemannSphere (Translation b) ∈ H)
    (hd : ∀ a ha, MulAction.toPermHom LFT RiemannSphere (Dilation a ha) ∈ H)
    (hi : MulAction.toPermHom LFT RiemannSphere Inversion ∈ H) : MobiusGroup ≤ H := by
  rintro _ ⟨g,rfl⟩
  let φ := MulAction.toPermHom LFT RiemannSphere
  refine p022_l26 (fun k => φ k ∈ H) ?_ ?_ ht hd hi g
  · intro a b h k
    rw [show φ a = φ b by ext p; exact h p]
    exact k
  · intro a b i j
    rw [map_mul]; exact H.mul_mem i j
abbrev MobiusGenerators := p024_l54

theorem exercise_1_4_7 (a b c d : ℂ) (h : a*d ≠ b*c) :
    ∃ h' : d*a ≠ (-b)*(-c), ∀ p : RiemannSphere,
      Fractional d (-b) (-c) a h' • p = (Fractional a b c d h)⁻¹ • p := by
  have h' : d*a ≠ (-b)*(-c) := by simpa [mul_comm d a] using h
  refine ⟨h',fun p => ?_⟩
  let g := Fractional a b c d h
  let f := Fractional d (-b) (-c) a h'
  have k : (g*f).val = !![a*d-b*c,0;0,a*d-b*c] := by
    change !![a,b;c,d] * !![d,-b;-c,a] = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  apply (exercise_1_4_1 g).1
  change g • (f • p) = g • (g⁻¹ • p)
  rw [smul_inv_smul, ← mul_smul]
  cases p using OnePoint.rec with
  | infty => apply (p021_l39 _).mpr; rw [k]; rfl
  | coe z =>
    rw [p021_l20, k]
    simp [ratio, sub_ne_zero.mpr h, mul_div_cancel_left₀ _ (sub_ne_zero.mpr h)]
abbrev InverseByAdjugate := exercise_1_4_7

end Lebl.GuideToCultivatingComplexAnalysis.Chapter01
