import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.Stokes
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function Filter
open scoped ContDiff Topology

def p222_l17 : Set (R 3) := {x | x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 ∧ 0 ≤ x 2}
abbrev Cap := p222_l17
def p222_l25 : Set (R 3) := {x | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0}
abbrev Equator := p222_l25

private def discHeight (y : R 2) := 1 - y 0 ^ 2 - y 1 ^ 2
private def liftDisc (j : Fin 3) (s : ℝ) (y : R 2) :=
  fiber j y (s * Real.sqrt (discHeight y))
private def chartModel (j : Fin 3) : Model 2 := if j = 2 then .full 2 else .upper 1

private lemma side (j : Fin 3) (h : j ≠ 2) (x : R 3) :
    projection j x (Fin.last 1) = x 2 := by
  fin_cases j <;> first | rfl | exact (h rfl).elim

private lemma height_eq (j : Fin 3) (x : R 3) :
    discHeight (projection j x) = x j ^ 2 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
  fin_cases j
  · change 1 - x 1 ^ 2 - x 2 ^ 2 = x 0 ^ 2 ↔ _
    constructor <;> intro h <;> linarith
  · change 1 - x 0 ^ 2 - x 2 ^ 2 = x 1 ^ 2 ↔ _
    constructor <;> intro h <;> linarith
  · change 1 - x 0 ^ 2 - x 1 ^ 2 = x 2 ^ 2 ↔ _
    constructor <;> intro h <;> linarith

private lemma project_lift (j : Fin 3) (s : ℝ) (y : R 2) :
    projection j (liftDisc j s y) = y := Fin.removeNth_insertNth _ _ _

private lemma smooth_lift (j : Fin 3) (s : ℝ) (y : R 2) (hy : 0 < discHeight y) :
    ContDiffAt ℝ ∞ (liftDisc j s) y := by
  have hd : ContDiffAt ℝ ∞ discHeight y := by unfold discHeight; fun_prop
  apply contDiffAt_pi.mpr
  intro i
  by_cases hi : i = j
  · subst i
    simp only [liftDisc,fiber,Fin.insertNth_apply_same]
    exact contDiffAt_const.mul (hd.sqrt hy.ne')
  obtain ⟨t,rfl⟩ : i ∈ range j.succAbove := by simpa using hi
  simp only [liftDisc,fiber,Fin.insertNth_apply_succAbove]
  fun_prop

private def capChart (j : Fin 3) (s : ℝ) (hs : s^2 = 1) (top : j = 2 → s = 1) :
    Patch Cap 2 where
  model := chartModel j
  V := {y | 0 < discHeight y}
  W := {x | 0 < s * x j}
  openV := isOpen_lt continuous_const (by unfold discHeight; fun_prop)
  openW := isOpen_lt continuous_const (by fun_prop)
  φ := liftDisc j s
  back := projection j
  into := by
    intro y hy
    have pos : 0 < discHeight y := hy.1
    have e : liftDisc j s y j = s * √(discHeight y) := by simp [liftDisc,fiber]
    refine ⟨⟨(height_eq j _).mp ?_,?_⟩,?_⟩
    · rw [project_lift,e,mul_pow,hs,one_mul,Real.sq_sqrt pos.le]
    · by_cases h : j = 2
      · rw [← h,e,top h,one_mul]; exact Real.sqrt_nonneg _
      rw [← side j h (liftDisc j s y),project_lift]
      have := hy.2
      rw [chartModel,if_neg h] at this
      exact this
    · change 0 < s * liftDisc j s y j
      rw [e,← mul_assoc,← sq,hs,one_mul]; exact Real.sqrt_pos.mpr pos
  onto := by
    intro x hx
    have pos : 0 < s * x j := hx.2
    constructor
    · change 0 < discHeight (projection j x)
      rw [(height_eq j x).mpr hx.1.1]
      exact sq_pos_of_ne_zero fun e => by rw [e,mul_zero] at pos; exact lt_irrefl _ pos
    by_cases h : j = 2
    · rw [chartModel,if_pos h]; exact mem_univ _
    rw [chartModel,if_neg h]
    change 0 ≤ projection j x (Fin.last 1)
    rw [side j h]; exact hx.1.2
  left := fun _ _ => project_lift j s _
  right := by
    intro x hx
    have h : 0 < s * x j := hx.2
    have e : discHeight (projection j x) = (s*x j)^2 := by
      rw [(height_eq j x).mpr hx.1.1,mul_pow,hs,one_mul]
    unfold liftDisc
    rw [e,Real.sqrt_sq h.le,← mul_assoc,← sq,hs,one_mul]
    exact Fin.insertNth_self_removeNth j x
  smooth := fun y hy => smooth_lift j s y hy.1
  rank := by
    intro y hy
    have d : DifferentiableAt ℝ (projection j) (liftDisc j s y) := by
      unfold projection Fin.removeNth; fun_prop
    have t := (d.hasFDerivAt.comp y
      ((smooth_lift j s y hy.1).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [show projection j ∘ liftDisc j s = id from funext (project_lift j s),fderiv_id] at t
    exact (show LeftInverse (fderiv ℝ (projection j) (liftDisc j s y))
        (fderiv ℝ (liftDisc j s) y) from fun z => (DFunLike.congr_fun t z).symm).injective
  backCont := (continuous_pi fun i => continuous_apply (j.succAbove i)).continuousOn

private theorem cap_cover (p : R 3) (hp : p ∈ Cap) :
    ∃ c : Patch Cap 2, p ∈ c.W ∧ (source c ∉ 𝓝 (c.back p) ↔ p 2 = 0) := by
  by_cases h : p 2 = 0
  · have alt : ∃ j : Fin 3, j ≠ 2 ∧ p j ≠ 0 := by
      by_cases e : p 0 = 0
      · refine ⟨1,by decide,fun f => ?_⟩
        have t := hp.1; norm_num [h,e,f] at t
      exact ⟨0,by decide,e⟩
    obtain ⟨j,hj,hn⟩ := alt
    obtain ⟨s,hs,sp⟩ : ∃ s : ℝ, s^2 = 1 ∧ 0 < s*p j := by
      rcases lt_or_gt_of_ne hn with lt | gt
      · exact ⟨-1,by norm_num,by simpa⟩
      exact ⟨1,by norm_num,by simpa⟩
    let c := capChart j s hs (fun e => (hj e).elim)
    have hw : p ∈ c.W := sp
    refine ⟨c,hw,iff_of_true ?_ h⟩
    intro hm
    have u : Upper 1 ∈ 𝓝 (projection j p) := by
      have a : (chartModel j).region ∈ 𝓝 (projection j p) := mem_of_superset hm inter_subset_right
      rwa [chartModel,if_neg hj] at a
    exact ((p217_l38 (mem_of_mem_nhds u)).mp u) ((side j hj p).trans h)
  let c := capChart 2 1 (by norm_num) (fun _ => rfl)
  have w : p ∈ c.W := by
    change 0 < 1 * p 2
    rw [one_mul]; exact lt_of_le_of_ne hp.2 (Ne.symm h)
  have nh : source c ∈ 𝓝 (c.back p) :=
    inter_mem (c.openV.mem_nhds (c.onto ⟨hp,w⟩).1) univ_mem
  exact ⟨c,w,iff_of_false (not_not.mpr nh) h⟩

theorem p222_l15 : EmbeddedWithBoundary Cap 2 :=
  fun p hp => (cap_cover p hp).imp fun _ t => t.1
abbrev HemisphereEmbedded := p222_l15

theorem p222_l26 : Boundary Cap 2 = Equator := by
  ext p
  constructor
  · intro hp
    obtain ⟨c,w,e⟩ := cap_cover p hp.1
    have z := e.mp ((boundary_in_chart c (c.onto ⟨hp.1,w⟩)).mp
      (by rw [c.right ⟨hp.1,w⟩]; exact hp))
    exact ⟨by simpa [z] using hp.1.1,z⟩
  intro hp
  have hm : p ∈ Cap := ⟨by simpa [hp.2] using hp.1,hp.2.ge⟩
  obtain ⟨c,w,e⟩ := cap_cover p hm
  exact ⟨hm,c,w,e.mpr hp.2⟩
abbrev HemisphereBoundary := p222_l26

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
