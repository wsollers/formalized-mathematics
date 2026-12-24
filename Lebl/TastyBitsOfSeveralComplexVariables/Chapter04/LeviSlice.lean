import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Cayley
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Obstruction

/-!
# The Levi signature in Exercise 4.4.22

The local obstruction uses the positive tangential hyperplane and
the quadratic part of the defining function. This is the step before
the invocation of Exercise 4.4.21 on p. 145. The counterexample in
Chapter04/Localization.lean prevents that last inference in general.
The printed global conclusion remains open.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set Filter Metric Complex Function
open scoped Topology ContDiff

namespace LeviSlice
variable {n : ℕ} {r : Space n → ℝ} {p : Space n} {U : Set (Space n)}

-- The positive eigenspace has codimension one in the complex tangent.
-- The functional L cuts it out, leaving out the negative direction.
def PositiveSlice (r : Space n → ℝ) (p : Space n) (L : Space n →L[ℂ] ℂ) :=
  ∀ v ∈ ComplexTangent r p, L v = 0 → v ≠ 0 → 0 < (ComplexHessian r p v v).re

def normal (r : Space n → ℝ) (p : Space n) : Space n →L[ℂ] ℂ :=
  StrongDual.extendRCLike (fderiv ℝ r p)

lemma normal_value (r : Space n → ℝ) (p v : Space n) :
    normal r p v = ↑(fderiv ℝ r p v) - I * ↑(fderiv ℝ r p (I • v)) := rfl

lemma mixed_part (r : Space n → ℝ) (p v : Space n) :
    p058_l58 r p v v - 2 * (pureForm r p v v).re = 2 * (ComplexHessian r p v v).re := by
  rw [p068_l03]
  simp [pureForm_apply,pureHessian,p067_l08,p063_l03]
  ring

def polynomial (r : Space n → ℝ) (p x : Space n) :=
  normal r p (x-p) + pureForm r p (x-p) (x-p)

variable {L : Space n →L[ℂ] ℂ}

-- A chord x−p that annihilates both equations has normalized
-- direction v in the kernel of the divided equations. At x=p the
-- second equation becomes precisely the complex tangency condition.
lemma uniform (definer : oriented ∞ U p r) (positive : PositiveSlice r p L) :
    ∀ᶠ xy : Space n × Space n in 𝓝 (p,p), ∀ v ∈ sphere (0 : Space n) 1,
      L v = 0 → normal r p v + pureForm r p (xy.1-p) v = 0 →
        0 < p058_l58 r xy.2 v v - 2 * (pureForm r p v v).re := by
  have dc : ContDiffAt ℝ 1 (fderiv ℝ r) p :=
    (local_data definer.1).1.fderiv_right (WithTop.coe_le_coe.mpr le_top)
  apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
  intro v hv
  by_cases line : L v = 0
  · by_cases tangent : normal r p v = 0
    · have inTangent : v ∈ ComplexTangent r p := by
        rw [normal_value] at tangent
        exact ⟨by simpa using congrArg Complex.re tangent,by simpa using congrArg Complex.im tangent⟩
      have positiveAt : 0 < p058_l58 r p v v - 2 * (pureForm r p v v).re := by
        rw [mixed_part]
        exact mul_pos (by norm_num) (positive v inTangent line (by intro e; simp [e] at hv))
      have c : ContinuousAt (fun z : (Space n × Space n) × Space n =>
          p058_l58 r z.1.2 z.2 z.2 - 2 * (pureForm r p z.2 z.2).re) ((p,p),v) := by
        exact ((((dc.continuousAt_fderiv (by simp)).comp
          (continuousAt_snd.comp continuousAt_fst)).clm_apply continuousAt_snd).clm_apply
          continuousAt_snd).sub (by fun_prop)
      exact (c.eventually (lt_mem_nhds positiveAt)).mono fun _ pos _ _ => pos
    have c : ContinuousAt (fun z : (Space n × Space n) × Space n =>
        normal r p z.2 + pureForm r p (z.1.1-p) z.2) ((p,p),v) := by fun_prop
    exact (c.eventually_ne (y := 0) (by simpa using tangent)).mono fun _ ne _ h => (ne h).elim
  have c : ContinuousAt (fun z : (Space n × Space n) × Space n => L z.2) ((p,p),v) := by fun_prop
  exact (c.eventually_ne line).mono fun _ ne h => (ne h).elim

-- Subtract the pure quadratic term on the chord. A positive
-- second derivative gives a strict lower bound on the endpoint.
lemma chord {s : ℝ} (hs : 0 < s) (v : Space n)
    (smooth : ∀ t ∈ Icc 0 s, ContDiffAt ℝ ∞ r (p + t • v)) (a : ℝ)
    (bend : ∀ t ∈ Icc 0 s, 0 < p058_l58 r (p + t • v) v v - 2*a) :
    r p + s * fderiv ℝ r p v + s^2 * a < r (p + s • v) := by
  let path (t : ℝ) := p + t • v
  let f (t : ℝ) := r (path t) - t^2 * a
  let slope (t : ℝ) := fderiv ℝ r (path t) v - 2*t*a
  have velocity (t : ℝ) : HasDerivAt path v t := by
    simpa [path] using ((hasDerivAt_id' t).smul_const v).const_add p
  have first (t) (ht : t ∈ Icc 0 s) : HasDerivAt f (slope t) t := by
    have d := ((smooth t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (velocity t)
    simpa [f,slope,comp_def] using! d.sub (((hasDerivAt_id' t).pow 2).mul_const a)
  have second (t) (ht : t ∈ Icc 0 s) :
      HasDerivAt slope (p058_l58 r (path t) v v - 2*a) t := by
    have grad : ContDiffAt ℝ 1 (fderiv ℝ r) (path t) :=
      (smooth t ht).fderiv_right (WithTop.coe_le_coe.mpr le_top)
    have along := grad.differentiableAt_one.hasFDerivAt.comp_hasDerivAt t (velocity t)
    simpa [slope,comp_def,p058_l58] using!
      (along.clm_apply (hasDerivAt_const t v)).sub (((hasDerivAt_id' t).const_mul 2).mul_const a)
  obtain ⟨t,ht,rise⟩ := exists_hasDerivAt_eq_slope f slope hs
    (fun x hx => (first x hx).continuousAt.continuousWithinAt)
    (fun x hx => first x (Ioo_subset_Icc_self hx))
  have sub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2.le
  obtain ⟨u,hu,change⟩ := exists_hasDerivAt_eq_slope slope
    (fun y => p058_l58 r (path y) v v - 2*a) ht.1
    (fun x hx => (second x (sub hx)).continuousAt.continuousWithinAt)
    (fun x hx => second x (sub (Ioo_subset_Icc_self hx)))
  have increase : slope 0 < slope t := by
    have up : 0 < (slope t - slope 0) / (t - 0) :=
      change ▸ bend u (sub (Ioo_subset_Icc_self hu))
    rw [sub_zero,lt_div_iff₀ ht.1,zero_mul] at up
    exact sub_pos.mp up
  rw [rise,sub_zero,lt_div_iff₀ hs] at increase
  simp only [slope,f,path,zero_smul,add_zero,mul_zero,zero_mul,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    at increase
  linarith

lemma avoid (definer : oriented ∞ U p r) (positive : PositiveSlice r p L) :
    ∀ᶠ x in 𝓝 p, x ∈ U → L (x-p) ≠ 0 ∨ polynomial r p x ≠ 0 := by
  obtain ⟨X,hX,Y,hY,near⟩ := mem_nhds_prod_iff.mp (uniform definer positive)
  obtain ⟨⟨front,W,hw,op,d,eq⟩,sign⟩ := definer
  have base := (eq p (mem_of_mem_nhds hw)).2.mp front
  obtain ⟨ε,εpos,inside⟩ := Metric.mem_nhds_iff.mp (inter_mem hw hY)
  filter_upwards [hX,ball_mem_nhds p εpos,sign] with x hXx hx side
  intro member
  have neg := side.1.mp member
  have hs : 0 < ‖x - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    intro e; rw [e,base] at neg; exact lt_irrefl _ neg))
  let s := ‖x-p‖
  let v := s⁻¹ • (x-p)
  have split : x - p = s • v := by simp [v,smul_smul,show s ≠ 0 from hs.ne']
  have unit : ‖v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs)]
    exact inv_mul_cancel₀ hs.ne'
  have small (t) (ht : t ∈ Icc 0 s) : p + t • v ∈ W ∩ Y := by
    apply inside
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,unit,mul_one,
      Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2.trans_lt (by simpa only [mem_ball,dist_eq_norm,s] using hx)
  by_contra! vanish
  have real (a : ℝ) (w : Space n) : a • w = (a : ℂ) • w := by
    funext j; simp [Complex.real_smul]
  have axis : L v = 0 := by
    rw [show v = s⁻¹ • (x-p) from rfl,real,map_smul,vanish.1,smul_zero]
  have divided : normal r p v + pureForm r p (x-p) v = 0 := by
    rw [show v = s⁻¹ • (x-p) from rfl,real,map_smul,map_smul,← smul_add]
    change (↑(s⁻¹) : ℂ) • polynomial r p x = 0
    rw [vanish.2,smul_zero]
  have bound := chord (p := p) hs v
    (fun t ht => d.contDiffAt (op.mem_nhds (small t ht).1)) (pureForm r p v v).re
    (fun t ht => near (show (x,p+t • v) ∈ X ×ˢ Y from ⟨hXx,(small t ht).2⟩)
      v (by simpa using unit) axis divided)
  have first := congrArg Complex.re divided
  rw [split,real,(pureForm r p).map_smul,smul_apply,normal_value] at first
  simp at first
  change r p + s * _ + s^2 * _ < r (p + s • v) at bound
  rw [← split,add_sub_cancel,base] at bound
  linarith [congrArg (fun a => s * a) first]

-- Use the horizontal frame of Lemma 2.3.9. The hypothesis singles
-- out the negative eigenvalue and counts all other signs positively.
open Matrix in
def Signature (r : Space (n+1) → ℝ) (p : Space (n+1)) :=
  ∃ (F : (Space n × ℂ) ≃L[ℂ] Space (n+1))
    (A : Matrix (Fin n) (Fin n) ℂ) (h : A.IsHermitian) (i : Fin n),
    (∀ z, F z ∈ ComplexTangent r p ↔ z.2 = 0) ∧
    (∀ z : Space n, star z ⬝ᵥ A *ᵥ z = ComplexHessian r p (F (z,0)) (F (z,0))) ∧
    h.eigenvalues i < 0 ∧ ∀ j, j ≠ i → 0 < h.eigenvalues j

lemma directions {r : Space (n+1) → ℝ} {p : Space (n+1)} (signs : Signature r p) :
    (∃ v ∈ ComplexTangent r p, (ComplexHessian r p v v).re < 0) ∧
    ∃ L, PositiveSlice r p L := by
  obtain ⟨F,A,h,i,horizontal,form,neg,pos⟩ := signs
  obtain ⟨T,normalize⟩ := normalizeLeviMatrix h
  have onlyNeg : (Finset.univ.filter fun j => h.eigenvalues j < 0) = {i} := by
    ext j
    by_cases eq : j = i
    · simp [eq,neg]
    simp [eq,(pos j eq).not_gt]
  have value (z : Space n) :
      (ComplexHessian r p (F (T z,0)) (F (T z,0))).re =
        (∑ j with 0 < h.eigenvalues j, ‖z j‖^2) - ‖z i‖^2 := by
    rw [← form,normalize,signedSquares,onlyNeg,Finset.sum_singleton]
  constructor
  · let e : Space n := Pi.single i 1
    refine ⟨F (T e,0),(horizontal _).mpr rfl,?_⟩
    rw [value]
    have zero : (∑ j with 0 < h.eigenvalues j, ‖e j‖^2) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have ne : j ≠ i := fun eq => (Finset.mem_filter.mp hj).2.not_ge (eq.symm ▸ neg.le)
      simp [e,ne]
    simp [zero,e]
  let L := (ContinuousLinearMap.proj i : Space n →L[ℂ] ℂ).comp
    (T.symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.fst ℂ (Space n) ℂ).comp F.symm.toContinuousLinearMap))
  refine ⟨L,?_⟩
  intro v tangent killed nonzero
  let z := T.symm (F.symm v).1
  have rep : F (T z,0) = v := by
    have eq : (F.symm v).2 = 0 := (horizontal _).mp (by simpa using tangent)
    simp [z,← eq]
  have zi : z i = 0 := killed
  rw [← rep,value,zi,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero]
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  have nz : z ≠ 0 := by intro e; simp [e,Prod.mk_zero_zero,nonzero.symm] at rep
  obtain ⟨j,hj⟩ := Function.ne_iff.mp nz
  have differ : j ≠ i := by intro eq; subst j; exact hj zi
  exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,pos j differ⟩,
    sq_pos_of_pos (norm_pos_iff.mpr hj)⟩

end LeviSlice

-- On every sufficiently small centered polydisc the pair gives the
-- obstruction of Exercise 4.4.11. The negative direction provides
-- the continuation patch.
open LeviSlice in
theorem exercise_4_4_22_local {n : ℕ} {U : Set (Space (n+2))} {p : Space (n+2)}
    {r : Space (n+2) → ℝ} (domain : Chapter00.p006_l08 U) (smooth : SmoothBoundary U)
    (definer : oriented ∞ U p r)
    (signature : Signature r p) :
    ∃ ε > 0, ∀ d : Radius (n+2), (∀ i, d.val i ≤ ε) →
      ¬ Subsingleton (Dolbeault (domain.1.inter (box_open p d)) 0 1) := by
  obtain ⟨⟨v,tangent,negative⟩,L,positive⟩ := directions signature
  obtain ⟨ε,pos,inside⟩ := Metric.mem_nhds_iff.mp (avoid definer positive)
  refine ⟨ε,pos,?_⟩
  intro d bound vanishing
  have outer : definition_1_1_1 p d ⊆ ball p ε := by
    rw [← p013_l21 p pos]
    exact fun _ hx i => ball_subset_ball (bound i) (hx i)
  have center : p ∈ definition_1_1_1 p d := fun i => mem_ball_self (d.property i)
  obtain ⟨δ,small,inner⟩ := Metric.mem_nhds_iff.mp ((box_open p d).mem_nhds center)
  let z := fun x => L (x-p)
  let w := polynomial r p
  have a : Differentiable ℂ z := by unfold z; fun_prop
  have b : Differentiable ℂ w := by unfold w polynomial; fun_prop
  have misses : ∀ x ∈ U ∩ definition_1_1_1 p d, z x ≠ 0 ∨ w x ≠ 0 :=
    fun _ hx => inside (outer hx.2) hx.1
  obtain ⟨s,hs,V,continuation,_⟩ := negativeLeviPatch small smooth definer tangent negative
  have opened := domain.1.inter (box_open p d)
  have patchOnBox := continuation.enlarge (inter_subset_inter (Subset.rfl : U ⊆ U) inner)
  exact obstruction opened a b misses patchOnBox (mem_ball_self hs)
    (by simp [z]) (by simp [w,polynomial])
    (theorem_4_6_5 opened vanishing (good_edges _ _ _ _))

abbrev LocalLeviSignatureObstruction := @exercise_4_4_22_local

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
