import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Definers
import Mathlib.Geometry.Manifold.PartitionOfUnity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Set Filter Function
open scoped Topology ContDiff Manifold
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Set E}

-- Outside the frontier a constant sign suffices. At a frontier point
-- shrink the smooth equation's neighborhood so both signs hold throughout.
omit [FiniteDimensional ℝ E] in
private theorem localEquations (h : p054_l25 U) (x : E) :
    ∃ (V : Set E) (f : E → ℝ), IsOpen V ∧ x ∈ V ∧
      ∀ y ∈ V, ContDiffAt ℝ ∞ f y ∧ (y ∈ U ↔ f y < 0) ∧
      (y ∉ closure U ↔ 0 < f y) ∧ (y ∈ frontier U → oriented ∞ U y f) := by
  by_cases a : x ∈ U
  · refine ⟨U,fun _ => -1,h.1,a,fun y hy => ⟨contDiffAt_const,?_,?_,?_⟩⟩
    · simp [hy]
    · simp [subset_closure hy]
    rw [frontier,h.1.interior_eq]
    exact fun b => (b.2 hy).elim
  by_cases b : x ∈ closure U
  · have m : x ∈ frontier U := by rw [frontier,h.1.interior_eq]; exact ⟨b,a⟩
    obtain ⟨f,⟨_,W,n,o,d,k⟩,sign⟩ := h.2 x m
    obtain ⟨V,e,v,l⟩ := mem_nhds_iff.mp (Eventually.and (show ∀ᶠ y in 𝓝 x, y ∈ W from n) sign)
    refine ⟨V,f,v,l,fun y hy =>
      ⟨d.contDiffAt (o.mem_nhds (e hy).1),(e hy).2.1,(e hy).2.2,fun p =>
        ⟨⟨p,W,o.mem_nhds (e hy).1,o,d,k⟩,?_⟩⟩⟩
    exact Eventually.mono (v.mem_nhds hy) fun z hz => (e hz).2
  refine ⟨(closure U)ᶜ,fun _ => 1,isClosed_closure.isOpen_compl,b,
    fun y hy => ⟨contDiffAt_const,?_,?_,fun p => (hy (frontier_subset_closure p)).elim⟩⟩
  · simp [show y ∉ U from fun k => hy (subset_closure k)]
  simp [show y ∉ closure U from hy]

-- 55:8-10 The derivative of each weight is multiplied by a local
-- equation that vanishes on the boundary. All remaining normal terms
-- have the same sign there.
theorem p055_l08 (h : p054_l25 U) :
    ∃ F : E → ℝ, ContDiff ℝ ∞ F ∧
      (∀ x, (x ∈ U ↔ F x < 0) ∧ (x ∉ closure U ↔ 0 < F x) ∧
        (x ∈ frontier U ↔ F x = 0)) ∧
      ∀ x ∈ frontier U, fderiv ℝ F x ≠ 0 := by
  classical
  choose V f o m k using localEquations h
  obtain ⟨ρ,sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ,E) isClosed_univ V o
    (fun x _ => mem_iUnion.mpr ⟨x,m x⟩)
  let F (x : E) := ∑ᶠ i, ρ i x • f i x
  have J (x i) (hi : i ∈ ρ.fintsupport x) : x ∈ V i :=
    sub i ((ρ.mem_fintsupport_iff x i).mp hi)
  have S (x) : F x = ∑ i ∈ ρ.finsupport x, ρ i x * f i x :=
    (ρ.sum_finsupport_smul_eq_finsum x f).symm
  have pos (x i) (hi : i ∈ ρ.finsupport x) : 0 < ρ i x :=
    lt_of_le_of_ne (ρ.nonneg i x) (Ne.symm ((ρ.mem_finsupport x).mp hi))
  have ne (x) : (ρ.finsupport x).Nonempty := by
    by_contra! e
    have H := ρ.sum_finsupport x (mem_univ _)
    simp [e] at H
  refine ⟨F,contDiff_iff_contDiffAt.mpr (fun x => ρ.contDiffAt_finsum (g := f)
    (fun i hi => (k i x (sub i hi)).1)),fun x => ?_,fun x hx => ?_⟩
  · rw [S]
    have K (i) (hi : i ∈ ρ.finsupport x) := k i x (J x i (ρ.finsupport_subset_fintsupport x hi))
    by_cases a : x ∈ U
    · have n : (∑ i ∈ ρ.finsupport x, ρ i x * f i x) < 0 :=
        Finset.sum_neg (fun i hi => mul_neg_of_pos_of_neg (pos x i hi)
          ((K i hi).2.1.mp a)) (ne x)
      simp [a,subset_closure a,frontier,h.1.interior_eq,n,n.not_gt,n.ne]
    by_cases b : x ∈ closure U
    · have l : x ∈ frontier U := by rw [frontier,h.1.interior_eq]; exact ⟨b,a⟩
      have z : (∑ i ∈ ρ.finsupport x, ρ i x * f i x) = 0 :=
        Finset.sum_eq_zero fun i hi => mul_eq_zero_of_right _
          (local_data ((K i hi).2.2.2 l).1).2.2.1
      simp [a,b,l,z]
    have p : 0 < ∑ i ∈ ρ.finsupport x, ρ i x * f i x :=
      Finset.sum_pos (fun i hi => mul_pos (pos x i hi) ((K i hi).2.2.1.mp b)) (ne x)
    simp [a,b,show x ∉ frontier U from fun y => b (frontier_subset_closure y),p,p.not_gt,p.ne']
  obtain ⟨r,hr⟩ := h.2 x hx
  have hn : (fderiv ℝ r x).toLinearMap ≠ 0 :=
    fun e => (local_data hr.1).2.1 (ContinuousLinearMap.ext fun y => DFunLike.congr_fun e y)
  obtain ⟨u,hu⟩ := LinearMap.surjective hn 1
  change fderiv ℝ r x u = 1 at hu
  let A (i y : E) := ρ i y * f i y
  have eq : F =ᶠ[𝓝 x] (fun y => ∑ i ∈ ρ.fintsupport x, A i y) := by
    filter_upwards [ρ.eventually_finsupport_subset x] with y hy
    rw [S]
    exact Finset.sum_subset hy fun i _ hi =>
      mul_eq_zero_of_left (by simpa [mem_support] using hi) _
  have W (i) : DifferentiableAt ℝ (ρ i) x :=
    (contMDiff_iff_contDiff.mp (ρ i).contMDiff).differentiable (by simp) x
  have D (i) (hi : i ∈ ρ.fintsupport x) : DifferentiableAt ℝ (f i) x :=
    (k i x (J x i hi)).1.differentiableAt (by simp)
  have H (i) (hi : i ∈ ρ.fintsupport x) : oriented ∞ U x (f i) := (k i x (J x i hi)).2.2.2 hx
  have d (i) (hi : i ∈ ρ.fintsupport x) :
      fderiv ℝ (A i) x u = ρ i x * fderiv ℝ (f i) x u := by
    unfold A
    rw [fderiv_fun_mul (W i) (D i hi),(local_data (H i hi).1).2.2.1]
    simp
  have P : 0 < fderiv ℝ F x u := by
    rw [eq.fderiv_eq,fderiv_fun_sum (A := A) (fun i hi => (W i).mul (D i hi)),
      sum_apply]
    refine Finset.sum_pos' (fun i hi => ?_) ?_
    · rw [d i hi]
      exact mul_nonneg (ρ.nonneg i x) (normal_factor hr (H i hi) hu).le
    obtain ⟨i,hi⟩ := ne x
    have hi' := ρ.finsupport_subset_fintsupport x hi
    exact ⟨i,hi',by rw [d i hi']; exact mul_pos (pos x i hi) (normal_factor hr (H i hi') hu)⟩
  intro z
  simp [z] at P
abbrev GlobalSmoothDefiner := @p055_l08

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
