import Zorich.MathematicalAnalysis1.Chapter06.Paths
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology
variable {a b c d : ℝ} {r s v w : ℝ → Space} {S : Set Space}

-- 401:53-61 claim OrientedTransition | Apply in either order. The part of the old curve outside a parameter neighborhood is compact, so the matching parameter depends continuously on the point.
theorem p401_l53 (h : a ≤ b) (k : c ≤ d) (P : p401_l41 S (Icc a b) r)
    (Q : p401_l41 S (Icc c d) s) (l : r a = s c) (u : r b = s d) :
    ∃ T : ℝ → ℝ, T c = a ∧ T d = b ∧ ContinuousOn T (Icc c d) ∧
      StrictMonoOn T (Icc c d) ∧ BijOn T (Icc c d) (Icc a b) ∧ EqOn s (r ∘ T) (Icc c d) := by
  choose! T M E using fun t (ht : t ∈ Icc c d) => (p401_l44 Q P t ht).exists
  have A : T c = a := P.1.2 (M c (left_mem_Icc.mpr k)) (left_mem_Icc.mpr h)
    ((E c (left_mem_Icc.mpr k)).trans l.symm)
  have B : T d = b := P.1.2 (M d (right_mem_Icc.mpr k)) (right_mem_Icc.mpr h)
    ((E d (right_mem_Icc.mpr k)).trans u.symm)
  have J : InjOn T (Icc c d) := by
    intro x hx y hy e
    exact Q.1.2 hx hy ((E x hx).symm.trans ((congrArg r e).trans (E y hy)))
  have C : ContinuousOn T (Icc c d) := by
    intro t ht
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨V,VU,o,e⟩ := mem_nhds_iff.mp hU
    have F : IsCompact (r '' (Icc a b ∩ Vᶜ)) :=
      (isCompact_Icc.inter_right o.isClosed_compl).image_of_continuousOn
        (P.1.1.2.mono inter_subset_left)
    have N : s t ∉ r '' (Icc a b ∩ Vᶜ) := by
      rintro ⟨x,hx,q⟩
      exact hx.2 ((P.1.2 (M t ht) hx.1 ((E t ht).trans q.symm)) ▸ e)
    filter_upwards [self_mem_nhdsWithin,Q.1.1.2 t ht (F.isClosed.isOpen_compl.mem_nhds N)]
      with x hx hX
    apply VU
    by_contra n
    exact hX ⟨T x,⟨M x hx,n⟩,E x hx⟩
  refine ⟨T,A,B,C,C.strictMonoOn_of_injOn_Icc k (by rwa [A,B]) J,
    ⟨fun t ht => M t ht,J,?_⟩,fun t ht => (E t ht).symm⟩
  intro x hx
  obtain ⟨t,⟨ht,e⟩,_⟩ := p401_l44 P Q x hx
  exact ⟨t,ht,P.1.2 (M t ht) hx ((E t ht).trans e)⟩

-- 401:62-402:9 claim TransitionSpeed | The ratio of chord speeds is exactly the slope of an increasing transition. Pass to relative limits, including at both endpoints.
theorem p401_l62 (h : a ≤ b) (k : c ≤ d) (P : p401_l41 S (Icc a b) r)
    (Q : p401_l41 S (Icc c d) s) (l : r a = s c) (u : r b = s d)
    (V : Velocity r v (Icc a b)) (W : Velocity s w (Icc c d))
    (R : ∀ t ∈ Icc a b, v t ≠ 0) (U : ∀ t ∈ Icc c d, w t ≠ 0) :
    definition_6_4_9 r s a b c d := by
  obtain ⟨T,A,B,C,J,H,E⟩ := p401_l53 h k P Q l u
  refine ⟨T,fun t => ‖w t‖/‖v (T t)‖,H.1,A,B,
    W.1.norm.div (V.1.norm.comp C H.1) (fun t ht => norm_ne_zero_iff.mpr (R _ (H.1 ht))),?_,E⟩
  intro t ht
  have N := norm_pos_iff.mpr (R _ (H.1 ht))
  refine ⟨div_pos (norm_pos_iff.mpr (U t ht)) N,hasDerivWithinAt_iff_tendsto_slope.mpr ?_⟩
  have D : Tendsto T (𝓝[Icc c d \ {t}] t) (𝓝[Icc a b \ {T t}] (T t)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(C t ht).mono_left (nhdsWithin_mono _ sdiff_subset),?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact ⟨H.1 hx.1,fun e => hx.2 (J.injOn hx.1 ht e)⟩
  have L := (hasDerivWithinAt_iff_tendsto_slope.mp (W.2 t ht)).norm
  have M := (hasDerivWithinAt_iff_tendsto_slope.mp (V.2 _ (H.1 ht))).norm.comp D
  apply (L.div M N.ne').congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have ne : x ≠ t := hx.2
  have n := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (show s x ≠ s t from
    fun e => ne (Q.1.2 hx.1 ht e)))
  have e (y) (hy : y ∈ Icc c d) : r (T y) = s y := (E hy).symm
  simp only [smul_eq_mul,Pi.div_apply,Function.comp_apply,slope_def_module,slope_def_field,norm_smul,norm_inv,
    Real.norm_eq_abs,e x hx.1,e t ht]
  rcases ne.lt_or_gt with v|v
  · rw [abs_of_neg (sub_neg.mpr v),abs_of_neg (sub_neg.mpr (J hx.1 ht v))]
    field_simp [n,sub_ne_zero.mpr v.ne,sub_ne_zero.mpr (J hx.1 ht v).ne] <;> ring
  rw [abs_of_pos (sub_pos.mpr v),abs_of_pos (sub_pos.mpr (J ht hx.1 v))]
  field_simp [n,sub_ne_zero.mpr v.ne',sub_ne_zero.mpr (J ht hx.1 v).ne']

abbrev OrientedTransition := @p401_l53
abbrev TransitionSpeed := @p401_l62
end
end Zorich.MathematicalAnalysis1.Chapter06
