import Tao.Analysis1.Chapter10.Inverse
import Mathlib.Topology.Order.MonotoneContinuity

/-! §6.7, PDF 149. For a global differentiable bijection of
the real line the inverse is continuous by strict monotonicity.
For a C¹ map, the sign of the derivative persists on a small
closed interval and gives a bijection on the open interval. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Filter Topology Tao.Analysis1.Chapter09 Tao.Analysis1.Chapter10

variable {f g D : ℝ → ℝ} {x L : ℝ}

theorem continuousRealInverse (hc : Continuous f) (hl : Function.LeftInverse g f)
    (hr : Function.RightInverse g f) : Continuous g := by
  have hs : Function.Surjective g := hl.surjective
  rcases hc.strictMono_of_inj hl.injective with hm|hm
  · have hu : Monotone g := by
      intro a b hab
      rw [← hm.le_iff_le,hr a,hr b]
      exact hab
    exact hu.continuous_of_surjective hs
  · have hu : Antitone g := by
      intro a b hab
      rw [← hm.le_iff_ge,hr a,hr b]
      exact hab
    exact hu.dual_right.continuous_of_surjective (show Function.Surjective
      (fun t => OrderDual.toDual (g t)) from hs)

theorem p149_l21 (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (hd : Differentiable ℝ f) (hx : HasDerivAt f L x) (hn : L ≠ 0) :
    HasDerivAt g (1/L) (f x) := by
  have hc := continuousRealInverse hd.continuous hl hr
  apply wholeD.mp
  exact theorem_10_4_2 (mapsTo_univ _ _) (mapsTo_univ _ _)
    ⟨fun t _ => hl t,fun t _ => hr t⟩ rfl (wholeD.mpr hx) hc.continuousWithinAt hn

abbrev RealInverseDerivative := @p149_l21

theorem p149_l28 (hc : Continuous D) (hn : D x ≠ 0) :
    ∃ a b, x ∈ Ioo a b ∧ ((∀ t ∈ Icc a b, 0 < D t) ∨ (∀ t ∈ Icc a b, D t < 0)) := by
  rcases lt_or_gt_of_ne hn with h|h
  · obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds h))
    refine ⟨x-δ/2,x+δ/2,⟨by linarith,by linarith⟩,.inr fun t ht => hu ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]
  · obtain ⟨δ,hδ,hu⟩ := Metric.mem_nhds_iff.mp
      (hc.continuousAt.preimage_mem_nhds (Ioi_mem_nhds h))
    refine ⟨x-δ/2,x+δ/2,⟨by linarith,by linarith⟩,.inl fun t ht => hu ?_⟩
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [ht.1,ht.2]

abbrev LocalDerivativeSign := @p149_l28

theorem p149_l31 (hd : ∀ t, HasDerivAt f (D t) t) (hc : Continuous D) (hn : D x ≠ 0) :
    ∃ a b, x ∈ Ioo a b ∧ (StrictMonoOn f (Icc a b) ∨ StrictAntiOn f (Icc a b)) := by
  obtain ⟨a,b,hx,h⟩ := p149_l28 hc hn
  have hu : DomainDifferentiable (Icc a b) f := fun t ht ha =>
    ⟨_,definition_10_1_1_iff.mpr ⟨ht,ha,(hd t).hasDerivWithinAt⟩⟩
  have he (t) (ht : t ∈ Icc a b) (u) (ht' : HasSlope (Icc a b) f t u) : u = D t :=
    corollary_9_3_13 ht'.2 (definition_10_1_1_iff.mpr
      ⟨ht,ht'.2.1,(hd t).hasDerivWithinAt⟩).2
  refine ⟨a,b,hx,?_⟩
  rcases h with hp|hp
  · exact .inl (proposition_10_3_3_pos (hx.1.trans hx.2) hu
      fun t ht u h' => (he t ht u h').symm ▸ hp t ht)
  · exact .inr (proposition_10_3_3_neg (hx.1.trans hx.2) hu
      fun t ht u h' => (he t ht u h').symm ▸ hp t ht)

abbrev LocalStrictMonotonicity := @p149_l31

theorem p149_l32 (hd : ∀ t, HasDerivAt f (D t) t) (hc : Continuous D) (hn : D x ≠ 0) :
    ∃ U V, x ∈ U ∧ f x ∈ V ∧ IsOpen U ∧ IsOpen V ∧ BijOn f U V := by
  obtain ⟨a,b,hx,h⟩ := p149_l31 hd hc hn
  have hu : ContinuousOn f (Icc a b) := fun t _ => (hd t).continuousAt.continuousWithinAt
  refine ⟨Ioo a b,f '' Ioo a b,hx,mem_image_of_mem _ hx,isOpen_Ioo,?_,?_⟩
  · rcases h with h|h
    · rw [hu.image_Ioo_of_strictMonoOn (hx.1.trans hx.2).le h]
      exact isOpen_Ioo
    · rw [hu.image_Ioo_of_strictAntiOn (hx.1.trans hx.2).le h]
      exact isOpen_Ioo
  · rcases h with h|h <;> exact (h.injOn.mono Ioo_subset_Icc_self).bijOn_image

abbrev RealLocalInverse := @p149_l32

end

end Tao.Analysis2.Chapter06
