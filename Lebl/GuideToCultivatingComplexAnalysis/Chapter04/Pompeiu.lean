import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Green

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter04
open Complex Set Filter MeasureTheory Metric Chapter02 Chapter03
open scoped Real
open scoped Topology ComplexConjugate
variable {U V K : Set ℂ} {A : List (ℤ × Track U)} {z : ℂ} {f : ℂ → ℂ}

def areaKernel (f : ℂ → ℂ) (z w : ℂ) := Dbar f w / (w-z)

theorem exercise_4_6_3 (a : Cycle A) (o : IsOpen V) (m : Filled A ∪ trace A ⊆ V)
    (d : ContDiffOn ℝ 1 f V) (z : ℂ) : IntegrableOn (areaKernel f z) (Filled A) := by
  have k := filledCompact a
  have L : LocallyIntegrable (fun w : ℂ => w⁻¹) volume := by
    apply locallyIntegrable_of_norm_le_rpow (α := 1) (C := 1) (by simp) (by norm_num)
    · exact Eventually.of_forall fun w => by simp [Real.rpow_neg (norm_nonneg _)]
    · exact measurable_inv.aestronglyMeasurable
  have T := measurePreserving_add_right (volume : Measure ℂ) (-z)
  have I : IntegrableOn (fun w => (w-z)⁻¹) (closure (Filled A)) := by
    simpa only [Function.comp_def,sub_eq_add_neg] using
      (T.integrableOn_image (Homeomorph.addRight (-z)).isClosedEmbedding.measurableEmbedding).mp
        (L.integrableOn_isCompact (k.image (continuous_id.add continuous_const)))
  have c := (partialContinuous o d).2.mono ((filledClosure a).trans m)
  unfold areaKernel; simpa only [div_eq_mul_inv,mul_comm,Pi.mul_def] using! (I.mul_continuousOn c k).mono_set
    (show Filled A ⊆ closure (Filled A) from subset_closure)
abbrev AreaPoleIntegrability := @exercise_4_6_3

theorem p115_l33 (a : Cycle A) (o : IsOpen V) (m : Filled A ∪ trace A ⊆ V)
    (d : ContDiffOn ℝ 1 f V) (z : ℂ) :
    Tendsto (fun r : ℝ => ∫ w in Filled A \ closedBall z r, areaKernel f z w)
      (𝓝[>] 0) (𝓝 (∫ w in Filled A, areaKernel f z w)) := by
  let B := fun r : ℝ => (closedBall z r)ᶜ
  let F := fun r => (B r).indicator (areaKernel f z)
  have h := exercise_4_6_3 a o m d z
  have b (r) : MeasurableSet (B r) := measurableSet_closedBall.compl
  have e : ∀ᵐ w ∂volume.restrict (Filled A),
      Tendsto (fun r => F r w) (𝓝[>] (0:ℝ)) (𝓝 (areaKernel f z w)) := by
    refine Eventually.of_forall fun w => tendsto_const_nhds.congr' ?_
    by_cases j : w = z
    · subst w
      exact Eventually.of_forall fun r => by simp [F,Set.indicator,areaKernel]
    filter_upwards [eventually_lt_nhds (dist_pos.mpr j) |>.filter_mono
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with r hr
    exact (indicator_of_mem (show w ∈ B r by simpa [B,mem_closedBall] using hr) _).symm
  have c := tendsto_integral_filter_of_dominated_convergence
    (F := F) (fun w => ‖areaKernel f z w‖)
    (Eventually.of_forall fun r => h.aestronglyMeasurable.indicator (b r))
    (Eventually.of_forall fun r => Eventually.of_forall fun w => by
      unfold F; rw [Set.indicator]; split <;> simp) h.norm e
  simpa only [F,setIntegral_indicator (b _),B,sdiff_eq] using c
abbrev ExcisedAreaLimit := @p115_l33

theorem exercise_4_6_4 (z : ℂ) :
    Dbar (conj : ℂ → ℂ) z ≠ 0 ∧
    (∀ w ≠ z, Dbar (fun v => (w-v)⁻¹) z = 0) ∧
    ¬ ContinuousAt (fun v : ℂ => (z-v)⁻¹) z := by
  refine ⟨by rw [(p032_l32 z).2.2.2.1]; exact one_ne_zero,fun w h =>
    (p033_l03 ((differentiableAt_const w |>.sub differentiableAt_fun_id).inv
      (sub_ne_zero.mpr h))).2.1,?_⟩
  intro h
  have e : Tendsto (fun v : ℂ => (z-v) * (z-v)⁻¹) (𝓝[≠] z) (𝓝 0) := by
    simpa using! (((continuousAt_const (y := z)).sub continuousAt_id).mul h).tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[≠] z ≤ 𝓝 z)
  apply zero_ne_one (tendsto_nhds_unique e (tendsto_const_nhds.congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact (mul_inv_cancel₀ (sub_ne_zero.mpr (Ne.symm (show v ≠ z from hv)))).symm
abbrev MovingPoleObstruction := exercise_4_6_4

theorem p115_l50 (n : z ∉ trace A) {G : ℂ → ℂ}
    (h : ∀ᶠ w in 𝓝 z, conj w = τ⁻¹*CauchySum A conj w - (π:ℂ)⁻¹ * G w) :
    ¬ DifferentiableAt ℂ G z := by
  intro d
  have c := sumHolo (A := A) continuous_conj.continuousOn z n
  have j : DifferentiableAt ℂ (conj : ℂ → ℂ) z :=
    ((c.const_mul τ⁻¹).sub (d.const_mul (π:ℂ)⁻¹)).congr_of_eventuallyEq h
  exact (exercise_4_6_4 z).1 (p033_l03 j).2.1
abbrev AreaTermCannotBeHolomorphic := @p115_l50

theorem p116_l10 (h : DifferentiableAt ℝ f z) {p : ℂ} (l : z ≠ p) :
    Dbar (fun w => f w / (w-p)) z = areaKernel f p z := by
  let g := fun w => (w-p)⁻¹
  have t : DifferentiableAt ℂ g z := (differentiableAt_fun_id.sub_const p).inv (sub_ne_zero.mpr l)
  have D := h.hasFDerivAt.mul t.real_of_complex.hasFDerivAt
  simp only [areaKernel,div_eq_mul_inv]
  refine (exercise_2_2_6 D.differentiableAt (Dz f z * g z + f z * Dz g z)
    (Dbar f z * g z) ?_).2
  intro v
  rw [D.fderiv]
  simp [splitD h,splitD t.real_of_complex,(p033_l03 t).2.1]
  <;> ring
abbrev DifferentiateAreaQuotient := @p116_l10

theorem p116_l31 (c : ContinuousOn f V) (v : V ∈ 𝓝 z) :
    Tendsto (fun r : ℝ => transform z r f z) (𝓝[>] 0) (𝓝 (f z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,m⟩ := Metric.continuousAt_iff.mp (c.continuousAt v) (ε/2) (half_pos hε)
  obtain ⟨ρ,hρ,k⟩ := Metric.mem_nhds_iff.mp v
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (lt_min hδ hρ)).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with r (hr : 0 < r) H
  obtain ⟨h,h'⟩ := lt_min_iff.mp H
  have i : CircleIntegrable (fun w => f z/(w-z)) z r :=
    (continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (by rintro rfl; simp [Ne.symm hr.ne'] at hw))).circleIntegrable hr.le
  have q : (∮ w in C(z,r), f z/(w-z)) = f z*τ := by
    simp only [div_eq_mul_inv,circleIntegral.integral_const_mul,
      circleIntegral.integral_sub_center_inv _ hr.ne',τ]
  have e : CircleIntegrable (fun w => f w/(w-z)) z r := by
    have t : ContinuousOn f (sphere z r) :=
      c.mono (sphere_subset_closedBall.trans ((closedBall_subset_ball h').trans k))
    exact (t.div (continuousOn_id.sub continuousOn_const)
      (fun w hw => sub_ne_zero.mpr (by rintro rfl; simp [Ne.symm hr.ne'] at hw))).circleIntegrable hr.le
  have J := circleIntegral.norm_integral_le_of_norm_le_const
    (f := fun w => f w/(w-z) - f z/(w-z)) (c := z) (C := ε/2/r) hr.le (fun w hw => by
      rw [← sub_div,norm_div,← dist_eq_norm,← dist_eq_norm,mem_sphere.mp hw]
      exact div_le_div_of_nonneg_right (m (by rwa [mem_sphere.mp hw])).le hr.le)
  rw [circleIntegral.integral_sub e i,q] at J
  rw [dist_eq_norm,transform,show (τ⁻¹ * ∮ w in C(z,r), f w/(w-z)) - f z =
    τ⁻¹*((∮ w in C(z,r), f w/(w-z))-f z*τ) by field_simp [tau_ne],
    norm_mul,norm_inv,normTau]
  refine (mul_le_mul_of_nonneg_left J (by positivity : 0 ≤ (2*π)⁻¹)).trans_lt ?_
  field_simp; linarith
abbrev ShrinkingCircleLimit := @p116_l31

theorem exercise_4_6_5_reduction (a : Cycle A) (h : ShortGreen A) (o : IsOpen V)
    (m : Filled A ∪ trace A ⊆ V) (d : ContDiffOn ℝ 1 f V)
    (n : z ∉ Filled A ∪ trace A) :
    τ⁻¹*CauchySum A f z - (π:ℂ)⁻¹ * (∫ w in Filled A, areaKernel f z w) = 0 := by
  have v : Filled A ∪ trace A ⊆ V \ {z} := fun _ hw => ⟨m hw,ne_of_mem_of_not_mem hw n⟩
  have e := h _ (fun w => f w / (w-z)) (o.sdiff isClosed_singleton) v
    (by
      simp only [div_eq_mul_inv]
      have C : ContDiffOn ℝ 1 (fun w : ℂ => w-z) (V \ {z}) := by fun_prop
      exact (d.mono sdiff_subset).mul (C.inv fun w hw => sub_ne_zero.mpr hw.2))
  have j := setIntegral_congr_fun (μ := volume) (filledOpen a).measurableSet
    (show EqOn (Dbar (fun w => f w / (w-z))) (areaKernel f z) (Filled A) from
      fun w hw => p116_l10 ((d.differentiableOn one_ne_zero _ (m (.inl hw))).differentiableAt
        (o.mem_nhds (m (.inl hw)))) (v (.inl hw)).2)
  rw [CauchySum,e,j,τ]
  field_simp [I_ne_zero,Real.pi_ne_zero]; ring
abbrev ExteriorGreenReduction := @exercise_4_6_5_reduction

def excise (A : List (ℤ × Track univ)) (z : ℂ) {r : ℝ} (hr : 0 < r) :=
  difference A (roundChain hr (subset_univ (sphere z r)))

theorem p115_l52 {A : List (ℤ × Track univ)} (a : UnitCycle A) {r : ℝ} (hr : 0 < r)
    (b : closedBall z r ⊆ Filled A) :
    UnitCycle (excise A z hr) ∧ Filled (excise A z hr) = Filled A \ closedBall z r ∧
    trace (excise A z hr) = trace A ∪ sphere z r := by
  have tr : trace (excise A z hr) = trace A ∪ sphere z r := by
    rw [excise,difference,traceAdd,traceScale,roundTrace]
  classical
  have e (w) (hw : w ∉ trace (excise A z hr)) :
      Winding (excise A z hr) w = if w ∈ closedBall z r then 0 else Winding A w := by
    rw [excise,windSub]
    split
    · rename_i j
      have l := (mem_closedBall.mp j).lt_of_ne (fun t => hw (by
        rw [tr]; exact .inr (mem_sphere.mpr t)))
      rw [(b j).2,(exercise_4_1_6 _ _).1 (mem_ball.mpr l),sub_self]
    · rename_i j
      rw [(exercise_4_1_6 _ _).2 j,sub_zero]
  refine ⟨⟨appendCycle a.1 (scaleCycle _ (roundCycle _ _)),fun w hw => ?_⟩,?_,tr⟩
  · rw [e w hw]
    split
    · exact .inl rfl
    exact a.2 w fun t => hw (by rw [tr]; exact .inl t)
  ext w
  constructor
  · rintro ⟨h,k⟩
    rw [e w h] at k
    split at k
    · exact (zero_ne_one k).elim
    exact ⟨⟨fun t => h (by rw [tr]; exact .inl t),k⟩,by assumption⟩
  · rintro ⟨⟨h,k⟩,j⟩
    have t : w ∉ trace (excise A z hr) := by
      rw [tr]; exact fun u => u.elim h (fun v => j (sphere_subset_closedBall v))
    exact ⟨t,by rw [e w t,if_neg j,k]⟩
abbrev ExcisedCycle := @p115_l52

theorem theorem_4_6_3_reduction {A : List (ℤ × Track univ)} (a : UnitCycle A)
    (green : ∀ B : List (ℤ × Track univ), UnitCycle B → ShortGreen B)
    (o : IsOpen V) (m : Filled A ∪ trace A ⊆ V) (d : ContDiffOn ℝ 1 f V)
    (k : z ∈ Filled A) :
    f z = τ⁻¹*CauchySum A f z - (π:ℂ)⁻¹ * ∫ w in Filled A, areaKernel f z w := by
  have t := (tendsto_const_nhds (x := τ⁻¹*CauchySum A f z)).sub
    ((p115_l33 a.1 o m d z).const_mul (π:ℂ)⁻¹)
  apply tendsto_nhds_unique (p116_l31 d.continuousOn (o.mem_nhds (m (.inl k))))
  apply t.congr'
  obtain ⟨ρ,hρ,u⟩ := Metric.mem_nhds_iff.mp ((filledOpen a.1).mem_nhds k)
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hρ).filter_mono
    (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)] with r (hr : 0 < r) H
  have b := (closedBall_subset_ball H).trans u
  obtain ⟨c,e,g⟩ := p115_l52 a hr b
  have M : Filled (excise A z hr) ∪ trace (excise A z hr) ⊆ V := by
    rw [e,g]
    exact union_subset (sdiff_subset.trans (subset_union_left.trans m))
      (union_subset (subset_union_right.trans m)
        (sphere_subset_closedBall.trans (b.trans (subset_union_left.trans m))))
  have n : z ∉ Filled (excise A z hr) ∪ trace (excise A z hr) := by
    rw [e,g]
    exact fun j => j.elim (fun l => l.2 (mem_closedBall_self hr.le))
      (fun i => i.elim k.1 (fun w => hr.ne' (by simpa [mem_sphere] using (mem_sphere.mp w).symm)))
  have q := exercise_4_6_5_reduction c.1 (green _ c) o M d n
  rw [e,CauchySum,excise,subtractAlong,roundAlong] at q
  unfold transform CauchySum
  linear_combination q
abbrev PompeiuFromGreen := @theorem_4_6_3_reduction

end Lebl.GuideToCultivatingComplexAnalysis.Chapter04
