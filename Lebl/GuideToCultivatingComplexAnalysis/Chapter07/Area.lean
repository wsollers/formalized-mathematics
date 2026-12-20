import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Means
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex MeasureTheory InnerProductSpace
open scoped Topology Real ENNReal
variable {u v : ℂ → ℝ} {U : Set ℂ} {p : ℂ} {r : ℝ}

private lemma area (p : ℂ) (a : 0 < r) :
    volume.real (closedBall p r) = π*r^2 := by
  simp [Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal a.le,NNReal.coe_real_pi,mul_comm]

private lemma areaIdentity (a : 0 < r) (h : Harmonic u (closedBall p r)) :
    (∫ z in closedBall p r, u z) = π*r^2*u p := by
  let D := closedBall (0:ℂ) r
  let T := fun t : ℝ => _root_.rotation (Circle.exp t)
  let F := fun t z => u (p + T t z)
  have k : ContinuousOn (Function.uncurry F) (Icc 0 (2*π) ×ˢ D) := by
    have c : Continuous (fun x : ℝ × ℂ => p + T x.1 x.2) := by
      simp only [T,rotation_apply,Circle.coe_exp]; fun_prop
    exact h.contDiffOn.continuousOn.comp c.continuousOn fun x hx => by
      simpa [mem_closedBall,D,dist_eq_norm] using hx.2
  have swap : (∫ t in (0:ℝ)..2*π, ∫ z in D, F t z) =
      ∫ z in D, (∫ t in (0:ℝ)..2*π, F t z) := by
    apply intervalIntegral_integral_swap
    rw [Measure.prod_restrict,uIoc_of_le Real.two_pi_pos.le]
    exact (k.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall ..))).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have disk (t : ℝ) : (∫ z in D, F t z) = ∫ z in closedBall p r, u z := by
    have l := (T t).measurePreserving.setIntegral_image_emb
      (T t).toHomeomorph.isOpenEmbedding.measurableEmbedding (fun z => u (p+z)) D
    have m := (measurePreserving_add_left volume p).setIntegral_image_emb
      (Homeomorph.addLeft p).isOpenEmbedding.measurableEmbedding u D
    have E : (fun z => p+z) '' D = closedBall p r := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩; simpa [D,mem_closedBall,dist_eq_norm] using hx
      exact fun hz => ⟨z-p,by simpa [D,mem_closedBall,dist_eq_norm] using hz,by abel⟩
    rw [E] at m
    rw [show T t '' D = D by simp [D,LinearIsometryEquiv.image_closedBall]] at l
    exact l.symm.trans m.symm
  have orbit (z) (hz : z ∈ D) : (∫ t in (0:ℝ)..2*π, F t z) = 2*π*u p := by
    have g : Harmonic (fun w : ℂ => u (p+w*z)) (closedBall 0 |(1:ℝ)|) := by
      intro w hw
      apply pullAt (h _ _) (show AnalyticAt ℂ (fun w => p+w*z) w by fun_prop)
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_mul]
      rw [abs_one] at hw
      exact (mul_le_of_le_one_left (norm_nonneg z) (mem_closedBall_zero_iff.mp hw)).trans
        (mem_closedBall_zero_iff.mp hz)
    have m := HarmonicOnNhd.circleAverage_eq g
    rw [Real.circleAverage_def,smul_eq_mul,inv_mul_eq_iff_eq_mul₀ Real.two_pi_pos.ne'] at m
    simpa [F,T,rotation_apply,Circle.coe_exp,circleMap] using m
  simp_rw [disk] at swap
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,
    setIntegral_congr_fun measurableSet_closedBall orbit,setIntegral_const,smul_eq_mul,
    show volume.real D = π*r^2 from area _ a] at swap
  apply mul_left_cancel₀ Real.two_pi_pos.ne'
  rw [swap]; ring

private def areaMeans (u : ℂ → ℝ) (U : Set ℂ) :=
  ∀ p r, 0 < r → closedBall p r ⊆ U → (∫ z in closedBall p r, u z) = π*r^2*u p

private lemma subMeanArea (k : ContinuousOn u U) (c : ContinuousOn v U)
    (m : areaMeans u U) (n : areaMeans v U) : areaMeans (u-v) U := by
  intro p r a s
  simp only [Pi.sub_apply]
  rw [integral_sub ((k.mono s).integrableOn_compact (isCompact_closedBall _ _))
    ((c.mono s).integrableOn_compact (isCompact_closedBall _ _)),m _ _ a s,n _ _ a s,
    mul_sub]

private lemma areaMaximum (a : 0 < r) (k : ContinuousOn u (closedBall p r))
    (m : areaMeans u (ball p r)) (b : EqOn u 0 (sphere p r)) :
    ∀ z ∈ closedBall p r, u z ≤ 0 := by
  obtain ⟨x,hx,j⟩ := (isCompact_closedBall p r).exists_isMaxOn ⟨p,mem_closedBall_self a.le⟩ k
  have w := k.upperSemicontinuousOn.isCompact_inter_preimage_Ici (isCompact_closedBall p r) (u x)
  obtain ⟨y,⟨hy,l⟩,M⟩ := w.exists_isMaxOn ⟨x,hx,show u x ≤ u x from le_rfl⟩ continuous_re.continuousOn
  change u x ≤ u y at l
  rcases (mem_closedBall.mp hy).eq_or_lt with f|f
  · exact fun _ hz => (j hz).trans (l.trans_eq (b (mem_sphere.mpr f)))
  obtain ⟨s,d,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds (mem_ball.mpr f))
  have c := k.mono (t.trans ball_subset_closedBall)
  have e : u =ᵐ[volume.restrict (closedBall y s)] fun _ => u y := by
    apply (integral_eq_iff_of_ae_le (c.integrableOn_compact (isCompact_closedBall _ _))
      (integrableOn_const (isCompact_closedBall ..).measure_lt_top.ne)
      ((ae_restrict_mem measurableSet_closedBall).mono fun _ hz =>
        (j (ball_subset_closedBall (t hz))).trans l)).mp
    rw [m _ _ d t,setIntegral_const,smul_eq_mul,area _ d]
  have q := Measure.eqOn_of_ae_eq e c continuousOn_const
    (by rw [interior_closedBall _ d.ne',closure_ball _ d.ne'])
  have A : y+(s:ℂ) ∈ closedBall y s := by simp [mem_closedBall,dist_eq_norm,abs_of_pos d]
  have := M (show y+(s:ℂ) ∈ closedBall p r ∩ u ⁻¹' Ici (u x) from
    ⟨ball_subset_closedBall (t A),l.trans (q A).ge⟩)
  simp at this; linarith

theorem exercise_7_2_17 (o : IsOpen U) (k : ContinuousOn u U) :
    Harmonic u U ↔ ∀ p r, 0 < r → closedBall p r ⊆ U →
      u p = (π*r^2)⁻¹ * ∫ z in closedBall p r, u z := by
  refine ⟨fun h p r a s => by rw [areaIdentity a (h.mono s),inv_mul_cancel_left₀
    (by positivity : π*r^2 ≠ 0)],fun m p hp => ?_⟩
  obtain ⟨r,a,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hp)
  obtain ⟨h,c,e⟩ := corollary_7_2_4 a (k.mono (sphere_subset_closedBall.trans s))
  let v := extension p r u
  have A : areaMeans u (ball p r) := fun x t b l =>
    (inv_mul_eq_iff_eq_mul₀ (by positivity : π*t^2 ≠ 0)).mp
      (m x t b (l.trans (ball_subset_closedBall.trans s))).symm
  have B : areaMeans v (ball p r) := fun _ _ b l => areaIdentity b (h.mono l)
  have K := k.mono s
  have N := K.mono ball_subset_closedBall
  have L := c.mono ball_subset_closedBall
  have l := areaMaximum a (K.sub c) (subMeanArea N L A B) (fun z hz => by simp [e hz])
  have j := areaMaximum a (c.sub K) (subMeanArea L N B A) (fun z hz => by simp [e hz])
  exact harmCongr isOpen_ball h (fun z hz => le_antisymm
    (sub_nonpos.mp (j z (ball_subset_closedBall hz)))
    (sub_nonpos.mp (l z (ball_subset_closedBall hz)))) p (mem_ball_self a)
abbrev DiscMeanCharacterization := @exercise_7_2_17

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
