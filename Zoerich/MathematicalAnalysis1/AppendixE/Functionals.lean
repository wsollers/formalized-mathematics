import Zoerich.MathematicalAnalysis1.AppendixE.Kernels
import Zoerich.MathematicalAnalysis1.AppendixE.Jump
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

namespace Zoerich.MathematicalAnalysis1.AppendixE
noncomputable section
open Chapter06 ExaminationTopics Filter Topology MeasureTheory Set Function
open scoped ContDiff
variable {a b x : ℝ} {f g : ℝ → ℝ}

-- Move the entire shrinking support into the interior, even for endpoint recovery.
theorem p602_l47 (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ φ : ℕ → p602_l36 a b, ∀ f : ℝ → ℝ, Proper f a b →
      ContinuousWithinAt f (Icc a b) x →
      Tendsto (fun n => equation_e_6 a b f (φ n)) atTop (𝓝 (f x)) := by
  have family (ε : ℝ) (e : 0 < ε) :
      ∃ φ : p602_l36 a b, (∀ t, 0 ≤ φ t) ∧ (∫ t in a..b, φ t) = 1 ∧
        ∀ t, φ t ≠ 0 → dist t x < ε := by
    have k : x ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    obtain ⟨y,hy,d⟩ := Metric.mem_closure_iff.mp k (ε/2) (half_pos e)
    let r := min (ε/2) (min ((y-a)/2) ((b-y)/2))
    have hr : 0 < r := lt_min (half_pos e)
      (lt_min (half_pos (sub_pos.mpr hy.1)) (half_pos (sub_pos.mpr hy.2)))
    let u : ContDiffBump y := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    have s : tsupport (u.normed volume) ⊆ Ioo a b := by
      rw [u.tsupport_normed_eq]
      intro t ht
      have v : |t-y| ≤ r := by simpa [Real.dist_eq,u] using Metric.mem_closedBall.mp ht
      have w : r ≤ min ((y-a)/2) ((b-y)/2) := min_le_right _ _
      constructor <;> linarith [(abs_le.mp v).1,(abs_le.mp v).2,hy.1,hy.2,
        (le_min_iff.mp w).1,(le_min_iff.mp w).2]
    refine ⟨⟨u.normed volume,u.contDiff_normed,u.hasCompactSupport_normed,s⟩,
      u.nonneg_normed,?_,?_⟩
    · exact (intervalIntegral.integral_eq_integral_of_support_subset
        ((subset_tsupport _).trans (s.trans Ioo_subset_Ioc_self))).trans u.integral_normed
    intro t ht
    have v : t ∈ support (u.normed volume) := ht
    rw [u.support_normed_eq] at v
    exact (dist_triangle_right t x y).trans_lt
      ((add_lt_add ((Metric.mem_ball.mp v).trans_le (show r ≤ ε/2 from min_le_left _ _)) d).trans_eq
        (add_halves ε))
  choose φ pos mass near using fun n : ℕ => family (1/((n:ℝ)+1)) (by positivity)
  refine ⟨φ,fun f hf h => Metric.tendsto_nhds.mpr fun ε e => ?_⟩
  obtain ⟨δ,d,H⟩ := Metric.continuousWithinAt_iff.mp h _ (half_pos e)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds d)] with n hn
  have I := (φ n).continuous.intervalIntegrable a b (μ := volume)
  have B : ‖∫ t in a..b, (f t * φ n t - f x * φ n t)‖ ≤ ∫ t in a..b, (ε/2) * φ n t := by
    refine intervalIntegral.norm_integral_le_of_norm_le hab.le
      (Eventually.of_forall fun t ht => ?_) (I.const_mul _)
    by_cases q : φ n t = 0
    · simp [q]
    rw [← sub_mul,norm_mul,Real.norm_eq_abs (φ n t),abs_of_nonneg (pos n t),← dist_eq_norm]
    exact mul_le_mul_of_nonneg_right
      (H (Ioc_subset_Icc_self ht) ((near n t q).trans hn)).le (pos n t)
  rw [intervalIntegral.integral_sub ((bridge hf).1.mul_continuousOn (φ n).continuous.continuousOn)
    (I.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    mass,mul_one,mul_one,← dist_eq_norm] at B
  exact B.trans_lt (half_lt_self e)
abbrev RecoveryIncludingRelativeEndpoints := @p602_l47

abbrev Tests := TestFunction (⊤ : TopologicalSpace.Opens ℝ) ℝ ⊤
abbrev p603_l33 := Module.Dual ℝ Tests
abbrev GeneralizedFunctional := p603_l33

def asForm (A : topic_2_1_9_distribution) : p603_l33 where
  toFun φ := A φ
  map_add' := map_add A
  map_smul' := map_smul A

def p603_l17 (f : ℝ → ℝ) : topic_2_1_9_distribution :=
  UniformConvergenceCLM.ofFun (RingHom.id ℝ) ℝ _
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume f : Tests →L[ℝ] ℝ)
abbrev RegularDistribution := p603_l17

theorem p603_l20 (hf : LocallyIntegrable f volume) (φ : Tests) :
    p603_l17 f φ = ∫ t, f t * φ t := by
  have h : LocallyIntegrableOn f (⊤ : TopologicalSpace.Opens ℝ) volume :=
    hf.locallyIntegrableOn _
  change TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℝ ℝ) volume f φ = _
  rw [TestFunction.integralAgainstBilinCLM_eq_integral h]
  exact integral_congr_ae (Eventually.of_forall fun t => mul_comm _ _)
abbrev WholeLineRegularAction := @p603_l20

theorem p603_l21 (hf : Proper f a b) :
    (∃ L : p602_l36 a b →ₗ[ℝ] ℝ, ∀ φ, L φ = equation_e_6 a b f φ) ∧
    ∀ᵐ x ∂volume, x ∈ Icc a b →
      ∃ φ : ℕ → p602_l36 a b,
        Tendsto (fun n => equation_e_6 a b f (φ n)) atTop (𝓝 (f x)) := by
  constructor
  · refine ⟨{ toFun := fun φ => equation_e_6 a b f φ
              map_add' := ?_
              map_smul' := ?_ },fun _ => rfl⟩
    · intro φ ψ
      change (∫ x in a..b, f x * (φ x + ψ x)) = _
      simp_rw [mul_add]
      exact intervalIntegral.integral_add
        ((bridge hf).1.mul_continuousOn φ.continuous.continuousOn)
        ((bridge hf).1.mul_continuousOn ψ.continuous.continuousOn)
    intro c φ
    change (∫ x in a..b, f x * (c * φ x)) = c * ∫ x in a..b, f x * φ x
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun _ _ => mul_left_comm _ _ _)
  filter_upwards [spread_reg hf,volume.ae_ne a] with x h n hx
  obtain ⟨φ,H⟩ := p602_l47 hf.1 hx
  exact ⟨φ,H f hf (h ⟨hx.1.lt_of_ne n.symm,hx.2⟩)⟩
abbrev LinearActionAndAlmostEverywhereRecovery := @p603_l21

abbrev p603_l29 : topic_2_1_9_distribution := Distribution.delta 0
abbrev DeltaFunctional := p603_l29

def p603_l31 (A : p603_l33) := ∃ f : ℝ → ℝ, LocallyIntegrable f volume ∧
  ∀ φ : Tests, A φ = ∫ t, f t * φ t
abbrev RegularFunctional := p603_l31

def p603_l32 (A : p603_l33) := ¬ p603_l31 A
abbrev SingularFunctional := p603_l32

lemma unitTest : ∃ φ : Tests, φ 0 = 1 := by
  let u : ContDiffBump (0 : ℝ) := ⟨1,2,one_pos,by norm_num⟩
  exact ⟨⟨u,u.contDiff,u.hasCompactSupport,subset_univ _⟩,
    u.one_of_mem_closedBall (Metric.mem_closedBall_self u.rIn_pos.le)⟩

theorem p603_l25 : p603_l32 (asForm p603_l29) := by
  rintro ⟨f,hf,H⟩
  have h := (isOpen_compl_singleton (x := (0 : ℝ))).ae_eq_zero_of_integral_contDiff_smul_eq_zero
    (hf.locallyIntegrableOn _) (by
      intro g c s u
      have z : g 0 = 0 := by
        by_contra n
        exact (u (subset_tsupport g n)) rfl
      let φ : Tests := ⟨g,c,s,subset_univ _⟩
      have E : g 0 = ∫ t, f t * g t := H φ
      simpa only [smul_eq_mul,mul_comm,z] using E.symm)
  have Z : ∀ᵐ x ∂volume, f x = 0 := by
    filter_upwards [h,volume.ae_ne (0 : ℝ)] with x hx n using hx n
  obtain ⟨φ,q⟩ := unitTest
  have W : φ 0 = 0 := (H φ).trans (by
    apply integral_eq_zero_of_ae
    filter_upwards [Z] with x hx; simp [hx])
  exact one_ne_zero (q.symm.trans W)
abbrev DeltaHasNoLocallyIntegrableRepresentative := p603_l25

theorem p603_l34_corrected (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    p603_l17 f = p603_l17 g ↔ f =ᵐ[volume] g := by
  constructor
  · intro h
    apply ae_eq_of_integral_contDiff_smul_eq hf hg
    intro k c s
    let φ : Tests := ⟨k,c,s,subset_univ _⟩
    have q := p603_l20 hf φ
    rw [h,p603_l20 hg] at q
    simpa only [smul_eq_mul,mul_comm] using
      (show (∫ t, f t * k t) = ∫ t, g t * k t from q.symm)
  intro h
  apply UniformConvergenceCLM.ext
  intro φ
  rw [p603_l20 hf,p603_l20 hg]
  exact integral_congr_ae (h.mono fun x e => by simp [e])
abbrev FaithfulnessModuloNullSets := @p603_l34_corrected

theorem p603_l34_obstruction :
    ∃ f g : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable g volume ∧
      f ≠ g ∧ p603_l17 f = p603_l17 g := by
  let f := ({0} : Set ℝ).indicator (fun _ => (1:ℝ))
  have e : f =ᵐ[volume] (fun _ => (0:ℝ)) := by
    filter_upwards [volume.ae_ne (0 : ℝ)] with x hx; simp [f,hx]
  have z : Integrable (fun _ => (0:ℝ)) volume := integrable_zero _ _ _
  have w := (z.congr e.symm).locallyIntegrable
  refine ⟨f,_,w,z.locallyIntegrable,fun h => ?_,(p603_l34_corrected w z.locallyIntegrable).mpr e⟩
  simpa [f] using congrFun h 0
abbrev InvisiblePointChange := p603_l34_obstruction

end
end Zoerich.MathematicalAnalysis1.AppendixE
