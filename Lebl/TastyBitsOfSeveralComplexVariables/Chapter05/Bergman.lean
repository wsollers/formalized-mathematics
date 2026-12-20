import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Radial
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Chapter01 MeasureTheory Filter Set Metric Complex
open scoped InnerProductSpace ComplexConjugate Real Topology ENNReal
variable {n : ℕ} {U K : Set (Space n)} {z : Space n} {r : ℝ}

abbrev bulk (U : Set (Space n)) := (volume : Measure (Space n)).restrict U
abbrev BulkL2 (U : Set (Space n)) := Lp ℂ 2 (bulk U)

def p160_l35 (U : Set (Space n)) : Submodule ℂ (BulkL2 U) where
  carrier := {F | ∃ f : Space n → ℂ, DifferentiableOn ℂ f U ∧ f =ᵐ[bulk U] F}
  zero_mem' := ⟨0,differentiableOn_const 0,(Lp.coeFn_zero _ _ _).symm⟩
  add_mem' := by
    rintro F G ⟨f,d,h⟩ ⟨g,e,k⟩
    exact ⟨f+g,d.add e,(h.add k).trans (Lp.coeFn_add F G).symm⟩
  smul_mem' := by
    rintro c F ⟨f,d,h⟩
    refine ⟨c • f,d.const_smul c,?_⟩
    filter_upwards [h,Lp.coeFn_smul c F] with x hx he
    simp [he,hx]
abbrev Bergman := @p160_l35

abbrev A (U : Set (Space n)) := ↥(p160_l35 U)
def rep (F : A U) : Space n → ℂ := Classical.choose F.property
lemma rep_diff (F : A U) : DifferentiableOn ℂ (rep F) U :=
  (Classical.choose_spec F.property).1
lemma rep_ae (F : A U) : rep F =ᵐ[bulk U] F.val := (Classical.choose_spec F.property).2

def embed {f : Space n → ℂ} (d : DifferentiableOn ℂ f U) (m : MemLp f 2 (bulk U)) : A U :=
  ⟨m.toLp f,f,d,m.coeFn_toLp.symm⟩

lemma rep_embed {f : Space n → ℂ} (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (m : MemLp f 2 (bulk U)) : EqOn (rep (embed d m)) f U :=
  Measure.eqOn_open_of_ae_eq ((rep_ae _).trans m.coeFn_toLp) o
    (rep_diff _).continuousOn d.continuousOn

theorem p160_l48 (F G : A U) :
    ⟪G,F⟫_ℂ = ∫ x in U, rep F x * conj (rep G x) := by
  change ⟪G.val,F.val⟫_ℂ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [rep_ae F,rep_ae G] with x hx hy
  rw [hx,hy,RCLike.inner_apply]
abbrev BergmanInnerProduct := @p160_l48

theorem p160_l39 (F : A U) :
    IntegrableOn (fun x => ‖rep F x‖^2) U ∧ ‖F‖^2 = ∫ x in U, ‖rep F x‖^2 := by
  have m := (Lp.memLp F.val).ae_eq (rep_ae F).symm
  refine ⟨(memLp_two_iff_integrable_sq_norm m.1).mp m,?_⟩
  have e := p160_l48 F F
  simp only [inner_self_eq_norm_sq_to_K,fun x => (Chapter00.p006_l28 x).1,
    ← ofReal_pow,integral_complex_ofReal] at e
  apply Complex.ofReal_injective; rw [Complex.ofReal_pow]; exact e
abbrev BergmanSquareNorm := @p160_l39

lemma pair_bound {D : Set (Space n)} (m : MeasurableSet D) (s : D ⊆ U)
    (b : volume D < ∞) {F : BulkL2 U} {f : Space n → ℂ} (h : f =ᵐ[bulk U] F) :
    ‖∫ x in D, f x‖ ≤ Real.sqrt (volume.real D) * ‖F‖ := by
  have e : bulk U D = volume D := by rw [bulk,Measure.restrict_apply m,inter_eq_self_of_subset_left s]
  have j : bulk U D ≠ ∞ := by rwa [e,← lt_top_iff_ne_top]
  have lim := norm_inner_le_norm (𝕜 := ℂ) (indicatorConstLp 2 m j (1 : ℂ)) F
  rw [L2.inner_indicatorConstLp_one,← setIntegral_congr_ae m (h.mono fun _ he _ => he),
    norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,Measure.real,e,
    Measure.restrict_restrict m,inter_eq_self_of_subset_left s] at lim
  simpa [Real.sqrt_eq_rpow,Measure.real] using lim

theorem p161_l10 (z : Space n) (p : 0 < r) :
    volume.real (ball z r) = π^n * r^(2*n) := by
  rw [Measure.real,volume_pi_ball z p]
  simp [Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_ofReal p.le,
    NNReal.coe_real_pi,pow_mul,mul_pow,mul_comm]
  rw [← pow_mul,← pow_mul,mul_comm]
abbrev PolydiscVolume := @p161_l10

lemma box_estimate (o : IsOpen U) (p : 0 < r) (s : closedBall z r ⊆ U)
    {F : BulkL2 U} {f : Space n → ℂ} (d : DifferentiableOn ℂ f U) (e : f =ᵐ[bulk U] F) :
    ‖f z‖ ≤ (Real.sqrt (π^n * r^(2*n)))⁻¹ * ‖F‖ := by
  have a := exercise_1_2_10 (a := z) (r := ⟨fun _ => r,fun _ => p⟩) o
    (by rw [p013_l21 z p]; exact closure_ball_subset_closedBall.trans s) (of_joint o d)
  rw [p013_l21 z p] at a
  have t := pair_bound measurableSet_ball (ball_subset_closedBall.trans s)
    measure_ball_lt_top e
  rw [a,norm_smul,Real.norm_eq_abs,p161_l10 z p,abs_of_pos (by positivity)]
  rw [p161_l10 z p] at t
  refine (mul_le_mul_of_nonneg_left t (by positivity)).trans_eq ?_
  have q : 0 < π^n * r^(2*n) := by positivity
  field_simp
  rw [Real.sq_sqrt q.le]

theorem lemma_5_2_1 (o : IsOpen U) (k : IsCompact K) (s : K ⊆ U) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : A U, ∀ z ∈ K, ‖rep F z‖ ≤ C * ‖F‖ := by
  obtain ⟨r,p,t⟩ := k.exists_cthickening_subset_open o s
  exact ⟨(Real.sqrt (π^n * r^(2*n)))⁻¹,by positivity,fun F _ hz =>
    box_estimate o p ((closedBall_subset_cthickening hz r).trans t) (rep_diff F) (rep_ae F)⟩
abbrev CompactBergmanEstimate := @lemma_5_2_1

lemma rep_sub (o : IsOpen U) (F G : A U) : EqOn (rep (F-G)) (rep F - rep G) U :=
  Measure.eqOn_open_of_ae_eq ((rep_ae _).trans ((Lp.coeFn_sub F.val G.val).trans
    ((rep_ae F).sub (rep_ae G)).symm)) o (rep_diff _).continuousOn
    ((rep_diff _).sub (rep_diff _)).continuousOn

theorem p161_l54 (o : IsOpen U) (F : ℕ → A U) {G : BulkL2 U}
    (h : Tendsto (fun i => (F i).val) atTop (𝓝 G)) :
    ∃ g, DifferentiableOn ℂ g U ∧ g =ᵐ[bulk U] G ∧
      TendstoLocallyUniformlyOn (fun i => rep (F i)) g atTop U := by
  let g (x) := limUnder atTop (fun i => rep (F i) x)
  have lim : TendstoLocallyUniformlyOn (fun i => rep (F i)) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact o]
    intro K s k
    obtain ⟨C,p,b⟩ := lemma_5_2_1 o k s
    have c : UniformCauchySeqOn (fun i => rep (F i)) atTop K := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε he
      obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp h.cauchySeq (ε/C) (by positivity)
      refine ⟨N,fun i hi j hj z hz => ?_⟩
      rw [dist_eq_norm_sub,← Pi.sub_apply,← rep_sub o _ _ (s hz)]
      apply (b (F i-F j) z hz).trans_lt
      rw [mul_comm,← lt_div_iff₀ p]
      simpa [dist_eq_norm_sub] using hN i hi j hj
    exact c.tendstoUniformlyOn_of_tendsto fun _ hx => (c.cauchySeq hx).tendsto_limUnder
  refine ⟨g,joint o (holo_limit o lim (fun i => of_joint o (rep_diff _))),?_,lim⟩
  obtain ⟨φ,hφ,ha⟩ := (tendstoInMeasure_of_tendsto_Lp h).exists_seq_tendsto_ae
  filter_upwards [ae_restrict_mem o.measurableSet,ha,
    ae_all_iff.mpr (fun i => rep_ae (F i))] with x hx he hr
  exact tendsto_nhds_unique ((lim.tendsto_at hx).comp hφ.tendsto_atTop)
    (he.congr (fun i => (hr (φ i)).symm))
abbrev BulkLimitRepresentative := @p161_l54

theorem p161_l56 (o : IsOpen U) : IsClosed (p160_l35 U : Set (BulkL2 U)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro F G h d
  obtain ⟨g,a,e,_⟩ := p161_l54 o (fun i => ⟨F i,h i⟩) d
  exact ⟨g,a,e⟩
abbrev ClosedBergmanSubspace := @p161_l56

theorem lemma_5_2_1_complete (o : IsOpen U) : CompleteSpace (A U) :=
  completeSpace_coe_iff_isComplete.mpr (p161_l56 o).isComplete
abbrev BergmanComplete := @lemma_5_2_1_complete

def p162_l03 (o : IsOpen U) (hz : z ∈ U) : A U →L[ℂ] ℂ := by
  let L : A U →ₗ[ℂ] ℂ := {
    toFun := fun F => rep F z
    map_add' := fun F G => Measure.eqOn_open_of_ae_eq
      ((rep_ae (F+G)).trans ((Lp.coeFn_add F.val G.val).trans
        ((rep_ae F).add (rep_ae G)).symm)) o (rep_diff _).continuousOn
      ((rep_diff F).add (rep_diff G)).continuousOn hz
    map_smul' := by
      intro c F
      have a : rep (c • F) =ᵐ[bulk U] c • rep F := by
        filter_upwards [rep_ae (c • F),Lp.coeFn_smul c F.val,rep_ae F] with x hx he hf
        exact hx.trans (he.trans (congrArg (c • ·) hf.symm))
      exact Measure.eqOn_open_of_ae_eq a o (rep_diff _).continuousOn
        ((rep_diff F).const_smul c).continuousOn hz }
  let h := lemma_5_2_1 o isCompact_singleton (singleton_subset_iff.mpr hz)
  exact L.mkContinuous h.choose (fun F => h.choose_spec.2 F z (mem_singleton _))
abbrev BergmanEvaluation := @p162_l03

def p162_l06 (o : IsOpen U) (hz : z ∈ U) : A U :=
  letI := lemma_5_2_1_complete o
  (InnerProductSpace.toDual ℂ (A U)).symm (p162_l03 o hz)
abbrev EvaluationVector := @p162_l06

theorem p162_l08 (o : IsOpen U) (hz : z ∈ U) (F : A U) :
    ⟪p162_l06 o hz,F⟫_ℂ = rep F z := by
  letI := lemma_5_2_1_complete o
  exact InnerProductSpace.toDual_symm_apply
abbrev RieszEvaluation := @p162_l08

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
