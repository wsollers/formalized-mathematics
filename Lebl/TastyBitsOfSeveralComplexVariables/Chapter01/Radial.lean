import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Products
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Boundary
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.MeanValue

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Complex MeasureTheory Metric Filter Function Asymptotics
open scoped Real Topology
variable {n : ℕ} {a : Space n} {r : Radius n} {U : Set (Space n)} {f : Space n → ℂ}

private def turn (a : Space n) (t : ℂ) (z : Space n) := a + t • (z-a)

private lemma turn_dist (a z : Space n) (t : ℂ) (i : Fin n) :
    dist (turn a t z i) (a i) = ‖t‖ * dist (z i) (a i) := by
  simp [turn,dist_eq_norm_sub,norm_mul]

private lemma turn_invariant {t : ℂ} (ht : ‖t‖ = 1) :
    (∫ z in definition_1_1_1 a r, f (turn a t z)) =
      ∫ z in definition_1_1_1 a r, f z := by
  let L : Space n →ₗ[ℂ] Space n := t • LinearMap.id
  have he : (L.restrictScalars ℝ).det = 1 := by
    rw [LinearMap.det_restrictScalars,Algebra.norm_complex_apply,
      ← Complex.norm_mul_self_eq_normSq]
    simp [L,LinearMap.det_smul,norm_pow,ht]
  have hm : MeasurePreserving (L.restrictScalars ℝ) volume volume := by
    refine ⟨(L.restrictScalars ℝ).continuous_of_finiteDimensional.measurable,?_⟩
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [he]; norm_num)]
    simp [he]
  have mp : MeasurePreserving (turn a t) volume volume := by
    unfold turn; simpa only [sub_eq_add_neg,comp_def,L,LinearMap.restrictScalars_apply,
      LinearMap.smul_apply,LinearMap.id_apply] using
      (measurePreserving_add_left volume a).comp
        (hm.comp (measurePreserving_add_right volume (-a)))
  have hi : Isometry (turn a t) := by
    apply Isometry.of_dist_eq
    intro x y
    simp [turn,dist_eq_norm_sub,← smul_sub,ht,norm_smul]
  have hp : turn a t ⁻¹' definition_1_1_1 a r = definition_1_1_1 a r := by
    ext z; simp [definition_1_1_1,mem_ball,turn_dist,ht]
  simpa only [hp] using mp.setIntegral_preimage_emb hi.isClosedEmbedding.measurableEmbedding
    f (definition_1_1_1 a r)

-- A single common phase is enough: its circular mean annihilates all
-- positive degrees, and each rotation preserves the whole integration set.
theorem exercise_1_2_10 (ho : IsOpen U) (hs : closure (definition_1_1_1 a r) ⊆ U)
    (hf : definition_1_1_2 U f) :
    f a = (volume.real (definition_1_1_1 a r))⁻¹ • ∫ z in definition_1_1_1 a r, f z := by
  let D := definition_1_1_1 a r
  let F := fun θ z => f (turn a (circleMap 0 1 θ) z)
  have norm_phase (θ) : ‖circleMap 0 1 θ‖ = 1 := by
    simpa [mem_sphere] using circleMap_mem_sphere (0:ℂ) zero_le_one θ
  have rotates (z) (hz : z ∈ closure D) (t : ℂ) (ht : ‖t‖ ≤ 1) : turn a t z ∈ U := by
    apply hs
    rw [closed_box]
    rw [show D = definition_1_1_1 a r from rfl,closed_box] at hz
    intro i
    rw [mem_closedBall,turn_dist]
    exact (mul_le_of_le_one_left dist_nonneg ht).trans (hz i)
  have hmean (z) (hz : z ∈ D) : (2 * π)⁻¹ • (∫ θ in 0..2*π, F θ z) = f a := by
    let L := fun t => turn a t z
    have hL : Differentiable ℂ L := by unfold L turn; fun_prop
    have hd := (joint ho hf).comp hL.differentiableOn (show MapsTo L (closedBall 0 1) U
      from fun t ht => rotates z (subset_closure hz) t (mem_closedBall_zero_iff.mp ht))
    have h : DiffContOnCl ℂ (f ∘ L) (ball 0 |(1:ℝ)|) := by
      rw [abs_one]
      exact ⟨hd.mono ball_subset_closedBall,hd.continuousOn.mono closure_ball_subset_closedBall⟩
    exact h.circleAverage.trans (by simp [L,turn])
  have hI : Integrable (uncurry F)
      ((volume.restrict (uIoc 0 (2*π))).prod (volume.restrict D)) := by
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,← IntegrableOn]
    have hc : ContinuousOn (uncurry F) (uIcc 0 (2*π) ×ˢ closure D) :=
      (p015_l90 ho hf).comp (show Continuous (fun p : ℝ × Space n =>
        turn a (circleMap 0 1 p.1) p.2) by unfold turn; fun_prop).continuousOn
        (fun p hp => rotates p.2 hp.2 _ (norm_phase p.1).le)
    exact (hc.integrableOn_compact (isCompact_uIcc.prod (compact_box _ _))).mono_set
      (prod_mono uIoc_subset_uIcc subset_closure)
  have he : volume.real D • f a = ∫ z in D, f z := by
    calc
      _ = ∫ _ in D, f a := (setIntegral_const _).symm
      _ = ∫ z in D, (2 * π)⁻¹ • (∫ θ in 0..2*π, F θ z) :=
        setIntegral_congr_fun (box_open _ _).measurableSet fun z hz => (hmean z hz).symm
      _ = (2 * π)⁻¹ • (∫ θ in 0..2*π, ∫ z in D, F θ z) := by
        rw [integral_smul,intervalIntegral_integral_swap hI]
      _ = _ := by
        have e (θ) : (∫ z in D, F θ z) = ∫ z in D, f z := turn_invariant (norm_phase θ)
        simp_rw [e,intervalIntegral.integral_const,sub_zero,inv_smul_smul₀ Real.two_pi_pos.ne']
  have hpos : volume.real D ≠ 0 := by
    apply ENNReal.toReal_ne_zero.mpr
    exact ⟨((box_open a r).measure_pos volume ⟨a,fun i => mem_ball_self (r.property i)⟩).ne',
      ne_of_lt ((measure_mono subset_closure).trans_lt (compact_box a r).measure_lt_top)⟩
  exact (inv_smul_smul₀ hpos (f a)).symm.trans (congrArg ((volume.real D)⁻¹ • ·) he)
abbrev PolydiscVolumeMean := @exercise_1_2_10

private lemma vanish_on_ray {k : ℕ} (ho : IsOpen U) (h0 : (0 : Space n) ∈ U)
    (hf : definition_1_1_2 U f)
    (hv : ∀ α, p018_l79 α < k → p018_l62 α f 0 = 0) (v : Space n) :
    (fun t : ℂ => f (t • v)) =O[𝓝 0] (fun t => ‖t‖ ^ k) := by
  obtain ⟨s,hs,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h0)
  let R : Radius n := ⟨fun _ => s,fun _ => hs⟩
  have he : definition_1_1_1 (0 : Space n) R = ball 0 s := p013_l21 0 hs
  have hc : closure (definition_1_1_1 (0 : Space n) R) ⊆ U := by
    rw [he]; exact closure_ball_subset_closedBall.trans hsub
  have sum := (theorem_1_2_1 ((p015_l90 ho hf).mono hc)
    (of_joint (box_open _ _) ((joint ho hf).mono (subset_closure.trans hc)))).1
  have hL : Continuous (fun t : ℂ => t • v) := by fun_prop
  obtain ⟨δ,hδ,hδ'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hL.continuousAt.preimage_mem_nhds (x := 0) ((box_open 0 R).mem_nhds
      (by simpa [he] using mem_ball_self (x := (0 : Space n)) hs)))
  have ht : (δ : ℂ) ∈ closedBall 0 δ := by simp [mem_closedBall,abs_of_pos hδ]
  let b := fun α => ‖p019_l30 (p022_l31 f 0) 0 ((δ : ℂ) • v) α‖
  have hb : Summable b := (sum _ (hδ' ht)).summable.norm
  refine isBigO_iff.mpr ⟨(∑' α, b α) / δ ^ k,?_⟩
  filter_upwards [closedBall_mem_nhds (0:ℂ) hδ] with t ht'
  have hle : ‖t‖ / δ ≤ 1 := (div_le_one hδ).mpr (mem_closedBall_zero_iff.mp ht')
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ ‖t‖^k),
    show (∑' α, b α) / δ ^ k * ‖t‖ ^ k = (∑' α, b α) * (‖t‖ / δ) ^ k by
      rw [div_pow]; ring]
  apply (sum _ (hδ' ht')).norm_le_of_bounded (hb.hasSum.mul_right _)
  intro α
  by_cases h : p018_l79 α < k
  · simp [b,p019_l30,p022_l31,hv α h]
  have hscale (w : ℂ) : p018_l35 (w • v) α = w ^ p018_l79 α * p018_l35 v α := by
    simp only [p018_l35,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum,p018_l79]
  have hb' : 0 ≤ b α := norm_nonneg _
  refine le_trans (b := b α * (‖t‖ / δ) ^ p018_l79 α) ?_
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hle (not_lt.mp h)) hb')
  apply le_of_eq
  simp only [p019_l30,b,sub_zero,hscale,norm_mul,norm_pow,norm_real,Real.norm_eq_abs,
    abs_of_pos hδ,div_pow]
  field_simp
  <;> ring

theorem exercise_1_2_12 (ho : IsOpen U) (hs : closure (UnitBall n) ⊆ U)
    (hf : definition_1_1_2 U f) (hz : f 0 = 0) (k : ℕ)
    (hv : ∀ α, p018_l79 α < k → p018_l62 α f 0 = 0)
    {M : ℝ} (hb : ∀ z ∈ UnitBall n, ‖f z‖ ≤ M) :
    ∀ z ∈ closure (UnitBall n), ‖f z‖ ≤ M * p013_l45 z ^ k := by
  have h0 : (0 : Space n) ∈ UnitBall n := mem_ball_euclid.mpr (by simp [mem_ball])
  have hM : 0 ≤ M := (norm_nonneg _).trans (hb _ h0)
  suffices ∀ z ∈ UnitBall n, ‖f z‖ ≤ M * p013_l45 z ^ k by
    have hc : Continuous (fun z : Space n => M * p013_l45 z ^ k) := by
      simp_rw [← norm_euclid]; fun_prop
    intro z h
    by_contra! hne
    have he := hc.continuousAt.eventually_lt
      ((p015_l90 ho hf).continuousAt (ho.mem_nhds (hs h))).norm hne
    haveI nb : (𝓝[UnitBall n] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
    obtain ⟨x,hx,hx'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := UnitBall n))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
    exact hx.not_ge (this _ hx')
  intro z h
  cases k with
  | zero => simpa using hb z h
  | succ k =>
    by_cases e : z = 0
    · rw [e,hz,norm_zero]; unfold p013_l45; positivity
    have hp : 0 < p013_l45 z := by
      rw [← norm_euclid]; exact norm_pos_iff.mpr ((euclid n).map_ne_zero_iff.mpr e)
    let L := fun t : ℂ => t • z
    have hL : Differentiable ℂ L := by unfold L; fun_prop
    have hm : MapsTo L (ball 0 (p013_l45 z)⁻¹) (UnitBall n) := by
      intro t ht
      rw [mem_ball_euclid,mem_ball_zero_iff,show L t = t • z from rfl,map_smul,
        norm_smul,norm_euclid]
      exact (lt_div_iff₀ hp).mp (by simpa [one_div] using mem_ball_zero_iff.mp ht)
    have hd := (joint ho hf).comp hL.differentiableOn
      (hm.mono_right (subset_closure.trans hs))
    have hf0 : (f ∘ L) 0 = 0 := by simp [L,hz]
    have hl : (fun t => (f ∘ L) t - (f ∘ L) 0) =o[𝓝 (0:ℂ)] (fun t => ‖t-0‖^k) := by
      rw [hf0]
      simpa [L] using (vanish_on_ray ho (hs (subset_closure h0)) hf hv z).trans_isLittleO
        (isLittleO_norm_pow_norm_pow (Nat.lt_succ_self k))
    have h1 : (1:ℂ) ∈ ball 0 (p013_l45 z)⁻¹ := by
      rw [mem_ball_zero_iff,norm_one,one_lt_inv₀ hp]
      simpa [mem_ball,norm_euclid] using mem_ball_euclid.mp h
    have H := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd
      (show MapsTo (f ∘ L) _ (closedBall ((f ∘ L) 0) M) by
        rw [hf0]; exact fun t ht => mem_closedBall_zero_iff.mpr (hb _ (hm ht))) hl h1
    simpa [L,hz] using H
abbrev HigherSchwarzOnEuclideanBall := @exercise_1_2_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
