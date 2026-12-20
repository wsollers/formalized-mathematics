import Lebl.TastyBitsOfSeveralComplexVariables.Chapter05.RadialMass
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Proper

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
open Complex MeasureTheory Set Filter Metric Function
open scoped ComplexConjugate ContDiff Real Topology
variable {n : ℕ} [NeZero n] {U V : Set (E n)} {f g : E n → ℂ} {z : E n}

lemma db_cont (h : ContDiff ℝ 1 f) (i : Fin n) : Continuous (db i f) := by
  have c := h.continuous_fderiv one_ne_zero
  unfold db Chapter04.barred
  fun_prop

lemma db_support (k : HasCompactSupport f) (i : Fin n) : HasCompactSupport (db i f) := by
  apply (show IsCompact (tsupport f) from k).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra h
  have e := (notMem_tsupport_iff_eventuallyEq.mp h).fderiv_eq (𝕜 := ℝ)
  apply hx
  simp [db,Chapter04.barred,e]

private lemma int_db (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (i : Fin n) :
    (∫ x, db i f x) = 0 := by
  have int (v : E n) : Integrable (fun x => fderiv ℝ f x v) :=
    ((h.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (k.fderiv_apply ℝ v)
  have zero (v : E n) : (∫ x, fderiv ℝ f x v) = 0 := by
    simpa using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
      (f := fun _ => (1 : ℂ)) (g := f) (v := v) (by simp)
      (by simpa using int v) (by simpa using h.continuous.integrable_of_hasCompactSupport k)
      (fun _ _ => differentiableAt_const 1) (fun x _ => h.differentiable one_ne_zero x)
  simp only [db,Chapter04.barred,integral_div,integral_add (int _) ((int _).const_mul I),
    integral_const_mul,zero,mul_zero,add_zero,zero_div]

private lemma smooth_raw {a : ℝ} (ha : 0 < a) (z : E n) (i : Fin n) :
    ContDiff ℝ 1 (raw a z i) := by
  unfold raw
  simp only [pow_mul,← sq_dist,div_eq_mul_inv,← conjCLE_apply]
  apply ContDiff.mul (by fun_prop)
  apply ContDiff.inv (by unfold squareDist; simp only [← conjCLE_apply]; fun_prop)
  intro x
  rw [sq_dist,← pow_mul]
  exact_mod_cast (by positivity : ‖x-z‖^(2*n) + a ≠ 0)

private lemma parts (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (z : E n)
    {a : ℝ} (ha : 0 < a) :
    (∫ x, f x * ((n:ℂ) * a / ((‖x-z‖ : ℂ)^(2*n) + a)^2)) =
      -∑ i, ∫ x, db i f x * raw a z i x := by
  have d (i : Fin n) := smooth_raw ha z i
  have int (i : Fin n) : Integrable (fun x => f x * db i (raw a z i) x) :=
    (h.continuous.mul (db_cont (d i) i)).integrable_of_hasCompactSupport k.mul_right
  have p (i : Fin n) : (∫ x, f x * db i (raw a z i) x) =
      -(∫ x, db i f x * raw a z i x) := by
    have j : Integrable (fun x => db i f x * raw a z i x) :=
      ((db_cont h i).mul (d i).continuous).integrable_of_hasCompactSupport (db_support k i).mul_right
    have v := int_db (h.mul (d i)) k.mul_right i
    simp only [fun x => db_mul (h.differentiable one_ne_zero x) ((d i).differentiable one_ne_zero x) i,
      integral_add j (int i)] at v
    exact eq_neg_of_add_eq_zero_right v
  have nz (x : E n) : (‖x-z‖ : ℂ)^(2*n) + a ≠ 0 := by
    exact_mod_cast (by positivity : ‖x-z‖^(2*n) + a ≠ 0)
  simp_rw [← fun x => p158_l31 (nz x),Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => int i)]
  simp [p]

theorem p158_l52_compact (h : ContDiff ℝ 1 f) (k : HasCompactSupport f) (z : E n) :
    f z = -(∫ x, wedge (fun i => db i f) z x) := by
  have s := (tendsto_finsetSum Finset.univ
    (fun i _ => raw_limit (db_cont h i) (db_support k i) z i)).neg
  have e := tendsto_nhds_unique (source_limit h.continuous k z) (s.congr' (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    exact (parts h k z (by positivity : 0 < r^(2*n))).symm))
  have m : (scale n:ℂ) * n * volume.real (ball (0:E n) 1) = 1 := by
    exact_mod_cast (by simpa using p159_l53 (0:E n) zero_lt_one :
      scale n * n * volume.real (ball (0:E n) 1) = 1)
  simp only [wedge,mul_assoc,← Finset.mul_sum,integral_const_mul]
  rw [integral_finsetSum _ (fun i _ => compact_raw (db_cont h i) (db_support k i) z i)]
  linear_combination (scale n:ℂ) * e - f z * m
abbrev CompactMartinelliFormula := @p158_l52_compact

-- The oriented current ∂[U] acts on an extension by integrating its
-- exterior differential. Subtract g supported inside U to remove the pole.
def boundaryAction (U : Set (E n)) (z : E n) (f g : E n → ℂ) : ℂ :=
  ∫ x in U, (scale n:ℂ) * ∑ i, db i (fun y => (f y - g y) * raw 0 z i y) x

lemma differential_cont (o : IsOpen V) (s : closure U ⊆ V)
    (h : ContDiffOn ℝ 1 f V) (i : Fin n) : ContinuousOn (db i f) (closure U) := by
  have c := (h.continuousOn_fderiv_of_isOpen o le_rfl).mono s
  exact ((c.clm_apply continuousOn_const).add
    (continuousOn_const.mul (c.clm_apply continuousOn_const))).div_const _

lemma pole_removal (o : IsOpen U) (hz : z ∈ U) (h : ContDiffOn ℝ 1 f U) :
    ∃ g, ContDiff ℝ 1 g ∧ HasCompactSupport g ∧ tsupport g ⊆ U ∧ f =ᶠ[𝓝 z] g := by
  obtain ⟨r,p,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  let a : ContDiffBump z := ⟨r/2,r,half_pos p,half_lt_self p⟩
  let g (w : E n) := (a w : ℂ) * f w
  have sub : tsupport g ⊆ U := by
    refine (closure_mono (show support g ⊆ support a from fun w hw e => hw
      (by simp [g,show a w = 0 from e]))).trans ?_
    change tsupport a ⊆ U
    rwa [a.tsupport_eq]
  have k : HasCompactSupport g := by
    apply (show IsCompact (tsupport a) from a.hasCompactSupport).of_isClosed_subset
      (isClosed_tsupport _) (closure_mono ?_)
    exact fun w hw e => hw (by simp [g,show a w = 0 from e])
  refine ⟨g,contDiff_iff_contDiffAt.mpr (fun w => ?_),k,sub,?_⟩
  · by_cases e : w ∈ U
    · exact (ofRealCLM.contDiff.comp a.contDiff).contDiffAt.mul (h.contDiffAt (o.mem_nhds e))
    exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun u => e (sub u)))
  filter_upwards [closedBall_mem_nhds z a.rIn_pos] with w hw
  simp [g,a.one_of_mem_closedBall hw]

theorem theorem_5_1_1_current (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∈ U)
    (d : ContDiff ℝ 1 g) (k : HasCompactSupport g) (t : tsupport g ⊆ U) (e : f =ᶠ[𝓝 z] g) :
    f z = boundaryAction U z f g - ∫ x in U, wedge (fun i => db i f) z x := by
  have j := exercise_5_1_1 o b (differential_cont v s h) z
  have j' := exercise_5_1_1 o b (fun i => (db_cont d i).continuousOn) z
  have eq : boundaryAction U z f g =
      ∫ x in U, wedge (fun i => db i f) z x - wedge (fun i => db i g) z x := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem o.measurableSet, ae_restrict_of_ae (volume.ae_ne z)] with x hx ne
    have df := h.differentiableOn_one.differentiableAt (v.mem_nhds (s (subset_closure hx)))
    have dg := d.differentiable one_ne_zero x
    erw [p158_l50 ne (df.sub dg)]
    simp only [wedge,db,Chapter04.barred,fderiv_sub df dg,ContinuousLinearMap.sub_apply,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have zero (x) (hx : x ∉ U) : wedge (fun i => db i g) z x = 0 := by
    have h0 := (notMem_tsupport_iff_eventuallyEq.mp (fun u => hx (t u))).fderiv_eq (𝕜 := ℝ)
    simp [wedge,db,Chapter04.barred,h0]
  rw [eq,integral_sub j j',setIntegral_eq_integral_of_forall_compl_eq_zero zero,
    e.eq_of_nhds,p158_l52_compact d k z]
  abel
abbrev InteriorBoundaryCurrent := @theorem_5_1_1_current

theorem p157_l28_current (o : IsOpen U) (b : Bornology.IsBounded U)
    (v : IsOpen V) (s : closure U ⊆ V) (h : ContDiffOn ℝ 1 f V) (hz : z ∈ U)
    (a : DifferentiableOn ℂ f U)
    (d : ContDiff ℝ 1 g) (k : HasCompactSupport g) (t : tsupport g ⊆ U) (e : f =ᶠ[𝓝 z] g) :
    f z = boundaryAction U z f g := by
  have zero : EqOn (wedge (fun i => db i f) z) 0 U := fun x hx => by
    simp [wedge,db_holo (a.differentiableAt (o.mem_nhds hx))]
  simpa [setIntegral_congr_fun o.measurableSet zero] using
    theorem_5_1_1_current o b v s h hz d k t e
abbrev HolomorphicBoundaryCurrent := @p157_l28_current

theorem exercise_5_1_3_current (o : IsOpen U) (h : ContDiffOn ℝ 1 f U) (hz : z ∉ closure U) :
    boundaryAction U z f 0 - (∫ x in U, wedge (fun i => db i f) z x) = 0 := by
  apply sub_eq_zero.mpr
  apply setIntegral_congr_fun o.measurableSet
  intro x hx
  have ne : x ≠ z := by rintro rfl; exact hz (subset_closure hx)
  simpa using p158_l50 ne (h.differentiableOn_one.differentiableAt (o.mem_nhds hx))
abbrev ExteriorBoundaryCurrent := @exercise_5_1_3_current

open Chapter01 Chapter04 in
theorem exercise_5_1_5 (hn : 2 ≤ n) {G : FormOne n}
    (h : ∀ i, ContDiff ℝ ∞ (G i)) (k : ∀ i, HasCompactSupport (G i))
    (c : Compatible univ G) :
    let ψ := fun z => -(∫ x, wedge (fun i => G i ∘ (euclid n).symm) (euclid n z) x)
    Solves univ G ψ ∧ HasCompactSupport ψ := by
  obtain ⟨u,⟨p,q⟩,_⟩ := theorem_4_2_1 hn h k c
  let T := (euclid n).symm
  have d : ContDiff ℝ 1 u := (contDiffOn_univ.mp p.1).of_le (by simp)
  have dc := d.comp (T.contDiff.restrict_scalars ℝ)
  have kc : HasCompactSupport (u ∘ T) := by
    refine ((show IsCompact (tsupport u) from q).image (euclid n).continuous).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal ?_ (IsCompact.isClosed
        ((show IsCompact (tsupport u) from q).image (euclid n).continuous)))
    exact fun x hx => ⟨T x,subset_closure hx, (euclid n).apply_symm_apply x⟩
  have bar (i : Fin n) : db i (u ∘ T) = G i ∘ T := by
    funext x
    rw [comp_apply,← p.2 i (mem_univ (T x))]
    have a := ((d.differentiable one_ne_zero (T x)).hasFDerivAt.comp x
      (T.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt).fderiv
    unfold db B p132_l37 barred
    rw [a,axis_eq,axis_eq]
    rfl
  have eq (z) := p158_l52_compact dc kc (euclid n z)
  simp only [bar,comp_apply,T,ContinuousLinearEquiv.symm_apply_apply] at eq
  exact (funext eq) ▸ (show Solves univ G u ∧ HasCompactSupport u from ⟨p,q⟩)
abbrev MartinelliCompactSolution := @exercise_5_1_5

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter05
