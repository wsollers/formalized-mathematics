import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.MovingSlice
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Approximation

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Metric Filter Set MeasureTheory Chapter01
open scoped Topology Real

theorem p119_l29 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Nontrivial E]
    (A : E →L[ℂ] E) :
    IsLUB ((fun v => ‖A v‖) '' sphere (0:E) 1) ‖A‖ ∧
    IsLUB ((fun v => ‖A v‖ / ‖v‖) '' {0}ᶜ) ‖A‖ := by
  have eq : (fun v => ‖A v‖) '' sphere (0:E) 1 =
      (fun v => ‖A v‖ / ‖v‖) '' {0}ᶜ := by
    ext y
    constructor
    · rintro ⟨v,hv,rfl⟩
      have e : ‖v‖ = 1 := by simpa [mem_sphere] using hv
      exact ⟨v,by simp [← norm_ne_zero_iff,e],by dsimp only; rw [e,div_one]⟩
    rintro ⟨v,hv,rfl⟩
    have p := norm_pos_iff.mpr (show v ≠ 0 from hv)
    refine ⟨(‖v‖:ℂ)⁻¹ • v,?_,?_⟩
    · simp [mem_sphere,norm_smul,p.ne']
    · simp [norm_smul,div_eq_mul_inv,mul_comm]
  rw [eq,and_self]
  refine ⟨?_,fun b hb => ?_⟩
  · rintro _ ⟨v,hv,rfl⟩
    exact (div_le_iff₀ (norm_pos_iff.mpr (show v ≠ 0 from hv))).mpr (A.le_opNorm v)
  obtain ⟨v,hv⟩ := exists_ne (0:E)
  have q (x : E) (hx : x ≠ 0) : ‖A x‖ / ‖x‖ ≤ b :=
    hb (mem_image_of_mem _ (show x ∈ ({0}ᶜ : Set E) from hx))
  refine A.opNorm_le_bound ((div_nonneg (norm_nonneg _) (norm_nonneg _)).trans (q v hv))
    (fun x => ?_)
  by_cases h : x = 0
  · simp [h]
  exact (div_le_iff₀ (norm_pos_iff.mpr h)).mp (q x h)
abbrev OperatorNormSuprema := @p119_l29

variable {n : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

def p120_l73 (r d : ℝ) : Set (Column n × X) :=
  closedBall 0 (r/4) ×ˢ closedBall 0 d
abbrev ParameterBox := @p120_l73

theorem p120_l79 [ProperSpace X] {r d : ℝ} (hr : 0 < r) (hd : 0 < d)
    {z : Column n × X → Space n} (c : Continuous z) :
    IsCompact (z '' p120_l73 r d) ∧ p120_l73 r d ∈ 𝓝 (0 : Column n × X) := by
  refine ⟨((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image c,?_⟩
  rw [show (0:Column n × X) = (0,0) from rfl,nhds_prod_eq]
  exact prod_mem_prod (closedBall_mem_nhds 0 (by positivity)) (closedBall_mem_nhds 0 hd)
abbrev CompactApproximationPatch := @p120_l79

-- A strict first jet gives simultaneous control for both moving points.
-- Shrink the transverse width only after choosing the horizontal radius.
theorem p123_l13 {φ : Column n × X → Column n} {D : Column n × X →L[ℝ] Column n}
    (h : HasStrictFDerivAt φ D 0) (flat : ∀ x, D (x,0) = 0)
    {U : Set (Column n × X)} (u : U ∈ 𝓝 0) :
    ∃ r d A : ℝ, 0 < r ∧ 0 < d ∧ 0 < A ∧ 2*A*d ≤ r/16 ∧
      let K := closedBall (0:Column n) r ×ˢ closedBall (0:X) d
      K ⊆ U ∧ ∀ p ∈ K, ∀ q ∈ K,
        ‖φ p - φ q‖ ≤ ‖p.1-q.1‖/4 + A*‖p.2-q.2‖ := by
  obtain ⟨r,hr,b⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (h.isLittleO.def (by norm_num : (0:ℝ) < 1/4))
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp u
  let a := min r R
  let A := ‖D‖+1
  let d := min a (a/(32*A))
  have ap : 0 < a := lt_min hr hR
  have pos : 0 < A := by unfold A; positivity
  have dp : 0 < d := lt_min ap (by positivity)
  let K := closedBall (0:Column n) a ×ˢ closedBall (0:X) d
  have incl (p) (hp : p ∈ K) : p ∈ closedBall (0:Column n × X) a := by
    rw [mem_closedBall,Prod.dist_eq]
    exact max_le (mem_closedBall.mp hp.1) ((mem_closedBall.mp hp.2).trans (min_le_left _ _))
  refine ⟨a,d,A,ap,dp,pos,?_,fun p hp => s (closedBall_subset_closedBall
    (min_le_right _ _) (incl p hp)),fun p hp q hq => ?_⟩
  · have e := (le_div_iff₀ (by positivity : 0 < 32*A)).mp (show d ≤ a/(32*A) from min_le_right _ _)
    linarith
  have k := b (show (p,q) ∈ closedBall (0,0) r by
    rw [mem_closedBall,Prod.dist_eq]
    exact (max_le (mem_closedBall.mp (incl p hp)) (mem_closedBall.mp (incl q hq))).trans
      (min_le_left _ _))
  change ‖φ p - φ q - D (p-q)‖ ≤ 1/4 * ‖p-q‖ at k
  have e : D (p-q) = D (0,p.2-q.2) := by
    rw [show p-q = (p.1-q.1,0) + (0,p.2-q.2) by ext <;> simp,map_add,flat,zero_add]
  have j : ‖D (p-q)‖ ≤ ‖D‖ * ‖p.2-q.2‖ := by
    rw [e]; simpa [Prod.norm_def] using D.le_opNorm (0,p.2-q.2)
  have w : ‖p-q‖ ≤ ‖p.1-q.1‖ + ‖p.2-q.2‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have m := norm_add_le (φ p - φ q - D (p-q)) (D (p-q))
  rw [sub_add_cancel] at m
  unfold A; linarith [norm_nonneg (p.2-q.2)]
abbrev UniformGraphRadii := @p123_l13

def p121_l29 (r : ℝ) (y : X) : Set (Column n × X) :=
  ball 0 r ×ˢ ((fun t : ℝ => t • y) '' Ioo 0 1)
abbrev DeformationCylinder := @p121_l29

-- The amplitude on a slice already includes the density of the
-- pulled-back holomorphic volume form and is zero off the cutoff.
def p122_l33 (z : Column n → Space n) (a : Column n → ℂ) (j : ℕ) (w : Space n) :=
  ((Real.sqrt j : ℂ)^n / (π:ℂ)^((n:ℂ)/2)) *
    ∫ x : Column n, exp (-(j:ℂ) * p118_l25 (w-z x)) * a x
abbrev BottomGaussianIntegral := @p122_l33

theorem p122_l41 {z : Column n → Space n} {a : Column n → ℂ}
    (c : Continuous z) (d : Continuous a) (k : HasCompactSupport a) (j : ℕ) :
    Differentiable ℂ (p122_l33 z a j) := by
  let F (w : Space n) (x : Column n) := exp (-(j:ℂ) * p118_l25 (w-z x)) * a x
  have t : Continuous (fun p : Column n × Space n => F p.2 p.1) := by
    unfold F p118_l25; fun_prop
  have diff (x : Column n) : Differentiable ℂ (fun w => F w x) := by
    unfold F p118_l25; fun_prop
  apply Differentiable.const_mul
  intro w
  obtain ⟨C,b⟩ := (IsCompact.prod (show IsCompact (tsupport a) from k)
    (isCompact_closedBall w 1)).exists_bound_of_continuousOn t.continuousOn
  let g := (tsupport a).indicator (fun _ => C)
  have ig : Integrable g :=
    (integrable_indicator_iff (isClosed_tsupport _).measurableSet).mpr
      (integrableOn_const (show IsCompact (tsupport a) from k).measure_lt_top.ne)
  have bound (u : Space n) (hu : u ∈ ball w 1) (x) : ‖F u x‖ ≤ g x := by
    by_cases hx : x ∈ tsupport a
    · rw [show g x = C from indicator_of_mem hx _]
      exact b (x,u) ⟨hx,ball_subset_closedBall hu⟩
    have e : a x = 0 := by
      by_contra h
      exact hx (subset_closure (show x ∈ Function.support a from h))
    simp [F,g,e,hx]
  have m (u : Space n) : AEStronglyMeasurable (F u) volume :=
    (t.comp (continuous_id.prodMk (continuous_const (y := u)))).aestronglyMeasurable
  have dm : AEStronglyMeasurable (fun x => fderiv ℂ (fun u => F u x) w) volume :=
    ((measurable_fderiv_with_param ℂ (f := fun x u => F u x) t).comp
      (measurable_id.prodMk (measurable_const (a := w)))).aestronglyMeasurable
  have int := ig.mono' (m w) (Eventually.of_forall (bound w (mem_ball_self one_pos)))
  refine (hasFDerivAt_integral_of_dominated_loc_of_lip' (F := F)
    (ball_mem_nhds w one_pos) (fun u _ => m u) int dm (Eventually.of_forall ?_)
    ((ig.add ig).div_const 1) (Eventually.of_forall fun x =>
      (diff x w).hasFDerivAt)).2.differentiableAt
  intro x u hu
  rw [← dist_eq_norm_sub,← dist_eq_norm_sub]
  apply Complex.dist_le_div_mul_dist_of_mapsTo_ball (diff x).differentiableOn _ hu
  intro v hv
  rw [mem_closedBall,dist_eq_norm_sub]
  exact (norm_sub_le _ _).trans
    (add_le_add (bound v hv x) (bound w (mem_ball_self one_pos) x))
abbrev EntireBottomIntegral := @p122_l41

-- After pulling every cylinder back to the same (x,t) domain, the
-- amplitude includes the Jacobian in t. Its integrable bound is shared by
-- all the transverse parameters, even on cylinders tending to height zero.
theorem claim_3_3_6_decay {Y Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {K : Set Y} {r : ℝ} (hr : 0 < r) (n : ℕ)
    {a Q : Y → Ω → ℂ} {g : Ω → ℝ} (ig : Integrable g μ)
    (bound : ∀ y ∈ K, ∀ x, ‖a y x‖ ≤ g x)
    (annulus : ∀ y ∈ K, ∀ x, a y x ≠ 0 → ∃ d b : ℝ,
      r/4 ≤ d ∧ 0 ≤ b ∧ b ≤ (1/4)*d + r/16 ∧ (Q y x).re = d^2-b^2) :
    TendstoUniformlyOn (fun j : ℕ => fun y =>
      (j:ℝ)^((n:ℝ)/2) • ∫ x, exp (-(j:ℂ) * Q y x) * a y x ∂μ) 0 atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [(p123_l97 hr (∫ x, g x ∂μ) n).eventually (gt_mem_nhds he)] with j hj y hy
  let D := Real.exp (-(r^2/64)*j)
  have h (x) : ‖exp (-(j:ℂ) * Q y x) * a y x‖ ≤ D * g x := by
    have gy := bound y hy x
    by_cases e : a y x = 0
    · rw [e,mul_zero,norm_zero]
      exact mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans gy)
    obtain ⟨d,b,hd,hb,q,t⟩ := annulus y hy x e
    have p := p123_l67 (a := 1/4) (A := 1) (s := r/16) hr hd le_rfl hb
      (by simpa using q) (by simp)
    rw [norm_mul,norm_exp,neg_mul,neg_re,← ofReal_natCast,re_ofReal_mul,t]
    apply mul_le_mul _ gy (norm_nonneg _) (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right p (Nat.cast_nonneg (α := ℝ) j)]
  rw [Pi.zero_apply,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have b := norm_integral_le_of_norm_le (ig.const_mul D) (Eventually.of_forall h)
  rw [integral_const_mul] at b
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left b (by positivity))
  rw [← mul_assoc,mul_comm]
  exact hj
abbrev UniformAnnularIntegralDecay := @claim_3_3_6_decay

theorem p125_l107 {Y : Type} {K : Set Y} {z : Y → Space n} (k : IsCompact (z '' K))
    {P : ℕ → Space n → ℂ} (d : ∀ j, Differentiable ℂ (P j))
    {f : Space n → ℂ} {T : ℕ → Y → ℂ} (top : TendstoUniformlyOn T (f ∘ z) atTop K)
    (error : TendstoUniformlyOn (fun j x => T j x - P j (z x)) 0 atTop K) :
    ∃ (c : ℕ → MultiIndex n → ℂ) (S : ℕ → Finset (MultiIndex n)),
      TendstoUniformlyOn (fun j w => ∑ α ∈ S j, p019_l30 (c j) 0 w α) f atTop (z '' K) := by
  choose S b using fun j : ℕ => p125_l109 k (d j) (show 0 < 1/((j:ℝ)+1) by positivity)
  refine ⟨fun j => p022_l31 (P j) 0,S,Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε he
  have h : 0 < ε/3 := by positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp top _ h,
    Metric.tendstoUniformlyOn_iff.mp error _ h,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds h)] with j hj ej tj
  rintro _ ⟨x,hx,rfl⟩
  have a : dist (T j x) (P j (z x)) < ε/3 := by
    simpa [dist_zero_left,dist_eq_norm_sub, norm_sub_rev (P j (z x))] using ej x hx
  have v : dist (f (z x)) (T j x) < ε/3 := hj x hx
  have p := (b j _ (mem_image_of_mem z hx)).trans tj
  exact (dist_triangle _ (T j x) _).trans_lt
    ((add_lt_add_of_lt_of_le v (dist_triangle _ (P j (z x)) _)).trans (by linarith))
abbrev FromSliceEstimatesToPolynomials := @p125_l107

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
