import Lebl.TastyBitsOfSeveralComplexVariables.Chapter03.Spheres
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
open Complex Filter Set Metric Chapter02 InnerProductSpace
open scoped ContDiff Topology

-- Choose all residues positive while controlling the first j derivatives
-- of the jth cut-off term. No common radius of analyticity is required.
private lemma weight (u : ℕ → ℂ → ℂ) (d : ∀ j, ContDiff ℝ ∞ (u j))
    (k : ∀ j, HasCompactSupport (u j)) :
    ∃ c : ℕ → ℝ, (∀ j, 0 < c j) ∧ Summable c ∧
      ContDiff ℝ ∞ (fun z => ∑' j, c j • u j z) := by
  choose M b using fun j m : ℕ => ((k j).iteratedFDeriv (𝕜 := ℝ) m).exists_bound_of_continuous
    ((d j).continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))
  let D (j) := 1 + ∑ m ∈ Finset.range (j+1), |M j m|
  let v (j : ℕ) := (1/2:ℝ)^j
  let c (j) := v j / D j
  have a (j) : 1 ≤ D j := le_add_of_nonneg_right (by positivity)
  have cp (j) : 0 < c j := div_pos (by unfold v; positivity) (zero_lt_one.trans_le (a j))
  have s : Summable v := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨c,cp,Summable.of_nonneg_of_le (fun j => (cp j).le)
    (fun j => div_le_self (by unfold v; positivity) (a j)) s,?_⟩
  apply contDiff_tsum_of_eventually (v := fun _ => v) (fun j => (d j).const_smul _) (fun _ _ => s)
  intro m _
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop m] with j hj z
  rw [iteratedFDeriv_const_smul_apply' ((d j).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)),norm_smul,
    Real.norm_eq_abs,abs_of_pos (cp j)]
  have b' : ‖iteratedFDeriv ℝ m (u j) z‖ ≤ D j :=
    (b j m z).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i => |M j i|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (le_add_of_nonneg_left zero_le_one)))
  exact (mul_le_mul_of_nonneg_left b' (cp j).le).trans
    (le_of_eq (div_mul_cancel₀ _ (zero_lt_one.trans_le (a j)).ne'))

private def pole (j : ℕ) : ℝ := 1 + 1/((j:ℝ)+1)
private lemma pole_gt (j) : 1 < pole j := lt_add_of_pos_right _ (by positivity)
private def term (c : ℕ → ℝ) (j : ℕ) (z : ℂ) := (c j:ℂ) / (pole j - z)
private def series (c : ℕ → ℝ) (z : ℂ) := ∑' j, term c j z

private lemma disk_data :
    ∃ (c : ℕ → ℝ) (g : ℂ → ℂ), (∀ j, 0 < c j) ∧ Summable c ∧
      ContDiff ℝ ∞ g ∧ EqOn g (series c) (closedBall 0 1) := by
  let b (j : ℕ) : ContDiffBump (0:ℂ) :=
    ⟨1,(1+pole j)/2,one_pos,by linarith [pole_gt j]⟩
  let u (j : ℕ) (z : ℂ) := b j z • ((pole j:ℂ)-z)⁻¹
  have d (j : ℕ) : ContDiff ℝ ∞ (u j) := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases e : (pole j:ℂ)-z = 0
    · obtain rfl := (sub_eq_zero.mp e).symm
      have h : (b j).rOut < dist (pole j:ℂ) 0 := by
        rw [dist_zero_right,norm_real,Real.norm_eq_abs,abs_of_pos (one_pos.trans (pole_gt j))]
        change (1+pole j)/2 < _
        linarith [pole_gt j]
      apply (contDiffAt_const (c := (0:ℂ))).congr_of_eventuallyEq
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds h)] with y hy
      unfold u; rw [(b j).zero_of_le_dist (show (b j).rOut ≤ dist y 0 from hy.le),zero_smul]
    exact (b j).contDiff.contDiffAt.smul ((contDiffAt_const.sub contDiffAt_id).inv e)
  obtain ⟨c,p,s,h⟩ := weight u d (fun j => (b j).hasCompactSupport.smul_right)
  refine ⟨c,_,p,s,h,fun z hz => tsum_congr fun j => ?_⟩
  simp [u,(b j).one_of_mem_closedBall hz,term,Complex.real_smul,div_eq_mul_inv]

private lemma away {c : ℕ → ℝ} (p : ∀ j, 0 < c j) (s : Summable c)
    {z : ℂ} (h : ‖z‖ < 1 ∨ 0 < z.im) :
    DifferentiableAt ℂ (series c) z ∧ Summable (fun j => term c j z) := by
  obtain ⟨r,hr,u⟩ : ∃ r > 0, ∀ j, 2*r ≤ ‖(pole j:ℂ)-z‖ := by
    rcases h with a|a
    · refine ⟨(1-‖z‖)/2,by linarith,fun j => ?_⟩
      have e := re_le_norm ((pole j:ℂ)-z)
      rw [sub_re,ofReal_re] at e
      linarith [re_le_norm z,pole_gt j]
    · refine ⟨z.im/2,by positivity,fun j => ?_⟩
      have e := abs_im_le_norm ((pole j:ℂ)-z)
      rw [sub_im,ofReal_im,zero_sub,abs_neg,abs_of_pos a] at e
      linarith
  have b (j) (w) (hw : w ∈ ball z r) : r ≤ ‖(pole j:ℂ)-w‖ := by
    have e := dist_triangle (pole j:ℂ) w z
    rw [dist_eq_norm_sub,dist_eq_norm_sub (pole j:ℂ) w] at e
    linarith [mem_ball.mp hw,u j]
  have q (j) (w) (hw : w ∈ ball z r) : ‖term c j w‖ ≤ c j / r := by
    rw [term,norm_div,norm_real,Real.norm_eq_abs,abs_of_pos (p j)]
    exact div_le_div_of_nonneg_left (p j).le hr (b j w hw)
  exact ⟨(Complex.differentiableOn_tsum_of_summable_norm (s.div_const r)
    (fun j => (differentiableOn_const _).div ((differentiableOn_const _).sub differentiableOn_id)
      (fun w hw => norm_pos_iff.mp (hr.trans_le (b j w hw)))) isOpen_ball q).differentiableAt
        (ball_mem_nhds _ hr),
    Summable.of_norm_bounded (s.div_const r) fun j => q j z (mem_ball_self hr)⟩

-- The values on the upper semicircle determine the sum throughout the
-- upper half of the candidate extension ball. There each pole contributes
-- a positive imaginary part, so there is no cancellation.
private lemma no_disk_germ {c : ℕ → ℝ} (p : ∀ j, 0 < c j) (s : Summable c)
    {G : ℂ → ℂ} (d : AnalyticAt ℂ G 1)
    (e : ∀ z ∈ sphere (0:ℂ) 1, G z = series c z) : False := by
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp
    (d.eventually_analyticAt.and (d.continuousAt.eventually
      (ball_mem_nhds (G 1) one_pos)))
  let D := ball (1:ℂ) r ∩ {z : ℂ | 0 < z.im}
  have o : IsOpen D := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have a : Convex ℝ D := (convex_ball _ _).inter (convex_halfSpace_gt imCLM.toLinearMap.isLinear 0)
  let L (t : ℝ) := (1:ℂ) + (t:ℂ)*I
  have near : Tendsto (fun t => ‖L t‖⁻¹ • L t) (𝓝 0) (𝓝 1) := by
    have h : ContinuousAt (fun t => ‖L t‖⁻¹ • L t) 0 := by
      have nz : ‖L 0‖ ≠ 0 := by simp [L]
      unfold L at *; fun_prop
    simpa [L] using h.tendsto
  obtain ⟨t,ht,q⟩ := (eventually_mem_nhdsWithin.and
    ((near.eventually (ball_mem_nhds 1 hr)).filter_mono (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  have tp : 0 < t := ht
  have nz : 0 < ‖L t‖ := norm_pos_iff.mpr (by intro z; simpa [L] using congrArg re z)
  have m : ‖L t‖⁻¹ • L t ∈ D := by
    refine ⟨q,?_⟩
    change 0 < (‖L t‖⁻¹ • L t).im
    rw [Complex.real_smul,im_ofReal_mul]
    exact mul_pos (inv_pos.mpr nz) (by simpa [L] using tp)
  have sm : Hypersurface ∞ (sphere (0:ℂ) 1) := by
    rw [← frontier_ball _ one_ne_zero]
    exact fun z hz => ⟨_,(p055_l11 z hz).1⟩
  have eq : EqOn G (series c) D :=
    exercise_3_2_4_corrected sm (p := ‖L t‖⁻¹ • L t)
      (by simp [mem_sphere,norm_smul,abs_of_pos nz,nz.ne'])
      ⟨o,a.isConnected ⟨_,m⟩⟩ m (fun _ h => (b h.1).1.differentiableAt.differentiableWithinAt)
      (fun _ h => (away p s (Or.inr h.2)).1.differentiableWithinAt) (Eventually.of_forall e)
  obtain ⟨j,hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (half_pos hr))).exists
  let C := ‖G 1‖ + 1
  have cp : 0 < C := by unfold C; positivity
  let y := min (r/2) (c j / C) / 2
  have yp : 0 < y := half_pos (lt_min (half_pos hr) (div_pos (p j) cp))
  have yr : y < r/2 := by unfold y; linarith [min_le_left (r/2) (c j/C)]
  have yc : C < c j / y := by
    rw [lt_div_iff₀ yp,mul_comm,← lt_div_iff₀ cp]
    unfold y; linarith [min_le_right (r/2) (c j/C),div_pos (p j) cp]
  let w := (pole j:ℂ) + (y:ℂ)*I
  have imw : w.im = y := by simp [w]
  have wm : w ∈ D := by
    refine ⟨lt_of_le_of_lt (dist_triangle w (pole j:ℂ) 1) ?_,by change 0 < w.im; rwa [imw]⟩
    have h₁ : dist w (pole j:ℂ) = y := by
      simp [w,dist_eq_norm_sub,norm_mul,abs_of_pos yp]
    have h₂ : dist (pole j:ℂ) 1 = 1/((j:ℝ)+1) := by
      rw [dist_eq_norm_sub,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,pole,add_sub_cancel_left,
        abs_of_pos (by positivity)]
    rw [h₁,h₂]
    exact (add_lt_add yr hj).trans_eq (add_halves r)
  have sum := (away p s (Or.inr (show 0 < w.im by change 0 < w.im; rwa [imw]))).2
  have h (k) : (term c k w).im = c k * (y / normSq ((pole k:ℂ)-w)) := by
    simp [term,div_eq_mul_inv,inv_im,imw]
  have h' : (term c j w).im = c j / y := by
    rw [h]
    have n : normSq ((pole j:ℂ)-w) = y^2 := by simp [w,normSq_apply,sq]
    rw [n]; field_simp
  have le : c j / y ≤ (series c w).im := by
    rw [series,im_tsum sum,← h']
    exact (Complex.hasSum_im sum.hasSum).summable.le_tsum j fun k _ => by
      rw [h]; exact mul_nonneg (p k).le (div_nonneg yp.le (normSq_nonneg _))
  have bad := yc.trans_le (le.trans (im_le_norm _))
  rw [← eq wm] at bad
  have bound := norm_sub_norm_le (G w) (G 1)
  rw [← dist_eq_norm_sub] at bound
  unfold C at bad
  linarith [mem_ball.mp (b wm.1).2]

theorem exercise_3_2_12 {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : ‖v‖ = 1) :
    ∃ f : H → ℂ, SmoothCR (sphere 0 1) f ∧
      ¬ ∃ (V : Set H) (F : H → ℂ), IsOpen V ∧ sphere 0 1 ⊆ V ∧
        DifferentiableOn ℂ F V ∧ EqOn F f (sphere 0 1) := by
  obtain ⟨c,h,p,s,e⟩ := disk_data
  let A := innerSL ℂ v
  let f := h ∘ A
  letI : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have o := (example_2_2_8 H).2.1
  have smooth : ContDiff ℝ ∞ f := e.1.comp (A.contDiff.restrict_scalars ℝ)
  have d : DifferentiableOn ℂ f (ball 0 1) := by
    intro x hx
    have m : ‖A x‖ < 1 := (norm_inner_le_norm v x).trans_lt (by simpa [hv,mem_ball] using hx)
    have l : h =ᶠ[𝓝 (A x)] series c :=
      e.2.eventuallyEq_of_mem (closedBall_mem_nhds_of_mem (by simpa [mem_ball] using m))
    exact (((away p s (Or.inl m)).1.congr_of_eventuallyEq l).comp x A.differentiableAt).differentiableWithinAt
  have tr := proposition_3_2_10 o d (fun _ _ =>
    ⟨f,⟨univ,univ_mem,isOpen_univ,smooth.contDiffOn⟩,Eventually.of_forall fun _ _ => rfl⟩)
  rw [frontier_ball _ one_ne_zero] at tr
  refine ⟨f,tr,?_⟩
  rintro ⟨V,F,op,m,df,q⟩
  let L := (ContinuousLinearMap.id ℂ ℂ).smulRight v
  have ml : MapsTo L (sphere 0 1) (sphere 0 1) := by
    intro z hz; simpa [L,mem_sphere,norm_smul,hv] using hz
  have a : AnalyticAt ℂ (F ∘ L) 1 := (df.comp L.differentiable.differentiableOn
    (show MapsTo L (L ⁻¹' V) V from fun _ u => u)).analyticAt
      ((op.preimage L.continuous).mem_nhds (m (ml (by simp [mem_sphere]))))
  apply no_disk_germ p s a
  intro z hz
  rw [Function.comp_apply,q (ml hz)]
  have r : A (L z) = z := by simp [A,L,inner_smul_right,inner_self_eq_norm_sq_to_K,hv]
  exact (congrArg h r).trans (e.2 (sphere_subset_closedBall hz))
abbrev SmoothNonextendibleSphereTrace := @exercise_3_2_12

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter03
