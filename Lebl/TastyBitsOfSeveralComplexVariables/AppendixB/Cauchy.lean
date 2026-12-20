import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Integration
import Mathlib.Analysis.Complex.HasPrimitives

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
open Set Filter Metric Complex
open scoped Topology Classical

namespace Contour
variable (A : Contour) {a : ℂ} {f : ℂ → ℂ} {U : Set ℂ}

lemma kernel (h : a ∉ A.K) : ContinuousOn (fun t => (t-a)⁻¹) A.K :=
  (continuousOn_id.sub continuousOn_const).inv₀ fun _ ht =>
    sub_ne_zero.mpr (ne_of_mem_of_not_mem ht h)

-- Dixon's divided difference, including its value on the diagonal.
def D (f : ℂ → ℂ) (z : ℂ) := A.J (dslope f z)

private lemma slope_cont (c : ContinuousOn f A.K) (ha : DifferentiableAt ℂ f a) :
    ContinuousOn (dslope f a) A.K := by
  intro w hw
  by_cases e : w = a
  · subst w; exact (continuousAt_dslope_same.mpr ha).continuousWithinAt
  exact (continuousWithinAt_dslope_of_ne e).mpr (c w hw)

private lemma exchange {z : ℂ} (da : DifferentiableAt ℂ f a)
    (dz : DifferentiableAt ℂ (dslope f a) z) (d : DifferentiableAt ℂ f z) (w : ℂ) :
    dslope f z w - dslope f a w = (z-a) * dslope (dslope f a) z w := by
  have aux (t : ℂ) (ht : t ≠ z) :
      dslope f z t - dslope f a t = (z-a) * dslope (dslope f a) z t := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
    have H (g : ℂ → ℂ) (x y : ℂ) : (y-x) * dslope g x y = g y - g x :=
      sub_smul_dslope g x y
    rw [mul_sub,H,mul_left_comm (t-z),H]
    linear_combination -H f a t + H f a z
  by_cases e : w = z
  · subst w
    have l := (continuousAt_dslope_same.mpr d).sub dz.continuousAt
    have r := (continuousAt_dslope_same.mpr dz).const_mul (z-a)
    exact tendsto_nhds_unique_of_eventuallyEq
      (l.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
      (r.tendsto.mono_left nhdsWithin_le_nhds)
      (show ∀ᶠ t in 𝓝[≠] z, _ from (eventually_mem_set.mpr self_mem_nhdsWithin).mono aux)
  exact aux w e

private lemma increment (c : ContinuousOn f A.K) (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (ha : a ∈ U) {z : ℂ} (hz : z ∈ U) :
    A.D f z - A.D f a = (z-a) * A.D (dslope f a) z := by
  have da := d.differentiableAt (o.mem_nhds ha)
  have dz := d.differentiableAt (o.mem_nhds hz)
  have dx := ((Complex.differentiableOn_dslope (o.mem_nhds ha)).mpr d).differentiableAt
    (o.mem_nhds hz)
  unfold D
  rw [← A.sub (A.slope_cont c dz) (A.slope_cont c da),← A.scale]
  exact congrArg A.J (funext (exchange da dx dz))

private lemma D_bound (c : ContinuousOn f A.K) (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (ha : a ∈ U) : ∃ M : ℝ, ∀ᶠ z in 𝓝 a, ‖A.D f z‖ ≤ M := by
  obtain ⟨r,hr,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds ha)
  obtain ⟨B,b⟩ := (A.compact.union (isCompact_closedBall a r)).exists_bound_of_continuousOn
    (c.union_of_isClosed (d.continuousOn.mono s) A.compact.isClosed isClosed_closedBall)
  have nn : 0 ≤ B := (norm_nonneg _).trans (b a (.inr (mem_closedBall_self hr.le)))
  obtain ⟨L,l,e⟩ := A.estimate
  refine ⟨L * ((B+B)/(r/2)), ?_⟩
  filter_upwards [ball_mem_nhds a (half_pos hr)] with z hz
  have fit : ball z (r/2) ⊆ closedBall a r := fun w hw => mem_closedBall.mpr
    ((dist_triangle w z a).trans (by linarith [mem_ball.mp hw,mem_ball.mp hz]))
  have bz := b z (.inr (fit (mem_ball_self (half_pos hr))))
  refine e _ _ (by positivity) fun w hw => ?_
  by_cases t : w ∈ ball z (r/2)
  · exact norm_dslope_le_div_of_mapsTo_ball (d.mono (fit.trans s))
      (fun y hy => mem_closedBall_iff_norm.mpr
        (norm_sub_le_of_le (b y (.inr (fit hy))) bz)) t
  have pos : r/2 ≤ ‖w-z‖ := le_of_not_gt (mt mem_ball_iff_norm.mpr t)
  rw [dslope_of_ne _ (sub_ne_zero.mp (norm_pos_iff.mp ((half_pos hr).trans_le pos))),
    slope_def_field,norm_div]
  exact div_le_div₀ (add_nonneg ((norm_nonneg _).trans bz) ((norm_nonneg _).trans bz)) (norm_sub_le_of_le (b w (.inl hw)) bz) (half_pos hr) pos

private lemma D_cont (c : ContinuousOn f A.K) (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (ha : a ∈ U) : ContinuousAt (A.D f) a := by
  have d' := (Complex.differentiableOn_dslope (o.mem_nhds ha)).mpr d
  obtain ⟨M,m⟩ := A.D_bound (A.slope_cont c (d.differentiableAt (o.mem_nhds ha))) o d' ha
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun z => ‖z-a‖*M) (𝓝 a) (𝓝 0) by
      simpa using ((tendsto_id (x := 𝓝 a)).sub_const a).norm.mul_const M)
  filter_upwards [o.mem_nhds ha,m] with z hz h
  rw [A.increment c o d ha hz,norm_mul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

private lemma D_deriv (c : ContinuousOn f A.K) (o : IsOpen U) (d : DifferentiableOn ℂ f U)
    (ha : a ∈ U) : HasDerivAt (A.D f) (A.D (dslope f a) a) a := by
  have t := A.D_cont (A.slope_cont c (d.differentiableAt (o.mem_nhds ha))) o
    ((Complex.differentiableOn_dslope (o.mem_nhds ha)).mpr d) ha
  rw [hasDerivAt_iff_tendsto_slope]
  apply (t.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (o.mem_nhds ha)] with z ne hz
  rw [slope_def_field,A.increment c o d ha hz,mul_div_cancel_left₀ _ (sub_ne_zero.mpr ne)]

def transform (f : ℂ → ℂ) (z : ℂ) := A.J (fun w => f w * (w-z)⁻¹)

lemma transform_deriv (c : ContinuousOn f A.K) (h : a ∉ A.K) :
    HasDerivAt (A.transform f) (A.J (fun w => f w * (w-a)⁻¹ * (w-a)⁻¹)) a := by
  let g := A.K.indicator f
  have o := A.compact.isClosed.isOpen_compl
  have e : EqOn g (fun _ => 0) A.Kᶜ := fun _ hx => indicator_of_notMem hx _
  have d : DifferentiableOn ℂ g A.Kᶜ := (differentiableOn_const _).congr e
  have ca : ContinuousOn g A.K := c.congr fun _ hx => indicator_of_mem hx _
  have H (z) (hz : z ∉ A.K) (w) (hw : w ∈ A.K) :
      dslope g z w = f w * (w-z)⁻¹ := by
    rw [dslope_of_ne _ (ne_of_mem_of_not_mem hw hz),slope_def_field,e hz,
      show g w = _ from indicator_of_mem hw f,sub_zero,div_eq_mul_inv]
  have z0 : dslope g a a = 0 := by
    rw [dslope_same, (e.eventuallyEq_of_mem (o.mem_nhds h)).deriv_eq]; simp
  have b := A.D_deriv ca o d h
  have same : A.D (dslope g a) a = A.J (fun w => f w * (w-a)⁻¹ * (w-a)⁻¹) := by
    refine (A.congr ((c.mul (A.kernel h)).mul (A.kernel h)) ?_).symm
    intro w hw
    rw [dslope_of_ne (dslope g a) (ne_of_mem_of_not_mem hw h),slope_def_field,
      z0,sub_zero,H _ h w hw,div_eq_mul_inv]; rfl
  rw [same] at b
  apply b.congr_of_eventuallyEq
  filter_upwards [o.mem_nhds h] with z hz
  exact A.congr (c.mul (A.kernel hz)) (fun w hw => (H _ hz w hw).symm)

lemma index_deriv (h : a ∉ A.K) : HasDerivAt A.index 0 a := by
  have t := A.transform_deriv (f := fun _ => 1) continuousOn_const h
  have k := A.kernel h
  have v := A.exactForm (fun w => -(w-a)⁻¹) (fun w => (w-a)⁻¹ * (w-a)⁻¹) (k.mul k) (fun w hw => by
    have n := sub_ne_zero.mpr (ne_of_mem_of_not_mem hw h)
    simpa [pow_two,div_eq_mul_inv,mul_inv] using! (((hasDerivAt_id' w).sub_const a).inv n).neg)
  unfold index
  unfold transform at t
  simpa [v] using! t.const_mul period⁻¹

lemma same_index (o : IsOpen U) (p : IsPreconnected U) (s : U ⊆ A.Kᶜ)
    (ha : a ∈ U) : EqOn A.index (fun _ => A.index a) U :=
  o.eqOn_of_deriv_eq (𝕜 := ℂ) p
    (fun _ h => (A.index_deriv (s h)).differentiableAt.differentiableWithinAt)
    (differentiableOn_const _) (fun _ h => by rw [(A.index_deriv (s h)).deriv]; simp) ha rfl

lemma index_near (h : a ∉ A.K) : ∀ᶠ z in 𝓝 a, A.index z = A.index a :=
  (A.same_index A.compact.isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ a)
    (mem_connectedComponentIn h)).eventuallyEq_of_mem
      (connectedComponentIn_mem_nhds (A.compact.isClosed.isOpen_compl.mem_nhds h))

lemma index_ball {r : ℝ} (s : A.K ⊆ ball a r) {p : ℂ} (h : p ∉ ball a r) : A.index p = 0 := by
  have d : DifferentiableOn ℂ (fun t => (t-p)⁻¹) (ball a r) :=
    fun t ht => ((differentiableAt_id.sub_const p).inv
      (sub_ne_zero.mpr (ne_of_mem_of_not_mem ht h))).differentiableWithinAt
  obtain ⟨F,b⟩ := d.isExactOn_ball
  rw [index,A.exactForm F _ (d.continuousOn.mono s) (fun t ht => b t (s ht)),mul_zero]

lemma transform_limit (c : ContinuousOn f A.K) :
    Tendsto (A.transform f) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨R,_,b⟩ := A.compact.isBounded.exists_pos_norm_lt
  obtain ⟨B,q⟩ := A.compact.exists_bound_of_continuousOn c
  obtain ⟨L,_,e⟩ := A.estimate
  have t : Tendsto (fun z : ℂ => ‖z‖-R) (cocompact ℂ) atTop := by
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_norm_cocompact_atTop (E := ℂ)).eventually
      (eventually_ge_atTop (b+R))] with z hz using le_sub_iff_add_le.mpr hz
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun z : ℂ => L * (|B| / (‖z‖-R))) (cocompact ℂ) (𝓝 0) by
      simpa using ((tendsto_const_nhds (x := |B|)).div_atTop t).const_mul L)
  filter_upwards [t.eventually (eventually_gt_atTop 0)] with z hz
  refine e _ _ (div_nonneg (abs_nonneg _) hz.le) (fun w hw => ?_)
  rw [← div_eq_mul_inv,norm_div]
  exact div_le_div₀ (abs_nonneg _) ((q _ hw).trans (le_abs_self _)) hz (by
    rw [norm_sub_rev]; linarith [b _ hw,norm_sub_norm_le z w])

lemma off (c : ContinuousOn f A.K) (h : a ∉ A.K) :
    A.D f a = A.transform f a - f a * A.J (fun w => (w-a)⁻¹) := by
  rw [D,transform,← A.scale]
  refine Eq.trans ?_ (A.sub (c.mul (A.kernel h)) (continuousOn_const.mul (A.kernel h)))
  refine (A.congr ((c.mul (A.kernel h)).sub (continuousOn_const.mul (A.kernel h))) ?_).symm
  intro w hw
  rw [dslope_of_ne _ (ne_of_mem_of_not_mem hw h),slope_def_field,div_eq_mul_inv,sub_mul]; rfl

lemma dixon (o : IsOpen U) (s : A.K ⊆ U) (n : ∀ z ∉ U, A.index z = 0)
    (d : DifferentiableOn ℂ f U) (z : ℂ) : A.D f z = 0 := by
  have c := d.continuousOn.mono s
  have e (x : ℂ) (hx : x ∉ A.K) (h : A.index x = 0) : A.D f x = A.transform f x := by
    rw [A.off c hx,(mul_eq_zero.mp h).resolve_left (inv_ne_zero period_ne),mul_zero,sub_zero]
  have entire : Differentiable ℂ (A.D f) := by
    intro x
    by_cases hx : x ∈ U
    · exact (A.D_deriv c o d hx).differentiableAt
    have m := mt (@s x) hx
    apply (A.transform_deriv c m).differentiableAt.congr_of_eventuallyEq
    filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds m,A.index_near m] with y hy ey
    exact e y hy (ey.trans (n x hx))
  apply entire.apply_eq_of_tendsto_cocompact
  obtain ⟨R,hR⟩ := A.compact.isBounded.subset_ball 0
  apply (A.transform_limit c).congr'
  filter_upwards [(isCompact_closedBall (0 : ℂ) R).compl_mem_cocompact] with x hx
  have q : x ∉ ball (0 : ℂ) R := fun h => hx (ball_subset_closedBall h)
  exact (e x (mt (@hR x) q) (A.index_ball hR q)).symm

end Contour

variable {U : Set ℂ} {f : ℂ → ℂ} {a : ℂ}

theorem p205_l37_component (P : RegularPath) (h : ClosedPath P) (ha : a ∉ Trace P) :
    EqOn (Winding P) (fun _ => Winding P a) (connectedComponentIn (Trace P)ᶜ a) :=
  (loop P h).same_index (loop P h).compact.isClosed.isOpen_compl.connectedComponentIn
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) (mem_connectedComponentIn ha)
abbrev IndexOnComponents := @p205_l37_component

theorem p205_l40 (A : Contour) (o : IsOpen U) (s : A.K ⊆ U) (n : ∀ z ∉ U, A.index z = 0)
    (d : DifferentiableOn ℂ f U) (a : ℂ) (ha : a ∉ A.K) :
    A.index a * f a = period⁻¹ * A.J (fun w => f w / (w-a)) := by
  have t := A.dixon o s n d a
  rw [A.off (d.continuousOn.mono s) ha] at t
  change A.index a * f a = period⁻¹ * A.J (fun w => f w / (w-a))
  simp only [div_eq_mul_inv]
  change A.index a * f a = period⁻¹ * A.transform f a
  rw [Contour.index,sub_eq_zero.mp t]
  ring
abbrev CauchyWithIndex := @p205_l40

theorem p205_l53_exterior (P : RegularPath) (e : ClosedPath P) (h : InUnboundedComponent P a) :
    Winding P a = 0 := by
  obtain ⟨R,b⟩ := (loop P e).compact.isBounded.subset_ball 0
  obtain ⟨z,hz,ne⟩ := Set.not_subset.mp (show ¬ connectedComponentIn (Trace P)ᶜ a ⊆ ball 0 R
    from fun s => h.2 (isBounded_ball.subset s))
  exact ((p205_l37_component P e h.1) hz).symm.trans ((loop P e).index_ball b ne)
abbrev ExteriorIndexZero := @p205_l53_exterior

theorem p206_l49 (A : Contour) (o : IsOpen U) (s : A.K ⊆ U) (n : ∀ z ∉ U, A.index z = 0)
    (d : DifferentiableOn ℂ f U) : A.J f = 0 := by
  have h := A.dixon o s n ((differentiableOn_id.sub_const (0:ℂ)).mul d) 0
  by_cases ha : (0 : ℂ) ∈ A.K
  · have z := (d.differentiableAt (o.mem_nhds (s ha))).hasDerivAt
    refine (A.congr (d.continuousOn.mono s) ?_).trans h
    intro w _
    by_cases e : w = 0
    · subst w; rw [dslope_same, ((hasDerivAt_id (0:ℂ)).sub_const 0 |>.mul z).deriv]; simp
    simpa only [smul_eq_mul] using! (dslope_sub_smul_of_ne f e).symm
  exact (A.congr (d.continuousOn.mono s)
    (fun w hw => (dslope_sub_smul_of_ne f (ne_of_mem_of_not_mem hw ha)).symm)).trans h
abbrev NullHomologousIntegral := @p206_l49

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixB
