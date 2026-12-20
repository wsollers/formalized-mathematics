import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Entire
import Lebl.GuideToCultivatingComplexAnalysis.Chapter02.Wirtinger
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter03
open Complex Set Filter Metric MeasureTheory Chapter02
open scoped Real
open scoped Topology Interval
variable {U : Set ℂ} {T : Set ℝ} {F : ℂ → ℝ → ℂ} {a b : ℝ} {p z : ℂ} {r : ℝ}

def slice (F : ℂ → ℝ → ℂ) (t : ℝ) := fun z => F z t
def partialZ (F : ℂ → ℝ → ℂ) (z : ℂ) (t : ℝ) := deriv (slice F t) z

lemma jointDerivative (o : IsOpen U) (k : IsCompact T)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ T))
    (d : ∀ t ∈ T, DifferentiableOn ℂ (slice F t) U) :
    ContinuousOn (Function.uncurry (partialZ F)) (U ×ˢ T) := by
  rintro ⟨z,t⟩ ⟨hz,ht⟩
  let L := 𝓝[U ×ˢ T] (z,t)
  have h : TendstoLocallyUniformlyOn (fun q : ℂ × ℝ => slice F q.2) (slice F t) L U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact o]
    intro K s hK
    have j := (hK.prod k).uniformContinuousOn_of_continuous
      (c.mono (Set.prod_mono s Subset.rfl))
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε e
    obtain ⟨δ,u,v⟩ := Metric.uniformContinuousOn_iff.mp j ε e
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((continuous_snd.tendsto (z,t)) (ball_mem_nhds t u))]
      with q hq hδ
    intro w hw
    apply v (w,t) ⟨hw,ht⟩ (w,q.2) ⟨hw,hq.2⟩
    simpa [Prod.dist_eq,dist_comm t,u] using (show dist q.2 t < δ from hδ)
  have j := h.deriv (by filter_upwards [self_mem_nhdsWithin] with q hq; exact d q.2 hq.2) o
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  have v := (tendstoLocallyUniformlyOn_iff_forall_isCompact o).mp j _ s (isCompact_closedBall z R)
  exact v.tendsto_comp (((d t ht).deriv o).continuousOn.mono s z (mem_closedBall_self hR.le))
    (tendsto_nhdsWithin_iff.mpr ⟨continuous_fst.continuousWithinAt,
      (continuous_fst.tendsto (z,t)).mono_left nhdsWithin_le_nhds (closedBall_mem_nhds _ hR)⟩)

theorem exercise_3_3_11 (o : IsOpen U)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Ioo a b))
    (d : ∀ t ∈ Ioo a b, Holomorphic (slice F t) U) :
    ContinuousOn (fun q : ℂ × ℝ => Dz (slice F q.2) q.1) (U ×ˢ Ioo a b) ∧
    ContinuousOn (fun q : ℂ × ℝ => X (slice F q.2) q.1) (U ×ˢ Ioo a b) ∧
    ContinuousOn (fun q : ℂ × ℝ => Y (slice F q.2) q.1) (U ×ˢ Ioo a b) := by
  have h : ContinuousOn (Function.uncurry (partialZ F)) (U ×ˢ Ioo a b) := by
    rintro ⟨z,t⟩ ⟨hz,ht⟩
    obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (isOpen_Ioo.mem_nhds ht)
    exact ((jointDerivative o (isCompact_closedBall t R) (c.mono (Set.prod_mono Subset.rfl s))
      (fun u hu => (p027_l15 o).mp (d u (s hu)))).continuousAt
        (prod_mem_nhds (o.mem_nhds hz) (closedBall_mem_nhds t hR))).continuousWithinAt
  exact ⟨h.congr fun q hq => (p033_l03 (d _ hq.2 _ hq.1)).1,
    h.congr fun q hq => (p033_l03 (d _ hq.2 _ hq.1)).2.2.1,
    (continuousOn_const.mul h).congr fun q hq => (p033_l03 (d _ hq.2 _ hq.1)).2.2.2⟩
abbrev JointHolomorphicPartials := @exercise_3_3_11

private lemma integratePartial (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U)
    (k : ContinuousOn (Function.uncurry (partialZ F)) (U ×ˢ Icc a b)) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, partialZ F z t) z := by
  obtain ⟨R,hR,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (o.mem_nhds hz)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall z R).prod isCompact_Icc).exists_bound_of_continuousOn
    (k.mono (Set.prod_mono s Subset.rfl))
  have int {G : ℂ → ℝ → ℂ} (v : ContinuousOn (Function.uncurry G) (U ×ˢ Icc a b))
      {w} (hw : w ∈ U) : IntervalIntegrable (G w) volume a b :=
    ContinuousOn.intervalIntegrable_of_Icc l
      (v.comp (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨hw,ht⟩))
  have j : Ι a b ⊆ Icc a b := by rw [uIoc_of_le l]; exact Ioc_subset_Icc_self
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := partialZ F) (bound := fun _ => B) (closedBall_mem_nhds z hR)
    ((o.eventually_mem hz).mono fun _ hw => (int c hw).aestronglyMeasurable_restrict_uIoc)
    (int c hz) (int k hz).aestronglyMeasurable_restrict_uIoc
    (Eventually.of_forall fun t ht w hw => hB (w,t) ⟨hw,j ht⟩)
    intervalIntegrable_const (Eventually.of_forall fun t ht w hw =>
      ((d t (j ht)).differentiableAt (o.mem_nhds (s hw))).hasDerivAt)).2

theorem p082_l50 (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U) (hz : z ∈ U) :
    HasDerivAt (fun w => ∫ t in a..b, F w t) (∫ t in a..b, partialZ F z t) z :=
  integratePartial o l c d (jointDerivative o isCompact_Icc c d) hz
abbrev DifferentiateParameterIntegral := @p082_l50

theorem lemma_3_4_1 (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U) :
    Holomorphic (fun w => ∫ t in a..b, F w t) U :=
  fun _ hz => (p082_l50 o l c d hz).differentiableAt
abbrev HolomorphicIntegral := @lemma_3_4_1

theorem p082_l05 (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U)
    {x y w : ℂ} (m : Triangle x y w ⊆ U) :
    Around x y w (fun z => ∫ t in a..b, F z t) =
      (∫ t in a..b, Around x y w (slice F t)) ∧
    (∫ t in a..b, Around x y w (slice F t)) = 0 := by
  have edge (v u : ℂ) (s : segment ℝ v u ⊆ U) :
      side v u (fun z => ∫ t in a..b, F z t) = (∫ t in a..b, side v u (slice F t)) ∧
      IntervalIntegrable (fun t => side v u (slice F t)) volume a b := by
    let G := fun (j t : ℝ) => F (Edge v u j) t * (u-v)
    have ec : Continuous (Edge v u) := by unfold Edge definition_3_1_12; fun_prop
    have j : ContinuousOn (Function.uncurry G) (Icc 0 1 ×ˢ Icc a b) :=
      (c.comp ((ec.comp continuous_fst).prodMk continuous_snd).continuousOn
        (fun q hq => ⟨s (edgeMem hq.1),hq.2⟩)).mul continuousOn_const
    have h : IntegrableOn (Function.uncurry G) (uIoc 0 1 ×ˢ uIoc a b) := by
      rw [uIoc_of_le zero_le_one,uIoc_of_le l]
      exact (j.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have k : (fun t => side v u (slice F t)) = fun t => ∫ i in (0:ℝ)..1, G i t := by
      funext t
      simp only [side,Line,definition_3_1_3,slice,G,(edgeD _ _ _).deriv]
    rw [k]
    constructor
    · rw [← intervalIntegral_intervalIntegral_swap h]
      simp only [side,Line,definition_3_1_3,(edgeD _ _ _).deriv,G,intervalIntegral.integral_mul_const]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le l]
    simp only [intervalIntegral.integral_of_le zero_le_one]
    rw [uIoc_of_le zero_le_one,uIoc_of_le l,IntegrableOn,Measure.volume_eq_prod,
      ← Measure.prod_restrict] at h
    exact h.integral_prod_right
  have t := (p063_l07 x y w).1
  obtain ⟨A,i⟩ := edge x y ((t.1.segment_subset t.2.1 t.2.2.1).trans m)
  obtain ⟨B,j⟩ := edge y w ((t.1.segment_subset t.2.2.1 t.2.2.2).trans m)
  obtain ⟨C,k⟩ := edge w x ((t.1.segment_subset t.2.2.2 t.2.1).trans m)
  constructor
  · unfold Around p063_l15
    rw [A,B,C,intervalIntegral.integral_add (i.add j) k,intervalIntegral.integral_add i j]
  calc
    _ = ∫ _t in a..b, (0:ℂ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le l]
      exact fun t ht => theorem_3_2_9 o ((p027_l15 o).mpr (d t ht)) m
    _ = _ := by simp
abbrev TriangleFubini := @p082_l05

theorem exercise_3_4_3 (o : IsOpen U) (l : a ≤ b)
    (c : ContinuousOn (Function.uncurry F) (U ×ˢ Icc a b))
    (d : ∀ t ∈ Icc a b, DifferentiableOn ℂ (slice F t) U)
    {M : ℝ} (h : ∀ z ∈ U, ∀ t ∈ Icc a b, ‖F z t‖ ≤ M) :
    Holomorphic (fun w => ∫ t in a..b, F w t) U ∧
    ∀ z ∈ U, ‖∫ t in a..b, F z t‖ ≤ M*(b-a) := by
  refine ⟨lemma_3_4_1 o l c d,fun z hz => ?_⟩
  rw [← abs_of_nonneg (sub_nonneg.mpr l)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  rw [uIoc_of_le l]
  exact fun t ht => h z hz t (Ioc_subset_Icc_self ht)
abbrev BoundedParameterIntegral := @exercise_3_4_3

variable {V : Set ℂ} {Ψ : ℂ → ℂ → ℂ}

lemma lineParameter {γ : ℝ → ℂ} (o : IsOpen U) (h : Pieces true γ a b)
    (c : ContinuousOn (Function.uncurry Ψ) (U ×ˢ (γ '' Icc a b)))
    (d : ∀ w ∈ γ '' Icc a b, Holomorphic (fun z => Ψ z w) U) :
    Holomorphic (fun z => Line γ a b (Ψ z)) U := by
  induction h with
  | @arc a b l v cg cv D _ =>
    let G := fun z t => Ψ z (γ t)*v t
    have e : (fun z => Line γ a b (Ψ z)) = fun z => ∫ t in a..b, G z t := by
      funext z
      exact intervalIntegral.integral_congr_Ioo_of_le l.le (fun t ht => by
        rw [(D t ht).deriv])
    rw [e]
    apply lemma_3_4_1 o l.le
    · exact (c.comp (continuousOn_fst.prodMk
        (cg.comp continuousOn_snd (fun _ hq => hq.2)))
        (fun q hq => ⟨hq.1,mem_image_of_mem _ hq.2⟩)).mul
          (cv.comp continuousOn_snd (fun _ hq => hq.2))
    · exact fun t ht => (p027_l15 o).mp fun z hz =>
        (d _ (mem_image_of_mem _ ht) _ hz).mul_const _
  | @join a b e p q i j =>
    have L : γ '' Icc a b ⊆ γ '' Icc a e := image_mono (Icc_subset_Icc_right q.lt.le)
    have R : γ '' Icc b e ⊆ γ '' Icc a e := image_mono (Icc_subset_Icc_left p.lt.le)
    intro z hz
    refine ((i (c.mono (Set.prod_mono Subset.rfl L)) (fun w hw => d w (L hw)) z hz).add
      (j (c.mono (Set.prod_mono Subset.rfl R)) (fun w hw => d w (R hw)) z hz)).congr_of_eventuallyEq ?_
    filter_upwards [o.mem_nhds hz] with w hw
    exact (lineSplit (.join p q) (c.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ ht => ⟨hw,ht⟩)) (left_mem_Icc.mpr (p.lt.trans q.lt).le)
      ⟨p.lt.le,q.lt.le⟩ (right_mem_Icc.mpr (p.lt.trans q.lt).le)).symm

theorem corollary_3_4_2 (o : IsOpen U) (A : List (ℤ × Track V))
    (c : ContinuousOn (Function.uncurry Ψ) (U ×ˢ trace A))
    (d : ∀ w ∈ trace A, Holomorphic (fun z => Ψ z w) U) :
    Holomorphic (fun z => Along A (Ψ z)) U := by
  induction A with
  | nil => exact fun _ _ => differentiableAt_const _
  | cons w A ih =>
    have m : w.2.trace ⊆ trace (w::A) :=
      fun _ hw => mem_iUnion₂.mpr ⟨w,List.mem_cons_self,hw⟩
    have n : trace A ⊆ trace (w::A) := by
      intro z hz
      obtain ⟨x,hx,k⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨x,List.mem_cons_of_mem _ hx,k⟩
    intro z hz
    exact ((lineParameter o w.2.path (c.mono (Set.prod_mono Subset.rfl m))
      (fun x hx => d _ (m hx)) z hz).const_mul (w.1 : ℂ)).add
        (ih (c.mono (Set.prod_mono Subset.rfl n)) (fun x hx => d _ (n hx)) z hz)
abbrev HolomorphicChainIntegral := @corollary_3_4_2

variable {f : ℂ → ℂ}

def kernel (p : ℂ) (r : ℝ) (f : ℂ → ℂ) (n : ℕ) (z : ℂ) :=
  ∮ w in C(p,r), f w / (w-z)^(n+1)

theorem p075_l43 (k : ContinuousOn f (sphere p r)) (n : ℕ) :
    let A := ball p r ×ˢ sphere p r
    let G := fun w z => f w / (w-z)^(n+1)
    ContinuousOn (fun q : ℂ × ℂ => X (G q.2) q.1) A ∧
      ContinuousOn (fun q : ℂ × ℂ => Y (G q.2) q.1) A := by
  intro A G
  have v {q : ℂ × ℂ} (h : q ∈ A) : q.2-q.1 ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_ball.mp h.1).ne (e ▸ mem_sphere.mp h.2)
  have d (q : ℂ × ℂ) (h : q ∈ A) : HasDerivAt (G q.2)
      ((n+1:ℂ)*(f q.2/(q.2-q.1)^(n+2))) q.1 := by
    apply ((hasDerivAt_const q.1 (f q.2)).div
      (((hasDerivAt_const q.1 q.2).sub (hasDerivAt_id' q.1)).pow (n+1))
        (pow_ne_zero _ (v h))).congr_deriv
    simp only [Pi.pow_apply,Pi.sub_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp [v h]; ring
  have c : ContinuousOn (fun q : ℂ × ℂ => deriv (G q.2) q.1) A := by
    have u : ContinuousOn (fun q : ℂ × ℂ => (n+1:ℂ)*(f q.2/(q.2-q.1)^(n+2))) A :=
      continuousOn_const.mul ((k.comp continuousOn_snd (fun _ h => h.2)).div
        ((continuousOn_snd.sub continuousOn_fst).pow _) (fun _ h => pow_ne_zero _ (v h)))
    exact u.congr fun q h => (d q h).deriv
  exact ⟨c.congr fun q h => (p033_l03 (d q h).differentiableAt).2.2.1,
    (continuousOn_const.mul c).congr fun q h => (p033_l03 (d q h).differentiableAt).2.2.2⟩
abbrev ContinuousKernelPartials := @p075_l43

lemma kernelDeriv (k : ContinuousOn f (sphere p r)) (hz : z ∈ ball p r) (n : ℕ) :
    HasDerivAt (kernel p r f n) ((n+1:ℂ)*kernel p r f (n+1) z) z := by
  let γ := circleMap p r
  let G := fun z t => deriv γ t * (f (γ t) / (γ t-z)^(n+1))
  have hr := pos_of_mem_ball hz
  have m (t) : γ t ∈ sphere p r := circleMap_mem_sphere _ hr.le _
  have v {w : ℂ} (hw : w ∈ ball p r) (t) : γ t-w ≠ 0 :=
    sub_ne_zero.mpr fun e => (mem_ball.mp hw).ne (e ▸ mem_sphere.mp (m t))
  have D (t) (w) (hw : w ∈ ball p r) :
      HasDerivAt (slice G t) ((n+1:ℂ)*(deriv γ t * (f (γ t)/(γ t-w)^(n+2)))) w := by
    have h := (hasDerivAt_const w (f (γ t))).div
      (((hasDerivAt_const w (γ t)).sub (hasDerivAt_id' w)).pow (n+1))
        (pow_ne_zero _ (v hw t))
    apply (h.const_mul (deriv γ t)).congr_deriv
    simp only [Pi.pow_apply,Pi.sub_apply,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,pow_succ]
    field_simp [v hw t]; ring
  have j : ContinuousOn (Function.uncurry G) (ball p r ×ˢ Icc 0 (2*π)) := by
    have cg : Continuous γ := continuous_circleMap _ _
    have cd : Continuous (deriv γ) := by unfold γ; rw [show deriv (circleMap p r) = fun t => circleMap 0 r t * I from funext (deriv_circleMap p r)]; fun_prop
    exact (cd.comp continuous_snd).continuousOn.mul
      ((k.comp (cg.comp continuous_snd).continuousOn (fun q _ => m q.2)).div
        (((cg.comp continuous_snd).continuousOn.sub continuousOn_fst).pow _)
        (fun q hq => pow_ne_zero _ (v hq.1 _)))
  have K : ContinuousOn (Function.uncurry (partialZ G)) (ball p r ×ˢ Icc 0 (2*π)) := by
    have cg : Continuous γ := continuous_circleMap _ _
    have cd : Continuous (deriv γ) := by unfold γ; rw [show deriv (circleMap p r) = fun t => circleMap 0 r t * I from funext (deriv_circleMap p r)]; fun_prop
    have u : ContinuousOn (fun q : ℂ × ℝ =>
        (n+1:ℂ)*(deriv γ q.2 * (f (γ q.2)/(γ q.2-q.1)^(n+2))))
        (ball p r ×ˢ Icc 0 (2*π)) :=
      continuousOn_const.mul ((cd.comp continuous_snd).continuousOn.mul
        ((k.comp (cg.comp continuous_snd).continuousOn (fun q _ => m q.2)).div
          (((cg.comp continuous_snd).continuousOn.sub continuousOn_fst).pow _)
          (fun q hq => pow_ne_zero _ (v hq.1 _))))
    exact u.congr fun q hq => (D q.2 q.1 hq.1).deriv
  have H := integratePartial isOpen_ball (by positivity) j
    (fun t _ w hw => (D t w hw).differentiableAt.differentiableWithinAt) K hz
  simp only [kernel,circleIntegral,smul_eq_mul]
  refine H.congr_deriv ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr (fun t _ => (D t z hz).deriv)

theorem p075_l56 (k : ContinuousOn f (sphere p r)) (hz : z ∈ ball p r) (n : ℕ) :
    Tendsto (fun h => (kernel p r f n (z+h)-kernel p r f n z)/h)
      (𝓝[≠] (0:ℂ)) (𝓝 ((n+1:ℂ)*kernel p r f (n+1) z)) :=
  p027_l05.mp (kernelDeriv k hz n)
abbrev KernelDifferenceQuotient := @p075_l56

theorem exercise_3_3_10 (d : DifferentiableOn ℂ f (closedBall p r)) (n : ℕ)
    (hz : z ∈ ball p r) :
    iteratedDeriv n f z = n.factorial/τ * kernel p r f n z := by
  induction n generalizing z with
  | zero => simpa [transform,kernel] using theorem_3_2_15 d hz
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have H := (p027_l05.mpr (p075_l56 (d.continuousOn.mono sphere_subset_closedBall)
      hz n)).const_mul ((n.factorial:ℂ)/τ)
    have v := H.congr_of_eventuallyEq (f₁ := iteratedDeriv n f)
      ((isOpen_ball.eventually_mem hz).mono fun _ hw => ih hw)
    rw [v.deriv,Nat.factorial_succ]; push_cast; ring
abbrev DifferenceQuotientInduction := @exercise_3_3_10

theorem theorem_3_3_4 (d : DifferentiableOn ℂ f (closedBall p r)) (n : ℕ)
    (hz : z ∈ ball p r) : iteratedDeriv n f z =
    n.factorial/τ * ∮ w in C(p,r), f w / (w-z)^(n+1) :=
  exercise_3_3_10 d n hz
abbrev CauchyHigherDerivatives := @theorem_3_3_4

theorem exercise_3_3_9 :
    (∮ w in C(0,1), w^2*exp w / (2*w-1)^3) = 17*τ*exp (1/2)/64 := by
  let F := fun w : ℂ => w^2*exp w
  have e : deriv F = fun z => 2*z*exp z + z^2*exp z := by
    funext z
    apply HasDerivAt.deriv
    simpa using! ((hasDerivAt_id' z).pow 2).mul (hasDerivAt_exp z)
  have v := theorem_3_3_4 (f := F) (by unfold F; fun_prop) 2
    (show (1/2:ℂ) ∈ ball 0 1 by norm_num [mem_ball_zero_iff,norm_div])
  have E (z : ℂ) : deriv (fun z => 2*z*exp z + z^2*exp z) z =
      (2*exp z + 2*z*exp z) + (2*z*exp z + z^2*exp z) := by
    apply HasDerivAt.deriv
    simpa using! (((hasDerivAt_id' z).const_mul 2).mul (hasDerivAt_exp z)).add
      (((hasDerivAt_id' z).pow 2).mul (hasDerivAt_exp z))
  rw [iteratedDeriv_succ,iteratedDeriv_one,e,E] at v
  have q (w : ℂ) : w^2*exp w/(2*w-1)^3 = (1/8:ℂ) * (F w / (w-1/2)^3) := by
    rw [show 2*w-1 = 2*(w-1/2) by ring,mul_pow]; unfold F; rw [div_mul_eq_div_div_swap]; ring
  simp_rw [q]
  rw [circleIntegral.integral_const_mul]
  norm_num [Nat.factorial] at v
  generalize (∮ w in C(0,1), F w / (w-1/2)^3) = J at v ⊢
  field_simp [tau_ne] at v
  linear_combination -v / 64
abbrev ThirdOrderPole := exercise_3_3_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter03
