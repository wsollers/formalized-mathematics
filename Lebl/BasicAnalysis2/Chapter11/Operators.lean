import Lebl.BasicAnalysis2.Chapter11.Peaks
import Lebl.BasicAnalysis2.Chapter09.Integrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter11
open Filter Set Metric MeasureTheory
open scoped Topology
abbrev Curves := C(Segment,ℂ)
abbrev clamp := Set.projIcc (a := (0:ℝ)) (b := 1) zero_le_one

def p176_l66 {A B : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B] (T : A → B) :=
  IsCompact (closure (T '' ball 0 1))
abbrev CompactOnBall := @p176_l66 -- 176:59-68 Compactness means compact closure of the image of the open unit ball.

private theorem compactRange {X : Type*} [MetricSpace X] [CompactSpace X]
    (T : Curves → C(X,ℂ)) (M : ℝ) (k : ∀ f, ‖f‖ < 1 → ∀ x, ‖T f x‖ ≤ M)
    (e : UniformEquicontinuous (fun i : ball (0 : Curves) 1 => T i.val)) : CompactOnBall T := by
  let F := fun i : ball (0 : Curves) 1 => T i.val
  have t : range F = T '' ball 0 1 := by ext; simp [F]
  unfold CompactOnBall p176_l66
  rw [← t]
  exact p174_l22 F (fun x => ⟨M,fun i => k i.val (by simpa only [mem_ball,dist_zero_right] using i.property) x⟩) e

def pad (f : Curves) : ℝ → ℂ := fun t => f (clamp t)
theorem padCont (f : Curves) : Continuous (pad f) :=
  f.continuous.comp continuous_projIcc
def p177_l03 (f : Curves) : Curves :=
  ⟨fun x => ∫ t in (0:ℝ)..x.val, pad f t,by
    have h (x : ℝ) : HasDerivAt (fun y => ∫ t in (0:ℝ)..y, pad f t) (pad f x) x :=
      intervalIntegral.integral_hasDerivAt_right ((padCont f).intervalIntegrable _ _)
        (padCont f).aestronglyMeasurable.stronglyMeasurableAtFilter (padCont f).continuousAt
    exact (continuous_iff_continuousAt.mpr fun x => (h x).continuousAt).comp continuous_subtype_val⟩
abbrev Volterra := p177_l03 -- 177:3-13 Integrate a continuous curve from the left endpoint.
theorem p177_l12 (f g : Curves) (c : ℂ) :
    Volterra (f+g) = Volterra f + Volterra g ∧ Volterra (c • f) = c • Volterra f := by
  constructor
  · ext x
    exact intervalIntegral.integral_add ((padCont f).intervalIntegrable _ _) ((padCont g).intervalIntegrable _ _)
  · ext x; exact intervalIntegral.integral_const_mul _ _
abbrev VolterraLinear := p177_l12 -- 177:12-13 The indefinite integral is complex-linear.

theorem exercise_11_6_4_a : CompactOnBall Volterra := by
  have b (f : Curves) (h : ‖f‖ < 1) (x y : ℝ) :
      ‖∫ t in x..y, pad f t‖ ≤ |y-x| := by
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (f := pad f)
      (C := 1) (fun t _ => (f.norm_coe_le_norm (clamp t)).trans h.le)
  refine compactRange _ 1 (fun f hf x => ?_) ((p173_l42 _).mpr fun ε h => ⟨ε,h,?_⟩)
  · exact (b f hf 0 x.val).trans (by simpa [abs_of_nonneg x.property.1] using x.property.2)
  intro x y r i
  have k (a b : ℝ) := (padCont i.val).intervalIntegrable (μ := volume) a b
  change ‖(∫ t in (0:ℝ)..x.val, pad i.val t) - ∫ t in (0:ℝ)..y.val, pad i.val t‖ < ε
  rw [← intervalIntegral.integral_add_adjacent_intervals (k 0 y.val) (k y.val x.val),add_sub_cancel_left]
  exact (b i.val (by simpa only [mem_ball,dist_zero_right] using i.property) y.val x.val).trans_lt
    (by simpa [Subtype.dist_eq,Real.dist_eq] using r)
abbrev CompactVolterra := exercise_11_6_4_a -- 177:14-16 The image has a common unit Lipschitz constant and a common zero.

def p176_l51 (k : C(Segment × Segment,ℂ)) (f : Curves) (x : Segment) :=
  ∫ t in (0:ℝ)..1, pad f t*k (x,clamp t)
abbrev KernelValue := p176_l51 -- 176:49-58 Continuous-kernel integration in the second variable.
private theorem kernelDelta (k : C(Segment × Segment,ℂ)) (f : Curves) (x y : Segment)
    (η : ℝ) (h : ∀ t, ‖k (x,t)-k (y,t)‖ ≤ η) :
    ‖KernelValue k f x-KernelValue k f y‖ ≤ ‖f‖*η := by
  have c (z : Segment) : Continuous (fun t => pad f t*k (z,clamp t)) :=
    (padCont f).mul (k.continuous.comp (continuous_const.prodMk continuous_projIcc))
  unfold KernelValue p176_l51
  rw [← intervalIntegral.integral_sub ((c x).intervalIntegrable _ _) ((c y).intervalIntegrable _ _)]
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t => pad f t*k (x,clamp t)-pad f t*k (y,clamp t)) (C := ‖f‖*η)
    (fun t _ => by
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (f.norm_coe_le_norm (clamp t)) (h _) (norm_nonneg _) (norm_nonneg _))

def kernelMap (k : C(Segment × Segment,ℂ)) (f : Curves) : Curves :=
  ⟨KernelValue k f,by
    refine Metric.continuous_iff.mpr fun x ε e => ?_
    obtain ⟨δ,d,w⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous k.continuous) (ε/(‖f‖+1)) (by positivity)
    refine ⟨δ,d,fun y hy => ?_⟩
    rw [dist_eq_norm]
    apply lt_of_le_of_lt (kernelDelta k f y x (ε/(‖f‖+1)) fun t =>
      (by simpa [dist_eq_norm] using (w (a := (y,t)) (b := (x,t)) (by simp [Prod.dist_eq,d,hy])).le))
    field_simp; linarith⟩

theorem p176_l58 (k : C(Segment × Segment,ℂ)) (f g : Curves) (a : ℂ) :
    kernelMap k (f+g) = kernelMap k f + kernelMap k g ∧
      kernelMap k (a • f) = a • kernelMap k f := by
  have c (x : Segment) (u : Curves) : Continuous (fun t => pad u t*k (x,clamp t)) :=
    (padCont u).mul (k.continuous.comp (continuous_const.prodMk continuous_projIcc))
  constructor
  · apply ContinuousMap.ext
    intro x
    change (∫ t in (0:ℝ)..1, (pad f t+pad g t)*k (x,clamp t)) = _
    simp_rw [add_mul]
    exact intervalIntegral.integral_add ((c x f).intervalIntegrable ..) ((c x g).intervalIntegrable ..)
  apply ContinuousMap.ext
  intro x
  change (∫ t in (0:ℝ)..1, a*pad f t*k (x,clamp t)) = _
  simp_rw [mul_assoc,intervalIntegral.integral_const_mul]
  rfl
abbrev ContinuousKernelLinearity := p176_l58 -- 176:49-58 Fixed continuous kernels define linear maps of continuous curves.

theorem exercise_11_6_5 (k : C(Segment × Segment,ℂ)) : CompactOnBall (kernelMap k) := by
  refine compactRange _ ‖k‖ (fun f hf x => ?_) ((p173_l42 _).mpr fun ε e => ?_)
  · simpa [kernelMap,KernelValue,p176_l51] using intervalIntegral.norm_integral_le_of_norm_le_const
      (a := 0) (b := 1) (C := ‖k‖) (f := fun t => pad f t*k (x,clamp t)) (fun t _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((f.norm_coe_le_norm _).trans hf.le)).trans
          (k.norm_coe_le_norm _))
  obtain ⟨δ,d,w⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous k.continuous) (ε/2) (by positivity)
  refine ⟨δ,d,fun x y h i => ?_⟩
  apply lt_of_le_of_lt (kernelDelta k i.val x y (ε/2) fun t => by
    simpa [dist_eq_norm] using (w (a := (x,t)) (b := (y,t)) (by simp [Prod.dist_eq,h,d])).le)
  have l : ‖i.val‖ < 1 := by simpa only [mem_ball,dist_zero_right] using i.property
  nlinarith
abbrev CompactKernel := exercise_11_6_5 -- 177:20-35 A product-space modulus controls the image of the whole open ball.

theorem finiteMeasureKernel {D S : Type*} [MetricSpace D] [CompactSpace D] [MetricSpace S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S] (μ : Measure S) [IsFiniteMeasure μ]
    (g : C(D × S,ℂ)) (F : ℕ → C(S,ℂ)) (b : CommonBound (fun i => F i)) :
    ∃ G : D → ℂ, ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoUniformly (fun n z => ∫ w, F (s n) w*g (z,w) ∂μ) G atTop := by
  obtain ⟨M,m⟩ := b
  let B := |M|+1
  let H (i : ℕ) (z : D) := ∫ w, F i w*g (z,w) ∂μ
  have L (i w) : ‖F i w‖ ≤ B := (m i w).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
  have k (i) (z : D) : Integrable (fun w => F i w*g (z,w)) μ :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have e : UniformEquicontinuous H := by
    refine (p173_l42 _).mpr fun ε h => ?_
    let η := ε/(B*(μ.real univ)+1)
    have bp : 0 < B := by unfold B; positivity
    have p : 0 < η := by unfold η; positivity
    obtain ⟨δ,d,w⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous g.continuous) η p
    refine ⟨δ,d,fun x y r i => ?_⟩
    unfold H
    rw [← integral_sub (k i x) (k i y)]
    apply lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := B*η) (Eventually.of_forall fun t => by
      rw [← mul_sub,norm_mul]
      exact mul_le_mul (L i t) (by simpa [dist_eq_norm] using
        (w (a := (x,t)) (b := (y,t)) (by simp [Prod.dist_eq,r,d])).le) (norm_nonneg _) bp.le))
    unfold η; field_simp; linarith
  let K (i) : C(D,ℂ) := ⟨H i,(e.uniformContinuous i).continuous⟩
  obtain ⟨G,s,hs,t⟩ := (theorem_11_6_9 K (fun z => ⟨B*‖g‖*μ.real univ,fun i =>
    norm_integral_le_of_norm_le_const (Eventually.of_forall fun w => by
      rw [norm_mul]; exact mul_le_mul (L i w) (g.norm_coe_le_norm _) (norm_nonneg _)
        (by unfold B; positivity))⟩) e).2
  exact ⟨G,s,hs,t⟩

private theorem weightedKernel {D S : Type*} [MetricSpace D] [CompactSpace D] [MetricSpace S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (γ : ℝ → S) (c : Measurable γ) (v : ℝ → ℝ) (hv : ∀ t, 0 ≤ v t)
    (i : IntegrableOn v (Ioc 0 1)) (g : C(D × S,ℂ)) (F : ℕ → C(S,ℂ))
    (b : CommonBound (fun i => F i)) :
    ∃ G : D → ℂ, ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoUniformly
      (fun n z => ∫ t in (0:ℝ)..1, v t • (F (s n) (γ t)*g (z,γ t))) G atTop := by
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let ν := μ.withDensity (fun t => ENNReal.ofReal (v t))
  letI : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal i.hasFiniteIntegral
  letI : IsFiniteMeasure (ν.map γ) := Measure.isFiniteMeasure_map ν γ
  obtain ⟨G,s,hs,h⟩ := finiteMeasureKernel (ν.map γ) g F b
  have eq (j : ℕ) (z : D) :
      (∫ w, F j w*g (z,w) ∂ν.map γ) =
        ∫ t in (0:ℝ)..1, v t • (F j (γ t)*g (z,γ t)) := by
    have a : Continuous (fun w => F j w*g (z,w)) := by fun_prop
    rw [integral_map c.aemeasurable a.aestronglyMeasurable,intervalIntegral.integral_of_le zero_le_one]
    unfold ν
    rw [integral_withDensity_eq_integral_toReal_smul₀ i.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hv _),μ]
  simp_rw [eq] at h
  exact ⟨G,s,hs,h⟩

theorem exercise_11_6_6 {D S : Type*} [MetricSpace D] [CompactSpace D] [MetricSpace S]
    [CompactSpace S] [MeasurableSpace S] [BorelSpace S]
    (ι : S → Chapter08.E 2) (γ : C(ℝ,S)) (p : Chapter09.Pieces (ι ∘ γ) 0 1)
    (g : C(D × S,ℂ)) (F : ℕ → C(S,ℂ)) (b : CommonBound (fun i => F i)) :
    ∃ G : D → ℂ, ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoUniformly
      (fun n z => ∫ t in (0:ℝ)..1, ‖deriv (ι ∘ γ) t‖ • (F (s n) (γ t)*g (z,γ t))) G atTop := by
  exact weightedKernel γ γ.continuous.measurable _ (fun _ => norm_nonneg _)
    (properReal (Chapter09.p080_l03 p).1).1 g F b
abbrev ArcKernelSubsequence := @exercise_11_6_6 -- 177:36-46 Push forward the speed-weighted parameter measure; kernel averages converge along a subsequence uniformly on the compact disk.

end Lebl.BasicAnalysis2.Chapter11
