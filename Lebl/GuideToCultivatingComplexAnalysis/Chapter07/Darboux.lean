import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Comparison
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Function.Floor

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter MeasureTheory Complex
open scoped Real
open Real (circleAverage)
open scoped Topology Interval

def intervalStep (g : ℝ → ℝ) (a b : ℝ) :=
  (∃ M : ℝ, ∀ x ∈ Icc a b, |g x| ≤ M) ∧
  ∃ S : Set ℝ, S.Finite ∧ ∀ x ∈ Icc a b \ S, ∀ᶠ y in 𝓝 x, g y = g x

def p189_l26_step (f : ℝ → Value) (a b : ℝ) :=
  sInf {x : Value | ∃ g : ℝ → ℝ, intervalStep g a b ∧
    (∀ y ∈ Icc a b, f y ≤ ↑(g y)) ∧ x = ↑(∫ t in a..b, g t)}
abbrev StepUpperIntegral := p189_l26_step

private def cap {X : Type*} [MetricSpace X] (S : Set X) (g : X → ℝ)
    (M : ℝ) (n : ℕ) (x : X) :=
  M - max 0 (min 1 (n * infDist x S - 1)) * (M - g x)

private lemma capBounds {X : Type*} [MetricSpace X] {S : Set X} {g : X → ℝ}
    {x : X} {M : ℝ} (n : ℕ) (h : |g x| ≤ M) :
    g x ≤ cap S g M n x ∧ |cap S g M n x| ≤ M := by
  let d := max 0 (min 1 (n * infDist x S - 1))
  have a : 0 ≤ d := le_max_left _ _
  have b : d ≤ 1 := max_le zero_le_one (min_le_left _ _)
  obtain ⟨j,l⟩ := abs_le.mp h
  have k := mul_nonneg a (sub_nonneg.mpr l)
  have t := mul_le_of_le_one_left (sub_nonneg.mpr l) b
  change g x ≤ M - d * (M - g x) ∧ |M - d * (M - g x)| ≤ M
  rw [abs_le]
  exact ⟨by linarith,by linarith,by linarith⟩

private lemma capContinuous {X : Type*} [MetricSpace X] {S K : Set X} {g : X → ℝ}
    (h : ∀ x ∈ K \ S, ContinuousAt g x) (M : ℝ) (n : ℕ) :
    ContinuousOn (cap S g M n) K := by
  intro x hx
  have c : Continuous (fun y => n * infDist y S - 1) :=
    (continuous_const.mul (continuous_infDist_pt S)).sub continuous_const
  apply ContinuousAt.continuousWithinAt
  by_cases e : x ∈ S
  · have l : n * infDist x S - 1 < 0 := by simp [infDist_zero_of_mem e]
    apply (show ContinuousAt (fun _ : X => M) x from continuousAt_const).congr_of_eventuallyEq
    filter_upwards [c.continuousAt.eventually (gt_mem_nhds l)] with y hy
    simp [cap,max_eq_left ((min_le_right _ _).trans hy.le)]
  exact continuousAt_const.sub
    ((continuous_const.max (continuous_const.min c)).continuousAt.mul
      (continuousAt_const.sub (h x ⟨hx,e⟩)))

private lemma capLimit {X : Type*} [MetricSpace X] {S : Set X} {x : X}
    (s : S.Finite) (l : S.Nonempty) (e : x ∉ S) (g : X → ℝ) (M : ℝ) :
    Tendsto (fun n => cap S g M n x) atTop (𝓝 (g x)) := by
  have b := (s.isClosed.notMem_iff_infDist_pos l).mp e
  apply tendsto_const_nhds.congr'
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2/infDist x S))] with n hn
  have t : 1 ≤ n * infDist x S - 1 := by linarith [(div_le_iff₀ b).mp hn]
  simp [cap,min_eq_left t]

theorem p189_l39 {g : ℝ → ℝ} {a b : ℝ} (e : a ≤ b) (h : intervalStep g a b) :
    ∃ G : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (G n) (Icc a b)) ∧
      (∀ n, ∀ t ∈ Icc a b, g t ≤ G n t) ∧
      Tendsto (fun n => ∫ t in a..b, G n t) atTop (𝓝 (∫ t in a..b, g t)) := by
  obtain ⟨⟨M,m⟩,S,s,w⟩ := h
  let T := insert a S
  have i : T.Finite := s.insert _
  have c := capContinuous (K := Icc a b) (S := T) (g := g)
    (fun x hx => continuousAt_const.congr_of_eventuallyEq
      (w x ⟨hx.1,fun l => hx.2 (mem_insert_of_mem _ l)⟩)) M
  refine ⟨_,c,fun n t ht => (capBounds (S := T) n (m t ht)).1,?_⟩
  have k (n) : IntervalIntegrable (cap T g M n) volume a b :=
    (c n).intervalIntegrable_of_Icc e
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun n => (k n).aestronglyMeasurable_restrict_uIoc)
    (Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_) intervalIntegrable_const ?_
  · rw [uIoc_of_le e] at hx
    simpa only [Real.norm_eq_abs] using (capBounds (S := T) n (m x (Ioc_subset_Icc_self hx))).2
  have j : ∀ᵐ x ∂volume, x ∉ T := ae_iff.mpr (by simpa using i.countable.measure_zero volume)
  filter_upwards [j] with x hx
  exact fun _ => capLimit i (by exact ⟨a,mem_insert _ _⟩) hx g M
abbrev ContinuousStepMajorants := @p189_l39

variable {f : ℂ → Value} {p : ℂ} {r : ℝ}

def angularSteps (f : ℂ → Value) (p : ℂ) (r : ℝ) : Set Value :=
  {x | ∃ g : ℝ → ℝ, intervalStep g (-π) π ∧
    (∀ t ∈ Icc (-π) π, f (circleMap p r t) ≤ ↑(g t)) ∧
    x = ↑((2*π)⁻¹ * ∫ t in -π..π, g t)}

private lemma continuousBelowStep (a : 0 < r) {x : Value} (hx : x ∈ angularSteps f p r) :
    UpperMean f p r ≤ x := by
  obtain ⟨g,⟨⟨M,m⟩,S,s,w⟩,b,rfl⟩ := hx
  let T := circleMap p r '' insert π S
  have i : T.Finite := (s.insert _).image _
  have l : T.Nonempty := ⟨_,mem_image_of_mem _ (mem_insert π S)⟩
  let arg₀ := fun z : ℂ => arg (z-p)
  let v := g ∘ arg₀
  have A (z) : arg₀ z ∈ Icc (-π) π := Ioc_subset_Icc_self (arg_mem_Ioc _)
  have R (z) (hz : z ∈ sphere p r) : circleMap p r (arg₀ z) = z := by
    have j := norm_mul_exp_arg_mul_I (z-p)
    rw [← dist_eq_norm,mem_sphere.mp hz] at j
    simp [circleMap,arg₀,j]
  have C (n) : ContinuousOn (cap T v M n) (sphere p r) := by
    apply capContinuous
    intro z hz
    have n : arg₀ z ∉ insert π S := fun q => hz.2 ⟨_,q,R z hz.1⟩
    have j : z-p ≠ 0 := sub_ne_zero.mpr (fun q => by
      have := mem_sphere.mp hz.1; rw [q,dist_self] at this; exact a.ne this)
    have k : ContinuousAt arg₀ z := (continuousAt_arg
      (mem_slitPlane_iff_arg.mpr ⟨fun e => n (Or.inl e),j⟩)).comp (f := fun w : ℂ => w-p) (x := z) (by fun_prop)
    apply (show ContinuousAt (fun _ : ℂ => v z) z from continuousAt_const).congr_of_eventuallyEq
    exact k.eventually (w _ ⟨A z,fun q => n (Or.inr q)⟩)
  have B (n) : UpperMean f p r ≤ ↑(circleAverage (cap T v M n) p r) := by
    apply csInf_le (OrderBot.bddBelow _)
    refine ⟨_,C n,fun z hz => ?_,rfl⟩
    have j := b _ (A z)
    rw [R z hz] at j
    exact j.trans (WithBot.coe_le_coe.mpr (capBounds (S := T) (g := v) n (m _ (A z))).1)
  have D (n) := (C n).comp_continuous (continuous_circleMap p r)
    (circleMap_mem_sphere p a.le)
  have t : Tendsto (fun n => circleAverage (cap T v M n) p r) atTop
      (𝓝 ((2*π)⁻¹ * ∫ y in -π..π, g y)) := by
    simp_rw [symmetricAverage,smul_eq_mul]
    apply Tendsto.const_mul
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
      (Eventually.of_forall fun n => (D n).aestronglyMeasurable)
      (Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_) intervalIntegrable_const ?_
    · simpa only [Real.norm_eq_abs] using
        (capBounds (S := T) (g := v) n (m _ (A (circleMap p r x)))).2
    have j : ∀ᵐ y ∂(volume : Measure ℝ), circleMap p r y ∉ T :=
      ae_iff.mpr (by simpa [Set.preimage] using! (i.countable.preimage_circleMap p a.ne').measure_zero volume)
    filter_upwards [j] with y hy
    intro h
    rw [uIoc_of_le (neg_le_self Real.pi_pos.le)] at h
    have q : v (circleMap p r y) = g y := by
      simp only [v,arg₀,Function.comp_apply,circleMap,add_sub_cancel_left,exp_mul_I]
      rw [arg_mul_cos_add_sin_mul_I a h]
    exact q ▸ capLimit i l hy v M
  cases e : UpperMean f p r using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe y => exact WithBot.coe_le_coe.mpr (le_of_tendsto_of_tendsto tendsto_const_nhds t
      (Eventually.of_forall fun n => WithBot.coe_le_coe.mp (e.ge.trans (B n))))

private lemma gridAbove {a b : ℝ} (e : a ≤ b) {g : ℝ → ℝ} (c : ContinuousOn g (Icc a b))
    {ε : ℝ} (h : 0 < ε) :
    ∃ s, intervalStep s a b ∧ IntervalIntegrable s volume a b ∧
      ∀ x ∈ Icc a b, g x ≤ s x ∧ s x ≤ g x + ε := by
  obtain ⟨δ,d,j⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous c) (ε/2) (half_pos h)
  let q := fun x : ℝ => (x-a)/δ
  let y := fun i : ℕ => a + i*δ
  let n := fun x => ⌊q x⌋₊
  let s := fun x => g (y (n x)) + ε/2
  have k (x) (hx : x ∈ Icc a b) : 0 ≤ q x := div_nonneg (sub_nonneg.mpr hx.1) d.le
  have w (x) (hx : x ∈ Icc a b) : y (n x) ≤ x ∧ x < y (n x) + δ := by
    have l := (le_div_iff₀ d).mp (Nat.floor_le (k x hx))
    have u := (div_lt_iff₀ d).mp (Nat.lt_floor_add_one (q x))
    unfold y n
    constructor <;> linarith
  have l (x) (hx : x ∈ Icc a b) : y (n x) ∈ Icc a b :=
    ⟨le_add_of_nonneg_right (by positivity),(w x hx).1.trans hx.2⟩
  obtain ⟨M,m⟩ := isCompact_Icc.bddAbove_image c.abs
  have B (x) (hx : x ∈ Icc a b) : |s x| ≤ M + ε/2 := by
    have t : |g (y (n x))| ≤ M := m (mem_image_of_mem _ (l x hx))
    exact (abs_add_le _ _).trans (add_le_add t (abs_of_pos (half_pos h)).le)
  have C : Continuous q := by unfold q; fun_prop
  have A : Measurable s := (measurable_of_countable
    (fun i : ℕ => g (y i) + ε/2)).comp C.measurable.nat_floor
  refine ⟨s,⟨⟨_,B⟩,y '' Iic (n b),(finite_Iic _).image _,?_⟩,?_,?_⟩
  · intro x hx
    have v : (n x : ℝ) < q x := by
      refine (Nat.floor_le (k x hx.1)).lt_of_ne fun H => hx.2 ?_
      refine ⟨n x,Nat.floor_mono (div_le_div_of_nonneg_right
        (sub_le_sub_right hx.1.2 a) d.le),?_⟩
      unfold y
      rw [H]
      unfold q
      rw [div_mul_cancel₀ _ d.ne']
      ring
    filter_upwards [C.continuousAt.eventually (Ioo_mem_nhds v
      (Nat.lt_floor_add_one (q x)))] with t ht
    have u : n t = n x := (Nat.floor_eq_iff
      ((Nat.cast_nonneg (α := ℝ) (n x)).trans ht.1.le)).mpr ⟨ht.1.le,ht.2⟩
    simp [s,u]
  · apply (intervalIntegrable_const (c := M + ε/2)).mono_fun' A.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le e] at hx
    simpa only [Real.norm_eq_abs] using B x (Ioc_subset_Icc_self hx)
  intro x hx
  have t := j _ (l x hx) _ hx (show dist (y (n x)) x < δ by
    rw [Real.dist_eq,abs_lt]; constructor <;> linarith [(w x hx).1,(w x hx).2])
  rw [Real.dist_eq,abs_lt] at t
  unfold s
  constructor <;> linarith [t.1,t.2]

theorem p189_l41 {a b : ℝ} {u : ℝ → Value} (e : a ≤ b)
    (h : ∃ M : ℝ, ∀ y ∈ Icc a b, u y ≤ ↑M) :
    StepUpperIntegral u a b =
      sInf {x : Value | ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
        (∀ y ∈ Icc a b, u y ≤ ↑(g y)) ∧ x = ↑(∫ t in a..b, g t)} := by
  obtain ⟨M,bound⟩ := h
  let X := {x : Value | ∃ g : ℝ → ℝ, ContinuousOn g (Icc a b) ∧
    (∀ y ∈ Icc a b, u y ≤ ↑(g y)) ∧ x = ↑(∫ t in a..b, g t)}
  have n : X.Nonempty := ⟨_,fun _ => M,continuousOn_const,bound,rfl⟩
  have j : intervalStep (fun _ => M) a b :=
    ⟨⟨|M|,fun _ _ => le_rfl⟩,∅,finite_empty,fun _ _ => EventuallyEq.rfl⟩
  unfold StepUpperIntegral p189_l26_step
  refine le_antisymm (le_csInf n ?_) (le_csInf ⟨_,fun _ => M,j,bound,rfl⟩ ?_)
  · rintro _ ⟨g,c,w,rfl⟩
    have q (ε : ℝ) (l : 0 < ε) :
        StepUpperIntegral u a b ≤ ↑((∫ t in a..b, g t) + (b-a)*ε) := by
      obtain ⟨s,k,i,t⟩ := gridAbove e c l
      have v := intervalIntegral.integral_mono_on e i
        ((c.intervalIntegrable_of_Icc e).add intervalIntegrable_const) (fun x hx => (t x hx).2)
      rw [intervalIntegral.integral_add (c.intervalIntegrable_of_Icc e) intervalIntegrable_const,
        intervalIntegral.integral_const,smul_eq_mul] at v
      refine le_trans ?_ (WithBot.coe_le_coe.mpr v)
      exact csInf_le (OrderBot.bddBelow _) ⟨s,k,fun x hx =>
        (w x hx).trans (WithBot.coe_le_coe.mpr (t x hx).1),rfl⟩
    change StepUpperIntegral u a b ≤ _
    cases E : StepUpperIntegral u a b using WithBot.recBotCoe with
    | bot => exact bot_le
    | coe x =>
      have t : Tendsto (fun ε : ℝ => (∫ y in a..b, g y) + (b-a)*ε) (𝓝[>] 0)
          (𝓝 (∫ y in a..b, g y)) := by
        simpa using ((show Continuous (fun ε : ℝ => (∫ y in a..b, g y) + (b-a)*ε) by
          fun_prop).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      exact WithBot.coe_le_coe.mpr (le_of_tendsto_of_tendsto tendsto_const_nhds t
        (eventually_mem_nhdsWithin.mono fun ε hε => WithBot.coe_le_coe.mp (E.ge.trans (q ε hε))))
  rintro _ ⟨g,c,w,rfl⟩
  obtain ⟨G,k,l,t⟩ := p189_l39 e c
  change sInf X ≤ _
  cases E : sInf X using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    apply WithBot.coe_le_coe.mpr
    apply le_of_tendsto_of_tendsto tendsto_const_nhds t
    refine Eventually.of_forall fun i => WithBot.coe_le_coe.mp (E.ge.trans ?_)
    exact csInf_le (OrderBot.bddBelow _) ⟨G i,k i,fun y hy =>
      (w y hy).trans (WithBot.coe_le_coe.mpr (l i y hy)),rfl⟩
abbrev DarbouxByContinuousMajorants := @p189_l41

theorem p189_l42 (a : 0 < r) (k : UpperSemicontinuousOn f (sphere p r)) :
    UpperMean f p r = sInf (angularSteps f p r) := by
  have e := neg_le_self Real.pi_pos.le
  have approx {g : ℂ → ℝ} (c : ContinuousOn g (sphere p r))
      (w : ∀ z ∈ sphere p r, f z ≤ ↑(g z)) {ε : ℝ} (l : 0 < ε) :
      ∃ x : ℝ, ↑x ∈ angularSteps f p r ∧ x ≤ circleAverage g p r + ε := by
    have C := c.comp_continuous (continuous_circleMap p r) (circleMap_mem_sphere p a.le)
    obtain ⟨s,t,i,b⟩ := gridAbove e C.continuousOn l
    refine ⟨_,⟨s,t,fun y hy => (w _ (circleMap_mem_sphere p a.le y)).trans
      (WithBot.coe_le_coe.mpr (b y hy).1),rfl⟩,?_⟩
    have v := intervalIntegral.integral_mono_on e i
      ((C.intervalIntegrable _ _).add intervalIntegrable_const) (fun y hy => (b y hy).2)
    rw [intervalIntegral.integral_add (C.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,smul_eq_mul] at v
    rw [symmetricAverage,smul_eq_mul,inv_mul_le_iff₀ Real.two_pi_pos]
    rw [mul_add,mul_inv_cancel_left₀ Real.two_pi_pos.ne']
    simpa [sub_neg_eq_add,two_mul,Function.comp_def] using v
  have n := majorantExists a k
  have s : (angularSteps f p r).Nonempty := by
    obtain ⟨_,g,c,l,rfl⟩ := n
    obtain ⟨x,i,_⟩ := approx c l one_pos
    exact ⟨_,i⟩
  refine le_antisymm (le_csInf s (fun _ => continuousBelowStep a)) (le_csInf n ?_)
  rintro _ ⟨g,c,w,rfl⟩
  cases h : sInf (angularSteps f p r) using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    apply WithBot.coe_le_coe.mpr
    by_contra! j
    obtain ⟨y,m,b⟩ := approx c w (half_pos (sub_pos.mpr j))
    have v := WithBot.coe_le_coe.mp (h.ge.trans (csInf_le (OrderBot.bddBelow _) m))
    linarith
abbrev UpperMeanBySteps := @p189_l42

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
