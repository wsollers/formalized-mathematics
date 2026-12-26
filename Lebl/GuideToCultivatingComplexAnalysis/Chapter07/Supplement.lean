import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Weighted
import Lebl.GuideToCultivatingComplexAnalysis.Chapter07.Boundary
import Lebl.GuideToCultivatingComplexAnalysis.Chapter01.RealIntegral
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.PolarCoord

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter07
open Set Metric Filter Complex MeasureTheory Bornology
open scoped Topology ENNReal

theorem p172_l70 (t : ℝ) (_ : circleMap 0 1 t ≠ 1) :
    ((1+circleMap 0 1 t)/(1-circleMap 0 1 t)).re = 0 := by
  have h := p171_l17 1 t
  simp only [Density,p171_l14,one_pow,sub_self,zero_div,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
abbrev ImaginaryRimQuotient := p172_l70

theorem p173_l16 (w : ℂ) (m : w ∈ sphere (0:ℂ) 1) :
    Harmonic (fun z => poissonKernel 0 z w) (ball 0 1) := by
  have d : Chapter02.Holomorphic (fun z => (w+z)/(w-z)) (ball 0 1) := by
    intro z hz
    have n : w-z ≠ 0 := sub_ne_zero.mpr fun e =>
      (mem_ball.mp hz).ne (e ▸ mem_sphere.mp m)
    exact (differentiableAt_id.const_add _).div (differentiableAt_id.const_sub _) n
  apply harmCongr isOpen_ball (p166_l60 isOpen_ball d).1
  intro z _
  simp [poissonKernel_eq_re_herglotzRieszKernel,herglotzRieszKernel]
abbrev HarmonicKernelSlice := p173_l16

theorem p174_l08 {u : ℂ → ℝ} (k : ContinuousOn u (sphere 0 1)) :
    TendstoUniformly (fun r t => extension 0 1 u (circleMap 0 r t))
      (fun t => u (circleMap 0 1 t)) (𝓝[<] 1) := by
  obtain ⟨_,c,e⟩ := theorem_7_2_3 k
  apply Metric.tendstoUniformly_iff.mpr
  intro ε a
  obtain ⟨δ,d,h⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall _ _).uniformContinuousOn_of_continuous c) ε a
  filter_upwards [Ioo_mem_nhdsLT (show max 0 (1-δ) < 1 by
    rw [max_lt_iff]; constructor <;> linarith)] with r hr
  obtain ⟨l,b⟩ := max_lt_iff.mp hr.1
  intro t
  have j := circleMap_mem_sphere (0:ℂ) zero_le_one t
  rw [← e j]
  refine h _ (sphere_subset_closedBall j) _
    (closedBall_subset_closedBall hr.2.le (sphere_subset_closedBall
      (circleMap_mem_sphere 0 l.le t))) ?_
  rw [dist_eq_norm,circleMap,circleMap,zero_add,zero_add,← sub_mul,norm_mul,norm_exp]
  rw [← ofReal_sub,norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)]
  simp
  linarith
abbrev UniformRadialTrace := @p174_l08

abbrev p174_l55 := Complex.polarCoord
abbrev PolarChart := p174_l55

theorem p185_l13 (A w : ℂ) :
    (A*(w+2*(Real.pi:ℂ)*I)).re = (A*w).re ↔ A.im = 0 := by
  rw [mul_add,add_re,add_eq_left]
  simp [Real.pi_ne_zero]
abbrev SingleValuedRealLogTerm := p185_l13

theorem exercise_7_2_7_c_counterexample : Martin ∅ (fun _ => 0) := by
  simp [Martin,p176_l18,Harmonic,definition_7_1_1,InnerProductSpace.HarmonicOnNhd]
abbrev VacuousMartin := exercise_7_2_7_c_counterexample

theorem exercise_7_4_2_counterexample :
    IsCompact (∅ : Set ℂ) ∧ UpperSemicontinuousOn (fun _ : ℂ => (⊥ : Value)) ∅ ∧
    ¬∃ z ∈ (∅ : Set ℂ), IsMaxOn (fun _ => (⊥ : Value)) ∅ z :=
  ⟨isCompact_empty,fun _ h => h.elim,by simp⟩
abbrev EmptyExtremum := exercise_7_4_2_counterexample

theorem p188_l10 {f : ℝ → ℝ} : ConvexOn ℝ univ f ↔
    ∀ a b : ℝ, a < b → ∀ A B : ℝ, f a ≤ A*a+B → f b ≤ A*b+B →
      ∀ x ∈ Icc a b, f x ≤ A*x+B := by
  rw [convexOn_iff_slope_mono_adjacent]
  constructor
  · rintro ⟨_,l⟩ a b _ A B p q x ⟨hx,hy⟩
    rcases hx.eq_or_lt with rfl|s
    · exact p
    rcases hy.eq_or_lt with rfl|t
    · exact q
    have h := (div_le_div_iff₀ (sub_pos.mpr s) (sub_pos.mpr t)).mp
      (l (mem_univ _) (mem_univ _) s t)
    apply le_of_mul_le_mul_right _ (sub_pos.mpr (s.trans t))
    nlinarith [mul_le_mul_of_nonneg_right p (sub_pos.mpr t).le,
      mul_le_mul_of_nonneg_right q (sub_pos.mpr s).le]
  intro l
  refine ⟨convex_univ,?_⟩
  intro a x b _ _ s t
  let A := (f b-f a)/(b-a)
  have e : A*(b-a) = f b-f a := div_mul_cancel₀ _ (sub_ne_zero.mpr (s.trans t).ne')
  have k := l a b (s.trans t) A (f a-A*a) (by linarith) (by linarith) x ⟨s.le,t.le⟩
  apply le_trans (b := A)
  · rw [div_le_iff₀ (sub_pos.mpr s)]; linarith
  rw [le_div_iff₀ (sub_pos.mpr t)]; linarith
abbrev ConvexChordCriterion := @p188_l10

theorem p189_l07 :
    ∃ f : ℝ → ℝ, UpperSemicontinuousOn f (Icc 0 1) ∧ ¬BddBelow (f '' Icc 0 1) := by
  let f := fun x : ℝ => -(x⁻¹)^2
  refine ⟨f,fun x _ => ?_,?_⟩
  · by_cases h : x = 0
    · intro y l
      simp [h,f] at l
      exact Eventually.of_forall fun z => lt_of_le_of_lt (neg_nonpos.mpr (sq_nonneg _)) l
    exact fun _ l => (show ContinuousAt f x by unfold f; fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds l)
  rintro ⟨B,b⟩
  have a : 1 ≤ |B|+1 := by linarith [abs_nonneg B]
  have m : (|B|+1)⁻¹ ∈ Icc (0:ℝ) 1 := ⟨by positivity,inv_le_one_of_one_le₀ a⟩
  have y := b (mem_image_of_mem f m)
  simp only [f,inv_inv] at y
  nlinarith [neg_le_abs B,abs_nonneg B,sq_nonneg |B|]
abbrev UpperSemicontinuousUnboundedBelow := p189_l07

/-- A step function has a lower bound even when the endpoint values
are unrelated to its value on the interior of a cell. -/
private lemma stepLowerBound {f : ℝ → ℝ} {a b v : ℝ} (step : AppendixB.Step f a b v) :
    ∃ B, ∀ x ∈ Icc a b, B ≤ f x := by
  induction step with
  | @flat a b k _ constant =>
    refine ⟨min (min (f a) (f b)) k, fun x hx => ?_⟩
    rcases hx.1.eq_or_lt with rfl | left
    · exact (min_le_left _ _).trans (min_le_left _ _)
    rcases hx.2.eq_or_lt with rfl | right
    · exact (min_le_left _ _).trans (min_le_right _ _)
    rw [constant x ⟨left, right⟩]
    exact min_le_right _ _
  | @join a c b _ _ _ _ first last =>
    obtain ⟨L, left⟩ := first
    obtain ⟨R, right⟩ := last
    refine ⟨min L R, fun x hx => ?_⟩
    rcases le_total x c with before | after
    · exact (min_le_left _ _).trans (left x ⟨hx.1, before⟩)
    exact (min_le_right _ _).trans (right x ⟨after, hx.2⟩)

private lemma riemannLowerBound {f : ℝ → ℝ} {a b : ℝ}
    (integrable : Chapter01.Riemann.Integrable f a b) :
    ∃ B, ∀ x ∈ Icc a b, B ≤ f x := by
  obtain ⟨_, _, _, _, lower, _, bounds, _⟩ := integrable 1 one_pos
  obtain ⟨B, bound⟩ := stepLowerBound lower
  exact ⟨B, fun x hx => (bound x hx).trans (bounds x hx).1⟩

/-- Supplied counterexample for p. 189. The continuous map
z ↦ min(1, |Im z|) takes the unit circle onto [0, 1]. Pulling back
the unbounded example therefore gives a nonintegrable angular trace
in the setting of the sub-mean-value property itself. -/
theorem p189_l08 :
    (∃ f : ℝ → ℝ, UpperSemicontinuousOn f (Icc 0 1) ∧
      ¬Chapter01.Riemann.Integrable f 0 1) ∧
    ∃ u : ℂ → ℝ, UpperSemicontinuous u ∧
      ¬Chapter01.Riemann.Integrable (fun θ => u (circleMap 0 1 θ)) (-Real.pi) Real.pi := by
  obtain ⟨f, upper, unbounded⟩ := p189_l07
  let project (z : ℂ) := min 1 |z.im|
  have continuous : Continuous project := by
    unfold project
    fun_prop
  have rangeBound (z : ℂ) : project z ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  refine ⟨⟨f, upper, ?_⟩, f ∘ project, ?_, ?_⟩
  · intro integrable
    obtain ⟨B, bound⟩ := riemannLowerBound integrable
    apply unbounded
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact bound x hx
  · intro z y above
    have tends : Tendsto project (𝓝 z) (𝓝[Icc 0 1] (project z)) :=
      tendsto_nhdsWithin_iff.mpr ⟨continuous.tendsto z, Eventually.of_forall rangeBound⟩
    exact tends.eventually (upper (project z) (rangeBound z) y above)
  · intro integrable
    obtain ⟨B, bound⟩ := riemannLowerBound integrable
    apply unbounded
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have angle : Real.arcsin x ∈ Icc (-Real.pi) Real.pi :=
      ⟨(neg_nonpos.mpr Real.pi_pos.le).trans (Real.arcsin_nonneg.mpr hx.1),
       (Real.arcsin_le_pi_div_two x).trans (half_le_self Real.pi_pos.le)⟩
    have onto : project (circleMap 0 1 (Real.arcsin x)) = x := by
      unfold project
      rw [circleMap_zero_im, one_mul,
        Real.sin_arcsin (by linarith [hx.1]) hx.2, abs_of_nonneg hx.1, min_eq_right hx.2]
    simpa only [Function.comp_apply, onto] using bound (Real.arcsin x) angle
abbrev UpperSemicontinuityDoesNotGiveRiemann := p189_l08

private lemma lowerOfSum {X : Set Value} (n : X.Nonempty) {x y : ℝ}
    (t : ∀ z ∈ X, (↑x : Value) ≤ z + ↑y) :
    (↑x : Value) ≤ sInf X + ↑y := by
  have b : ↑(x-y) ≤ sInf X := by
    apply le_csInf n
    intro z hz
    have k := t z hz
    cases z using WithBot.recBotCoe with
    | bot => simp at k
    | coe z =>
      rw [← WithBot.coe_add,WithBot.coe_le_coe] at k
      exact WithBot.coe_le_coe.mpr (by linarith)
  simpa [← WithBot.coe_add] using add_le_add b (le_refl (↑y : Value))

theorem p190_l59 {u v : ℂ → Value} {z : ℂ} {r : ℝ} (a : 0 < r)
    (c : UpperSemicontinuousOn u (sphere z r)) (d : UpperSemicontinuousOn v (sphere z r)) :
    UpperMean (u+v) z r ≤ UpperMean u z r + UpperMean v z r := by
  cases e : UpperMean (u+v) z r using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe x =>
    have q (i) (hi : i ∈ upperValues v z r) : (↑x : Value) ≤ UpperMean u z r + i := by
      obtain ⟨g,k,h,rfl⟩ := hi
      apply lowerOfSum (majorantExists a c)
      rintro _ ⟨f,l,t,rfl⟩
      rw [← WithBot.coe_add,← e]
      apply csInf_le (OrderBot.bddBelow _)
      exact ⟨f+g,l.add k,fun y hy => by
        simp only [Pi.add_apply,WithBot.coe_add]; exact add_le_add (t y hy) (h y hy),
        by rw [Real.circleAverage_add (l.circleIntegrable a.le) (k.circleIntegrable a.le)]⟩
    cases b : UpperMean u z r using WithBot.recBotCoe with
    | bot =>
      obtain ⟨i,hi⟩ := majorantExists a d
      have l := q i hi
      simp [b] at l
    | coe y =>
      rw [add_comm]
      apply lowerOfSum (majorantExists a d)
      intro i hi
      simpa [b,add_comm] using q i hi
abbrev UpperMeanSubadditivity := @p190_l59

theorem p191_l42 {U : Set ℂ} {u : ℂ → Value} {z : ℂ}
    (o : IsOpen U) (h : Subharmonic u U) (m : IsLocalMax u z) (a : z ∈ U) :
    u =ᶠ[𝓝 z] fun _ => u z := by
  obtain ⟨r,b,s⟩ := Metric.mem_nhds_iff.mp ((o.eventually_mem a).and m)
  have l : ball z r ⊆ U := fun _ hy => (s hy).1
  have k : Subharmonic u (ball z r) :=
    ⟨h.1.mono l,fun p t e j => h.2 p t e (j.trans l)⟩
  filter_upwards [ball_mem_nhds z b] with y hy
  exact theorem_7_4_5 isOpen_ball (convex_ball z r).isPreconnected k (mem_ball_self b)
    (fun _ h => (s h).2) y hy
abbrev LocalMaximumPlateau := @p191_l42

theorem p192_l17 {ι : Type*} [Nonempty ι] {f : ι → ℝ → ℝ}
    (h : ∀ i, ConvexOn ℝ univ (f i)) (b : ∀ x, BddAbove (range fun i => f i x)) :
    ConvexOn ℝ univ (fun x => ⨆ i, f i x) := by
  apply p188_l10.mpr
  intro a c l A B u v x hx
  apply ciSup_le
  intro i
  exact p188_l10.mp (h i) a c l A B ((le_ciSup (b a) i).trans u)
    ((le_ciSup (b c) i).trans v) x hx
abbrev FiniteValuedConvexEnvelope := @p192_l17

set_option maxHeartbeats 800000 in
theorem exercise_7_4_13_c_hint {U : Set ℂ} {p : ℕ → ℂ} (b : IsBounded U)
    (a : ∀ i, p i ∈ U) (h : U ⊆ closure (range p)) :
    U ⊆ closure (U ∩ {z | LogPotential p z = ⊥}) ∧
      ∀ᵐ z ∂volume, z ∈ U → LogPotential p z ≠ ⊥ := by
  classical
  refine ⟨h.trans (closure_mono ?_),?_⟩
  · rintro _ ⟨n,rfl⟩
    exact ⟨a n,atAtom p n⟩
  let r := fun n : ℕ => (1/2:ℝ)^n
  have d (n) : 0 < r n := by unfold r; positivity
  have j : Summable (fun n => r n ^ 2 * Real.pi) := by
    have s : Summable (fun n : ℕ => ((1/2:ℝ)^2)^n * Real.pi) :=
      (summable_geometric_of_lt_one (r := (1/2:ℝ)^2) (by norm_num) (by norm_num)).mul_right Real.pi
    exact s.congr (fun n => by unfold r; rw [← pow_mul,← pow_mul,mul_comm (2:ℕ)])
  have B : (∑' n, volume (ball (p n) (r n))) ≠ ∞ := by
    have E (n) : volume (ball (p n) (r n)) = ENNReal.ofReal (r n ^ 2 * Real.pi) := by
      rw [Complex.volume_ball,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.ofReal_pow (d n).le,
        ← NNReal.coe_real_pi,ENNReal.ofReal_coe_nnreal]
    simp_rw [E]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) j]
    exact ENNReal.ofReal_ne_top
  have N : ∀ᵐ z ∂volume, z ∉ range p :=
    ae_iff.mpr (by simpa using! (countable_range p).measure_zero volume)
  obtain ⟨M,m⟩ := Metric.isBounded_iff.mp b
  filter_upwards [N,ae_eventually_notMem B] with z nz hz
  intro hU
  have n (i) : z ≠ p i := fun e => nz ⟨i,e.symm⟩
  have S : Summable (logTerm p z) := by
    have k := summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1/2:ℝ)‖ < 1)
    have q := (k.mul_left (Real.log 2)).add (summable_geometric_two.mul_left |M|)
    apply q.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hz] with i hi
    have l : r i ≤ ‖z-p i‖ := by simpa [mem_ball,dist_eq_norm] using hi
    have v := Real.log_le_log (d i) l
    simp only [r,Real.log_pow,one_div,Real.log_inv] at v
    have w := m hU (a i)
    rw [dist_eq_norm] at w
    have u := Real.log_le_sub_one_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (n i)))
    have y : |Real.log ‖z-p i‖| ≤ Real.log 2 * i + |M| := by
      rw [abs_le]
      constructor <;> nlinarith [le_abs_self M,abs_nonneg M,
        mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) (Nat.cast_nonneg (α := ℝ) i)]
    simp only [logTerm,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      pow_succ,pow_zero,one_mul,Pi.add_apply]
    unfold r at d
    nlinarith [mul_le_mul_of_nonneg_left y (d i).le,
      mul_nonneg (d i).le (abs_nonneg (Real.log ‖z-p i‖))]
  simp [LogPotential,p192_l50,n,S]
abbrev DenseNullPoles := @exercise_7_4_13_c_hint

end Lebl.GuideToCultivatingComplexAnalysis.Chapter07
