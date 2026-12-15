import Zorich.MathematicalAnalysis1.Chapter06.Darboux
import Mathlib.Topology.Order.Monotone

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory Finset
variable {a b c d I : ℝ} {f g : ℝ → ℝ}

local instance : (p353_l19 a b).IsCountablyGenerated := by
  unfold p353_l19
  infer_instance

def stair (p : Division a b) (v : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range p.n, (Set.Ioc (p.x i) (p.x (i+1))).indicator (fun _ => v i) x

lemma stair_at (p : Division a b) (v : ℕ → ℝ) {x i} (hi : i < p.n)
    (hx : x ∈ Set.Ioc (p.x i) (p.x (i+1))) : stair p v x = v i := by
  unfold stair
  rw [sum_eq_single_of_mem i (mem_range.mpr hi),Set.indicator_of_mem hx]
  intro j hj ne
  apply Set.indicator_of_notMem
  intro h
  rcases lt_or_gt_of_ne ne with k|k
  · exact hx.1.not_ge (h.2.trans (nodes p k hi.le))
  · exact h.1.not_ge (hx.2.trans (nodes p k (mem_range.mp hj).le))

lemma stair_int (p : Division a b) (v : ℕ → ℝ) :
    IntegrableOn (stair p v) (Set.Ioc a b) ∧
    (∫ x in Set.Ioc a b, stair p v x) = weight p v := by
  have H (i : ℕ) (_ : i ∈ range p.n) :
      IntegrableOn ((Set.Ioc (p.x i) (p.x (i+1))).indicator (fun _ => v i)) (Set.Ioc a b) :=
    (integrableOn_const (measure_Ioc_lt_top.ne)).indicator measurableSet_Ioc
  refine ⟨integrable_finsetSum _ H,?_⟩
  change (∫ x in Set.Ioc a b, ∑ i ∈ range p.n, (Set.Ioc (p.x i) (p.x (i+1))).indicator (fun _ => v i) x) = _
  rw [integral_finsetSum _ H]
  apply sum_congr rfl
  intro i hi
  have k := mem_range.mp hi
  have sub : Set.Ioc (p.x i) (p.x (i+1)) ⊆ Set.Ioc a b :=
    Set.Ioc_subset_Ioc (by simpa [p.first] using nodes p (Nat.zero_le i) k.le)
      (by simpa [p.last] using nodes p k le_rfl)
  rw [setIntegral_indicator measurableSet_Ioc,Set.inter_eq_self_of_subset_right sub,
    setIntegral_const,Real.volume_real_Ioc_of_le (p.inc i k).le,smul_eq_mul,mul_comm]; rfl

-- 367:25-29 exercise CrossPartitionOrder | Compare the two stair functions pointwise, even across unrelated cuts.
theorem exercise_6_1_1_a (h : Bounded f a b) (p q : Division a b) :
    weight p (low f p) ≤ weight q (high f q) := by
  rw [← (stair_int p _).2,← (stair_int q _).2]
  apply setIntegral_mono_on (stair_int _ _).1 (stair_int _ _).1 measurableSet_Ioc
  intro x hx
  obtain ⟨i,hi,xi⟩ := locate p hx
  obtain ⟨j,hj,xj⟩ := locate q hx
  rw [stair_at p _ hi xi,stair_at q _ hj xj]
  exact (bounds h p hi (Set.Ioc_subset_Icc_self xi)).1.trans
    (bounds h q hj (Set.Ioc_subset_Icc_self xj)).2

def spread (f : ℝ → ℝ) (p : Division a b) (i : ℕ) := high f p i-low f p i
lemma gap_eq (p : Division a b) :
    weight p (spread f p) = weight p (high f p)-weight p (low f p) := by
  simp [weight,spread,sub_mul,sum_sub_distrib]

-- 357:7-358:29 proposition OscillationSuffices | Bound both directed differences of tagged sums by the sum of the two Darboux gaps.
theorem proposition_6_1_2 (hab : a < b) (h : Bounded f a b)
    (k : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ p : Division a b,
      p353_l13 p < δ → weight p (spread f p) < ε) : Proper f a b := by
  apply (p355_l13 hab).mpr
  intro ε he
  obtain ⟨δ,hd,u⟩ := k _ (half_pos he)
  refine ⟨δ,hd,fun p q hp hq => ?_⟩
  have s := u p.p hp
  have t := u q.p hq
  rw [gap_eq] at s t
  obtain ⟨l,r⟩ := p360_l45 h p
  obtain ⟨v,w⟩ := p360_l45 h q
  exact abs_lt.mpr ⟨by linarith [exercise_6_1_1_a h q.p p.p],
    by linarith [exercise_6_1_1_a h p.p q.p]⟩

-- 362:4-25 proposition OscillationCriterion | Proposition 2′, (6.10). Boundedness is explicit since real suprema are totalized.
theorem proposition_6_1_2_prime (hab : a < b) : Proper f a b ↔ Bounded f a b ∧
    Tendsto (fun q : Tagged a b => weight q.p (spread f q.p)) (FineFilter a b) (𝓝 0) := by
  constructor
  · intro u
    have h := proposition_6_1_1 u
    obtain ⟨I,H⟩ := u.2
    obtain ⟨l,r⟩ := (proposition_6_1_3 hab h).mp H
    exact ⟨h,by simpa [gap_eq] using r.sub l⟩
  · rintro ⟨h,u⟩
    apply proposition_6_1_2 hab h
    intro ε he
    obtain ⟨δ,hd,k⟩ := fine_basis.eventually_iff.mp (u.eventually (gt_mem_nhds he))
    exact ⟨δ,hd,fun p hp => @k (leftTags p) hp⟩

def Regular (f : ℝ → ℝ) (a b : ℝ) :=
  ∀ᵐ x ∂volume, x ∈ Set.Ioc a b → ContinuousWithinAt f (Set.Icc a b) x

lemma spread_reg (hf : Proper f a b) : Regular f a b := by
  haveI := fine_ne hf.1
  let u (q : Tagged a b) := stair q.p (spread f q.p)
  let μ := (volume : Measure ℝ).restrict (Set.Ioc a b)
  have B := proposition_6_1_1 hf
  have ui (q : Tagged a b) : Integrable (u q) μ := (stair_int _ _).1
  have nn (q : Tagged a b) : 0 ≤ᵐ[μ] u q := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x hx
    obtain ⟨i,hi,xi⟩ := locate q.p hx
    simp only [Pi.zero_apply,u,stair_at q.p _ hi xi,spread,sub_nonneg]
    exact (bounds B q.p hi (Set.Ioc_subset_Icc_self xi)).1.trans
      (bounds B q.p hi (Set.Ioc_subset_Icc_self xi)).2
  have L := ((proposition_6_1_2_prime hf.1).mp hf).2
  have conv : TendstoInMeasure μ u (p353_l19 a b) 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
      (fun q => (ui q).aestronglyMeasurable) aestronglyMeasurable_zero
    have eq (q) : eLpNorm (u q - 0) 1 μ = ENNReal.ofReal (weight q.p (spread f q.p)) := by
      rw [sub_zero,eLpNorm_one_eq_lintegral_enorm,← (stair_int q.p _).2,
        ofReal_integral_eq_lintegral_ofReal (ui q) (nn q)]
      apply lintegral_congr_ae
      filter_upwards [nn q] with x hx
      rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg hx]
    simp only [sub_zero] at eq
    simpa [Function.comp_def,eq] using (ENNReal.continuous_ofReal.tendsto 0).comp L
  obtain ⟨q,_,h⟩ := conv.exists_seq_tendsto_ae'
  have cuts : (⋃ n, Set.range (q n).p.x).Countable := countable_iUnion fun _ => countable_range _
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp h,
    ae_iff.mpr (show volume {x | ¬ x ∉ ⋃ n, Set.range (q n).p.x} = 0 by
      simpa only [not_not,Set.setOf_mem_eq] using cuts.measure_zero volume)] with x hx xc hxb
  apply Metric.continuousWithinAt_iff.mpr
  intro ε he
  obtain ⟨n,hn⟩ := ((hx hxb).eventually (gt_mem_nhds (show (0 : ℝ → ℝ) x < ε from he))).exists
  obtain ⟨i,hi,xi⟩ := locate (q n).p hxb
  have xr := xi.2.lt_of_ne (fun e => xc (mem_iUnion.mpr ⟨n,_,e.symm⟩))
  obtain ⟨δ,hd,s⟩ := Metric.mem_nhds_iff.mp (Ioo_mem_nhds xi.1 xr)
  refine ⟨δ,hd,fun y _ hy => ?_⟩
  dsimp [u] at hn
  rw [stair_at _ _ hi xi] at hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt ((p356_l50 B _ hi).1
    ⟨y,Set.Ioo_subset_Icc_self (s hy),x,Set.Ioc_subset_Icc_self xi,rfl⟩) hn

lemma stair_limit (hab : a < b) (B : Bounded f a b) (R : Regular f a b) :
    IntervalIntegrable f volume a b ∧ HasRiemann f a b (∫ x in a..b, f x) := by
  haveI := fine_ne hab
  obtain ⟨C,hC⟩ := B
  let μ := (volume : Measure ℝ).restrict (Set.Ioc a b)
  let u (q : Tagged a b) := stair q.p (f ∘ q.t)
  have m (q : Tagged a b) : AEStronglyMeasurable (u q) μ := (stair_int _ _).1.aestronglyMeasurable
  have K (q : Tagged a b) : ∀ᵐ x ∂μ, ‖u q x‖ ≤ C := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x hx
    obtain ⟨i,hi,xi⟩ := locate q.p hx
    simp only [u,stair_at _ _ hi xi,Function.comp_apply,Real.norm_eq_abs]
    exact hC _ (inside q.p hi (q.mem i hi))
  have L : ∀ᵐ x ∂μ, Tendsto (fun q => u q x) (p353_l19 a b) (𝓝 (f x)) := by
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards [R] with x hx hxb
    apply Metric.tendsto_nhds.mpr
    intro ε he
    obtain ⟨δ,hd,s⟩ := Metric.continuousWithinAt_iff.mp (hx hxb) ε he
    refine fine_basis.eventually_iff.mpr ⟨δ,hd,fun q hq => ?_⟩
    obtain ⟨i,hi,xi⟩ := locate q.p hxb
    have ti := q.mem i hi
    rw [show u q x = f (q.t i) from stair_at q.p _ hi xi]
    apply s (inside q.p hi ti)
    apply lt_of_le_of_lt _ ((width_le q.p hi).trans_lt hq)
    rw [Real.dist_eq,abs_le]; unfold dx
    constructor <;> linarith [xi.1,xi.2,ti.1,ti.2]
  have ci : Integrable (fun _ => C) μ := integrableOn_const measure_Ioc_lt_top.ne
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le,intervalIntegral.integral_of_le hab.le]
  constructor
  · apply ci.mono' (aestronglyMeasurable_of_tendsto_ae _ m L)
    apply (ae_restrict_iff' measurableSet_Ioc).mpr
    filter_upwards with x hx
    simpa using hC x (Set.Ioc_subset_Icc_self hx)
  · apply p354_l23.mpr
    exact (tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall m)
      (Eventually.of_forall K) ci L).congr' (Eventually.of_forall fun q => (stair_int q.p _).2)

-- 365:38-366:22 theorem LebesgueCriterion | Relative continuity off a null set. A subsequence of cell spreads vanishes off a null set of cuts.
theorem theorem_6_1 (hab : a < b) : Proper f a b ↔ Bounded f a b ∧ Regular f a b :=
  ⟨fun h => ⟨proposition_6_1_1 h,spread_reg h⟩,
    fun ⟨B,R⟩ => ⟨hab,_,(stair_limit hab B R).2⟩⟩

lemma bridge (h : Proper f a b) :
    IntervalIntegrable f volume a b ∧ HasRiemann f a b (∫ x in a..b, f x) :=
  stair_limit h.1 (proposition_6_1_1 h) (spread_reg h)
lemma unique (hab : a < b) (h : HasRiemann f a b I) : I = ∫ x in a..b, f x := by
  haveI := fine_ne hab
  exact tendsto_nhds_unique (p354_l23.mp h) (p354_l23.mp (bridge ⟨hab,I,h⟩).2)

-- 358:30-52 corollary ContinuousProper | Compactness supplies a bound independently of the partition.
theorem corollary_6_1_1 (hab : a < b) (h : ContinuousOn f (Set.Icc a b)) : Proper f a b := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact (theorem_6_1 hab).mpr ⟨⟨C,by simpa using hC⟩,
    Eventually.of_forall fun _ hx => h _ (Set.Ioc_subset_Icc_self hx)⟩

-- 351:6-352:9 application RecoverPosition | (6.1) Arbitrary velocity samples recover displacement, with relative endpoint derivatives.
theorem p351_l06 (hab : a < b) (h : Chapter05.definition_5_7_1 (Set.Icc a b) g f)
    (u : ContinuousOn f (Set.Icc a b)) : HasRiemann f a b (g b - g a) := by
  obtain ⟨v,w⟩ := bridge (corollary_6_1_1 hab u)
  rwa [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
    (fun x hx => (h x hx).continuousWithinAt) (fun x hx =>
      (h x (Set.Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)) v] at w

-- 352:10-353:7 application ParabolicExhaustion | Fig. 6.1 and (6.2): lower left rectangles are included among the tags and converge to one third.
theorem p352_l10 : HasRiemann (fun x => x^2) 0 1 (1/3) ∧
    ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → x^2 ≤ y^2 := by
  have h := p351_l06 (g := fun x => x^3/3) (f := fun x => x^2) zero_lt_one
    (fun x _ => by
      apply HasDerivAt.hasDerivWithinAt
      convert! ((hasDerivAt_id' x).pow 3).div_const 3 using 1; ring) (by fun_prop)
  exact ⟨by simpa using h,fun _ _ hx hy _ => pow_le_pow_left₀ hx hy _⟩

abbrev CrossPartitionOrder := @exercise_6_1_1_a
abbrev OscillationSuffices := @proposition_6_1_2
abbrev OscillationCriterion := @proposition_6_1_2_prime
abbrev LebesgueCriterion := @theorem_6_1
abbrev ContinuousProper := @corollary_6_1_1
abbrev RecoverPosition := @p351_l06
abbrev ParabolicExhaustion := @p352_l10
end
end Zorich.MathematicalAnalysis1.Chapter06
