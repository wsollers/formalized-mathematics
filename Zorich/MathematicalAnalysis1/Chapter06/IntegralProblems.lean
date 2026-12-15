import Zorich.MathematicalAnalysis1.Chapter06.Classes
import Zorich.MathematicalAnalysis1.Chapter02.CantorDigits
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.Perfect

namespace Zorich.MathematicalAnalysis1.Chapter06
noncomputable section
open Set Filter Topology MeasureTheory
variable {a b : ℝ} {f g : ℝ → ℝ}

-- 367:46-48 definition DarbouxIntegrals | Take the supremum of the lower sums and infimum of the upper sums separately.
def p367_l46 (f : ℝ → ℝ) (a b : ℝ) :=
  (sSup (range fun p : Division a b => weight p (low f p)),
   sInf (range fun p : Division a b => weight p (high f p)))

-- 367:46-48 exercise LowerBelowUpper | Nonempty families have cross bounds without a measurability assumption.
theorem exercise_6_1_1_c (hab : a < b) (h : Bounded f a b) :
    (p367_l46 f a b).1 ≤ (p367_l46 f a b).2 := by
  obtain ⟨q,_⟩ := p353_l24 hab zero_lt_one
  letI : Nonempty (Division a b) := ⟨q.p⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨p,rfl⟩; apply le_csInf (range_nonempty _)
  rintro _ ⟨r,rfl⟩; exact exercise_6_1_1_a h p r

-- 368:12-13 claim OneSmallGap | Necessity in 1(f) uses the arbitrary-fineness construction.
theorem p368_l12 (h : Proper f a b) (ε : ℝ) (he : 0 < ε) :
    ∃ p : Division a b, weight p (high f p) - weight p (low f p) < ε := by
  haveI := fine_ne h.1
  obtain ⟨q,hq⟩ := ((((proposition_6_1_2_prime h.1).mp h).2).eventually (gt_mem_nhds he)).exists
  exact ⟨q.p,by rwa [← gap_eq]⟩

-- 368:15-16 exercise TernaryNull | The closed Chapter 2 digit construction is the union of two scaled copies. Its finite measure is at most two thirds of itself.
theorem exercise_6_1_2_a : definition_6_1_7 (⋂ n, Chapter02.digitStage false n) := by
  rw [Chapter02.exercise_2_4_7_c.2,p364_l18]
  have L : (fun x : ℝ => x/3) '' cantorSet ⊆ (3*·) ⁻¹' cantorSet := by
    rintro _ ⟨x,hx,rfl⟩; change 3*(x/3) ∈ cantorSet; rwa [show 3*(x/3) = x by ring]
  have R : (fun x : ℝ => (2+x)/3) '' cantorSet ⊆
      (3*·) ⁻¹' ((· + (-2)) ⁻¹' cantorSet) := by
    rintro _ ⟨x,hx,rfl⟩; change 3*((2+x)/3)+(-2) ∈ cantorSet
    rwa [show 3*((2+x)/3)+(-2) = x by ring]
  have H := (measure_union_le ((fun x : ℝ => x/3) '' cantorSet)
    ((fun x : ℝ => (2+x)/3) '' cantorSet) (μ := volume)).trans
      (add_le_add (measure_mono L) (measure_mono R))
  rw [← cantorSet_eq_union_halves,Real.volume_preimage_mul_left (by norm_num),
    Real.volume_preimage_mul_left (by norm_num),measure_preimage_add_right] at H
  have A : volume cantorSet ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono cantorSet_subset_unitInterval) measure_Icc_lt_top).ne
  have B := ENNReal.toReal_mono (by finiteness) H
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)] at B
  norm_num at B
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm (by linarith) ENNReal.toReal_nonneg)).resolve_right A

-- 368:16-18 exercise FatCantor | Remove small open holes at every rational, then discard the countable scattered remainder.
theorem exercise_6_1_2_a_fat :
    ∃ K ⊆ Icc (0:ℝ) 1, Perfect K ∧ interior K = ∅ ∧ ¬ definition_6_1_7 K := by
  obtain ⟨U,hQ,ho,hu⟩ := (range ((↑) : ℚ → ℝ)).exists_isOpen_lt_of_lt 1
    (p365_l31.trans_lt zero_lt_one)
  obtain ⟨V,K,hV,hK,e⟩ := exists_countable_union_perfect_of_isClosed
    (isClosed_Icc.sdiff ho : IsClosed (Icc (0:ℝ) 1 \ U))
  have sub : K ⊆ Icc (0:ℝ) 1 \ U := by rw [e]; exact subset_union_right
  refine ⟨K,sub.trans sdiff_subset,hK,?_,?_⟩
  · apply eq_empty_of_forall_notMem
    intro x hx
    obtain ⟨δ,hd,h⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    obtain ⟨q,l,r⟩ := exists_rat_btwn (show x-δ < x+δ by linarith)
    exact (sub (h (show (q:ℝ) ∈ Metric.ball x δ by
      rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith))).2
        (hQ (mem_range_self q))
  · intro h
    have z : volume (Icc (0:ℝ) 1 \ U) = 0 := by
      rw [e]; exact measure_union_null (hV.measure_zero _) (cover_null h)
    have v := (measure_mono (μ := volume) (show Icc (0:ℝ) 1 ⊆ (Icc 0 1 \ U) ∪ U by
      intro x hx; by_cases t : x ∈ U <;> simp [hx,t])).trans (measure_union_le _ _)
    exact hu.not_ge (by simpa [z,Real.volume_Icc] using v)
abbrev FatCantor := @exercise_6_1_2_a_fat

-- 368:19-21 exercise CantorIndicator | For a relatively closed set with dense relative complement, continuity fails precisely on the set.
theorem exercise_6_1_2_b {S : Set ℝ} (hS : IsClosed S) (sub : S ⊆ Icc 0 1)
    (hd : ∀ x ∈ S, x ∈ closure (Icc (0:ℝ) 1 \ S)) :
    Proper (S.indicator (fun _ => (1:ℝ))) 0 1 ↔ volume S = 0 := by
  classical
  let u := S.indicator (fun _ => (1:ℝ))
  rw [theorem_6_1 zero_lt_one]
  constructor
  · rintro ⟨_,h⟩
    suffices H : ∀ᵐ x ∂volume, x ∉ S by simpa using ae_iff.mp H
    filter_upwards [h,volume.ae_ne 0] with x hx hn hs
    obtain ⟨δ,hδ,k⟩ := Metric.continuousWithinAt_iff.mp
      (hx ⟨(sub hs).1.lt_of_ne hn.symm,(sub hs).2⟩) 1 one_pos
    obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp (hd x hs) δ hδ
    have t := k hy.1 (by rwa [dist_comm])
    simp [hs,hy.2] at t
  · intro h
    refine ⟨⟨1,by intro x _; by_cases e : x ∈ S <;> simp [e]⟩,?_⟩
    filter_upwards [ae_iff.mpr (show volume {x | ¬ x ∉ S} = 0 by simpa using h)] with x hx _
    exact (continuousAt_const.congr ((show ∀ᶠ y in 𝓝 x, y ∉ S from hS.isOpen_compl.mem_nhds hx).mono
      fun _ hy => (indicator_of_notMem hy _).symm)).continuousWithinAt

-- 368:22-24 exercise SingularStaircase | Push an atomless unit mass into the ternary set and take its cumulative mass.
theorem exercise_6_1_2_c :
    definition_6_1_7 cantorSet ∧ ∃ F : ℝ → ℝ, Monotone F ∧ Continuous F ∧
      F 0 = 0 ∧ F 1 = 1 ∧ ∀ x ∉ cantorSet, HasDerivAt F 0 x := by
  classical
  refine ⟨by rw [← Chapter02.exercise_2_4_7_c.2]; exact exercise_6_1_2_a,?_⟩
  let e := PolishSpace.measurableEquivNatBoolOfNotCountable
    (show ¬Countable ℝ from not_countable_iff.mpr inferInstance)
  let g : ℝ → ℝ := fun t => (cantorSetHomeomorphNatToBool.symm (e t) : ℝ)
  have mem (t) : g t ∈ cantorSet := (cantorSetHomeomorphNatToBool.symm (e t)).property
  have inj : Function.Injective g := Subtype.val_injective.comp
    (cantorSetHomeomorphNatToBool.symm.injective.comp e.injective)
  have mg : Measurable g := measurable_subtype_coe.comp
    (cantorSetHomeomorphNatToBool.symm.continuous.measurable.comp e.measurable)
  have atom (x : ℝ) : ∀ᵐ t ∂volume, g t ≠ x := by
    apply ae_iff.mpr
    have h : {t | ¬ g t ≠ x}.Subsingleton := by
      intro u hu v hv
      exact inj ((not_not.mp hu).trans (not_not.mp hv).symm)
    exact h.countable.measure_zero _
  let A (x t : ℝ) := if g t ≤ x then (1:ℝ) else 0
  let F (x : ℝ) := ∫ t in (0:ℝ)..1, A x t
  have meas (x) : Measurable (A x) :=
    Measurable.ite (measurableSet_le mg measurable_const) measurable_const measurable_const
  have bd (x t) : ‖A x t‖ ≤ 1 := by unfold A; split <;> simp
  have ii (x) : IntervalIntegrable (A x) volume 0 1 :=
    (intervalIntegrable_const (c := (1:ℝ))).mono_fun (meas x).aestronglyMeasurable
      (Eventually.of_forall fun t => by simpa using bd x t)
  refine ⟨F,?_,continuous_iff_continuousAt.mpr ?_,?_,?_,?_⟩
  · intro x y h
    apply intervalIntegral.integral_mono_on zero_le_one (ii x) (ii y)
    intro t _
    by_cases k : g t ≤ x
    · simp [A,k,k.trans h]
    · simp only [A,if_neg k]; split <;> norm_num
  · intro x
    refine intervalIntegral.continuousAt_of_dominated_interval (F := A)
      (bound := fun _ => 1) (Eventually.of_forall fun y => (meas y).aestronglyMeasurable)
      (Eventually.of_forall fun y => Eventually.of_forall fun t _ => bd y t)
      intervalIntegrable_const ?_
    filter_upwards [atom x] with t ht _
    rcases lt_or_gt_of_ne ht with h|h
    · exact (continuousAt_const (y := (1:ℝ))).congr
        ((lt_mem_nhds h).mono fun y hy => (if_pos (le_of_lt hy)).symm)
    · exact (continuousAt_const (y := (0:ℝ))).congr
        ((gt_mem_nhds h).mono fun y hy => (if_neg (not_le.mpr hy)).symm)
  · have z : A 0 =ᵐ[volume] fun _ => 0 := by
      filter_upwards [atom 0] with t ht
      exact if_neg ((cantorSet_subset_unitInterval (mem t)).1.lt_of_ne ht.symm).not_ge
    simpa [F] using (intervalIntegral.integral_congr_ae (a := (0:ℝ)) (b := 1)
      (z.mono fun t ht _ => ht))
  · have u : A 1 = fun _ => 1 := funext fun t =>
      if_pos (cantorSet_subset_unitInterval (mem t)).2
    simp [F,u]
  · intro x hx
    obtain ⟨δ,hd,sub⟩ := Metric.mem_nhds_iff.mp (isClosed_cantorSet.isOpen_compl.mem_nhds hx)
    apply (hasDerivAt_const x (F x)).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds x hd] with y hy
    have h (t) : g t ≤ y ↔ g t ≤ x := by
      have n : g t ∉ Metric.ball x δ := fun h => sub h (mem t)
      rw [Metric.mem_ball,Real.dist_eq,abs_lt] at n hy
      push Not at n
      constructor <;> intro l <;> by_contra! k <;> grind
    have u : A y = A x := by ext t; simp [A,h]
    simp [F,u]
abbrev SingularStaircase := @exercise_6_1_2_c

-- 368:26-27 exercise SpikeSums | Direct argument: approximate uniformly by functions with finite support, without any null-set criterion.
theorem exercise_6_1_3_a (hab : a < b) : HasRiemann Chapter04.example_4_1_12_rule a b 0 := by
  classical
  let R := Chapter04.example_4_1_12_rule
  intro ε he
  obtain ⟨N,hN⟩ := exists_nat_gt ((b-a)/(ε/2))
  have hn : 0 < (N:ℝ) := (div_pos (sub_pos.mpr hab) (half_pos he)).trans hN
  let S := (Chapter04.p177_l30 (U := Icc a b) (Metric.isBounded_Icc a b) N).toFinset
  have hc : 0 < (S.card:ℝ)+1 := by positivity
  let δ := ε/2 / (2*((S.card:ℝ)+1))
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun q hq => ?_⟩
  have spike (z : ℝ) :
      (∑ i ∈ Finset.range q.p.n, (if q.t i = z then 1 else 0 : ℝ) * dx q.p i) ≤ 2*δ := by
    let T := (Finset.range q.p.n).filter (fun i => q.t i = z)
    have small : T.card ≤ 2 := by
      by_cases t : T.Nonempty
      · let j := T.min' t
        obtain ⟨hj,ej⟩ := Finset.mem_filter.mp (T.min'_mem t)
        have sub : T ⊆ {j,j+1} := by
          intro i hi
          obtain ⟨u,e⟩ := Finset.mem_filter.mp hi
          have ji : j ≤ i := T.min'_le i hi
          have h : i ≤ j+1 := by
            by_contra! l
            have r := (q.p.inc (j+1) (l.trans (Finset.mem_range.mp u))).trans_le
              (nodes q.p l (Finset.mem_range.mp u).le)
            have v := (q.mem j (Finset.mem_range.mp hj)).2
            have w := (q.mem i (Finset.mem_range.mp u)).1
            rw [e] at w; rw [ej] at v; linarith
          simp only [Finset.mem_insert,Finset.mem_singleton]; omega
        exact (Finset.card_le_card sub).trans (by simp)
      · simp [Finset.not_nonempty_iff_eq_empty.mp t]
    simp only [ite_mul,one_mul,zero_mul,← Finset.sum_filter]
    apply le_trans (b := ∑ _i ∈ T, δ)
    · exact Finset.sum_le_sum fun i hi => (width_le q.p
        (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)).trans hq.le
    · simpa using mul_le_mul_of_nonneg_right (show (T.card:ℝ) ≤ 2 by exact_mod_cast small) hd.le
  have cmp (i) (hi : i ∈ Finset.range q.p.n) :
      R (q.t i) ≤ 1/(N:ℝ) + ∑ z ∈ S, (if q.t i = z then 1 else 0 : ℝ) := by
    have hi' := Finset.mem_range.mp hi
    by_cases h : Irrational (q.t i)
    · rw [show R (q.t i) = 0 from Chapter04.p177_l21.2 _ h]; positivity
    obtain ⟨r,e⟩ := exists_rat_of_not_irrational h
    by_cases u : r.den < N
    · have t : q.t i ∈ S := by
        simp only [S,Set.Finite.mem_toFinset]
        exact ⟨inside q.p hi' (q.mem i hi'),r.num,r.den,r.den_pos,u,e.trans (Rat.cast_def r)⟩
      simpa [t] using (Rrange (q.t i)).2.trans (le_add_of_nonneg_left (by positivity : 0 ≤ 1/(N:ℝ)))
    · rw [e]; unfold R; rw [Chapter04.p177_l21.1]
      exact (one_div_le_one_div_of_le hn (by exact_mod_cast le_of_not_gt u)).trans
        (le_add_of_nonneg_right (by positivity))
  rw [zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ definition_6_1_3 R q from
    Finset.sum_nonneg fun i hi => mul_nonneg (Rrange _).1 (width_pos q.p (Finset.mem_range.mp hi)).le)]
  refine lt_of_le_of_lt (Finset.sum_le_sum (fun i hi =>
    mul_le_mul_of_nonneg_right (cmp i hi) (width_pos q.p (Finset.mem_range.mp hi)).le)) ?_
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,← Finset.mul_sum,widths]
  rw [Finset.sum_comm]
  have c := Finset.sum_le_sum (s := S) fun z _ => spike z
  rw [Finset.sum_const,nsmul_eq_mul] at c
  have d : 2*((S.card:ℝ)+1)*δ = ε/2 := mul_div_cancel₀ _ (by positivity)
  have k : 1/(N:ℝ)*(b-a) < ε/2 := by
    rw [one_div,inv_mul_eq_div,div_lt_iff₀ hn]
    nlinarith [(div_lt_iff₀ (half_pos he)).mp hN]
  nlinarith
-- 368:38-39 exercise MaxMinProper | Both lattice operations preserve boundedness and continuity away from the union of exceptional sets.
theorem exercise_6_1_4 (u : Proper f a b) (v : Proper g a b) :
    Proper (fun x => max (f x) (g x)) a b ∧ Proper (fun x => min (f x) (g x)) a b := by
  obtain ⟨C,hC⟩ := proposition_6_1_1 u
  obtain ⟨D,hD⟩ := proposition_6_1_1 v
  constructor <;> apply (theorem_6_1 u.1).mpr <;> refine ⟨⟨max C D,?_⟩,?_⟩
  · intro x hx; cases max_choice (f x) (g x) <;> simp_all [le_max_of_le_left,le_max_of_le_right]
  · filter_upwards [spread_reg u,spread_reg v] with x s t hx; exact (s hx).max (t hx)
  · intro x hx; cases min_choice (f x) (g x) <;> simp_all [le_max_of_le_left,le_max_of_le_right]
  · filter_upwards [spread_reg u,spread_reg v] with x s t hx; exact (s hx).min (t hx)

-- 368:41-45 exercise SameIntegral | Equality almost everywhere suffices when both functions are properly integrable.
theorem exercise_6_1_5_a (h : Proper f a b) (_ : Proper g a b)
    (e : f =ᵐ[volume.restrict (Icc a b)] g) : (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le h.1.le,intervalIntegral.integral_of_le h.1.le]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self e)

-- 368:46-47 exercise NullChangesFail | Zero versus the bounded rational indicator.
theorem exercise_6_1_5_b : ∃ f g : ℝ → ℝ, Proper f 0 1 ∧ f =ᵐ[volume] g ∧ Bounded g 0 1 ∧ ¬ Proper g 0 1 := by
  refine ⟨fun _ => 0,_,corollary_6_1_1 zero_lt_one continuousOn_const,?_,example_6_1_1 zero_lt_one⟩
  filter_upwards [ae_iff.mpr (show volume {x | ¬ Irrational x} = 0 by simpa only [Irrational,not_not,Set.setOf_mem_eq] using p365_l31)]
    with x hx
  exact (if_pos hx).symm

-- 360:18-24 definition VectorIntegral | The mesh filter and tags are unchanged; replace the scalar product by real scalar action.
def p360_l18 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : ℝ → E) (a b : ℝ) (I : E) :=
  Tendsto (fun q : Tagged a b => ∑ i ∈ Finset.range q.p.n, dx q.p i • v (q.t i))
    (FineFilter a b) (𝓝 I)

-- 369:5-7 exercise VectorDisplacement | Recover the radius vector from initial position and integrable velocity on the time interval.
theorem exercise_6_1_6_a {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {r v : ℝ → E} (h : ∀ x ∈ uIcc 0 b, HasDerivAt r (v x) x)
    (u : IntervalIntegrable v volume 0 b) : r b = r 0 + ∫ t in (0:ℝ)..b, v t := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h u]; abel

-- 369:8-9 exercise CoordinateSums | Finite coordinate vectors use the product topology, equivalently the Euclidean topology.
theorem exercise_6_1_6_b {n : ℕ} (v : ℝ → Fin n → ℝ) (I : Fin n → ℝ) :
    p360_l18 v a b I ↔ ∀ j, HasRiemann (fun x => v x j) a b (I j) := by
  simp only [p360_l18,tendsto_pi_nhds,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    p354_l23]
  unfold definition_6_1_3
  simp only [mul_comm]

-- 369:12-12 exercise VectorNullTest | Apply the criterion simultaneously to finitely many coordinates. Boundedness is independent of the choice of equivalent norm.
theorem exercise_6_1_6_d {n : ℕ} (v : ℝ → Fin n → ℝ) (hab : a < b) :
    (∃ I, p360_l18 v a b I) ↔ (∃ C : ℝ, ∀ t ∈ Icc a b, ‖v t‖ ≤ C) ∧
      ∀ᵐ t ∂volume, t ∈ Ioc a b → ContinuousWithinAt v (Icc a b) t := by
  constructor
  · rintro ⟨I,h⟩
    have H (j) := (theorem_6_1 hab).mp
      (show Proper (fun x => v x j) a b from ⟨hab,I j,(exercise_6_1_6_b v I).mp h j⟩)
    choose C hC using fun j => (H j).1
    obtain ⟨K,u⟩ := (finite_range C).bddAbove
    refine ⟨⟨max 0 K,fun t ht => (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr
      fun j => by simpa only [Real.norm_eq_abs] using (hC j t ht).trans ((u (mem_range_self j)).trans (le_max_right _ _))⟩,?_⟩
    filter_upwards [ae_all_iff.mpr (fun j => (H j).2)] with t ht hx
    exact continuousWithinAt_pi.mpr fun j => ht j hx
  · rintro ⟨⟨C,hC⟩,H⟩
    have h (j) : Proper (fun x => v x j) a b := by
      apply (theorem_6_1 hab).mpr
      exact ⟨⟨C,fun x hx => by simpa using (norm_le_pi_norm (v x) j).trans (hC x hx)⟩,
        H.mono fun x hx h' => continuousWithinAt_pi.mp (hx h') j⟩
    choose I u using fun j => (h j).2
    exact ⟨I,(exercise_6_1_6_b v I).mpr u⟩
abbrev DarbouxIntegrals := @p367_l46
abbrev LowerBelowUpper := @exercise_6_1_1_c
abbrev OneSmallGap := @p368_l12
abbrev CantorIndicator := @exercise_6_1_2_b
abbrev TernaryNull := @exercise_6_1_2_a
abbrev MaxMinProper := @exercise_6_1_4
abbrev SameIntegral := @exercise_6_1_5_a
abbrev NullChangesFail := @exercise_6_1_5_b
abbrev VectorIntegral := @p360_l18
abbrev VectorDisplacement := @exercise_6_1_6_a
abbrev CoordinateSums := @exercise_6_1_6_b
abbrev SpikeSums := @exercise_6_1_3_a
abbrev VectorNullTest := @exercise_6_1_6_d
end
end Zorich.MathematicalAnalysis1.Chapter06
