import Bridger.RealAnalysisConstructive.Chapter03.SequenceOrder
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Bridger.RealAnalysisConstructive.Chapter03
noncomputable section
open Filter Real Set
open scoped Topology
variable {f g : ℝ → ℝ} {a b c x y : ℝ}

def definition_3_2_1 (f : ℝ → ℝ) (x : ℝ) :=
  ∀ e > 0, ∃ M : ℕ, ∀ z : ℝ, M < z → |f z-x| < e
def definition_3_2_2 (f : ℝ → ℝ) :=
  ∀ n : ℕ, 0 < n → ∃ M : ℕ, 0 < M ∧ ∀ z : ℝ, M < z → (n:ℝ) < f z
def p125_l38 (f : ℝ → ℝ) := definition_3_2_2 (fun z => -f z)
def p125_l39 (f : ℝ → ℝ) := fun z : ℝ => f (-z)

lemma finiteTop : definition_3_2_1 f x ↔ Tendsto f atTop (𝓝 x) := by
  rw [Metric.tendsto_nhds]
  simp only [Real.dist_eq]
  constructor
  · intro h e p; obtain ⟨M,k⟩ := h e p
    exact (eventually_gt_atTop (M:ℝ)).mono k
  · intro h e p; obtain ⟨r,k⟩ := eventually_atTop.mp (h e p)
    obtain ⟨M,t⟩ := exists_nat_gt r
    exact ⟨M,fun z u => k z (t.trans u).le⟩

lemma infiniteTop : definition_3_2_2 f ↔ Tendsto f atTop atTop := by
  constructor
  · intro h; apply tendsto_atTop.2
    intro r
    obtain ⟨n,l⟩ := exists_nat_gt r
    obtain ⟨M,_,k⟩ := h (n+1) (Nat.succ_pos _)
    filter_upwards [eventually_gt_atTop (M:ℝ)] with z t
    have u := k z t; push_cast at u; linarith
  · intro h n _
    obtain ⟨r,k⟩ := eventually_atTop.mp (h.eventually (eventually_gt_atTop (n:ℝ)))
    obtain ⟨M,t⟩ := exists_nat_gt r
    refine ⟨M+1,Nat.succ_pos _,fun z u => k z ?_⟩
    push_cast at u; linarith

theorem p125_l39_iff :
    (p125_l38 f ↔ Tendsto f atTop atBot) ∧
    (definition_3_2_1 (p125_l39 f) x ↔ Tendsto f atBot (𝓝 x)) ∧
    (definition_3_2_2 (p125_l39 f) ↔ Tendsto f atBot atTop) ∧
    (p125_l38 (p125_l39 f) ↔ Tendsto f atBot atBot) := by
  have neg (g : ℝ → ℝ) : p125_l38 g ↔ Tendsto g atTop atBot := by
    rw [p125_l38,infiniteTop]
    exact ⟨fun h => by simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp h,
      fun h => tendsto_neg_atBot_atTop.comp h⟩
  have flip (l : Filter ℝ) : Tendsto (p125_l39 f) atTop l ↔ Tendsto f atBot l :=
    ⟨fun h => by simpa [Function.comp_def,p125_l39] using h.comp tendsto_neg_atBot_atTop,
      fun h => h.comp tendsto_neg_atTop_atBot⟩
  rw [neg,finiteTop,infiniteTop,neg,flip,flip,flip]; simp

theorem example_3_2_3 : Tendsto (fun x : ℝ => x^3) atTop atTop ∧
    Tendsto (fun x : ℝ => x^(-3:ℤ)) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => x^3) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x p
    exact le_self_pow₀ p (by decide)
  exact ⟨h,by change Tendsto (fun x : ℝ => x^(-((3:ℕ):ℤ))) atTop (𝓝 0); simpa only [zpow_neg, zpow_natCast, Pi.inv_def] using h.inv_tendsto_atTop⟩

def definition_3_2_5 (f : ℝ → ℝ) (a x : ℝ) :=
  ∀ e > 0, ∃ d > 0, ∀ z, 0 < |z-a| → |z-a| < d → |f z-x| < e
abbrev At (f : ℝ → ℝ) (a x : ℝ) := Tendsto f (𝓝[≠] a) (𝓝 x)
theorem p126_l16 : definition_3_2_5 f a x ↔ At f a x := by
  rw [At,Metric.tendsto_nhdsWithin_nhds]
  simp only [definition_3_2_5,Real.dist_eq,mem_compl_iff,mem_singleton_iff,
    abs_pos,sub_ne_zero]

theorem remark_3_2_6 (h : At f a x) {r : ℝ} (p : 0 < r)
    (k : ∀ z, z ≠ a → |z-a| < r → f z = g z) : At g a x := by
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a p)]
    with z l t
  exact k z l (by simpa [Metric.mem_ball,Real.dist_eq] using t)

theorem example_3_2_7 : At (fun z => z^3) 2 8 := by
  apply p126_l16.mp
  intro e p
  refine ⟨min (e/19) 1,by positivity,fun z _ h => ?_⟩
  obtain ⟨l,t⟩ := lt_min_iff.mp h
  have u := abs_lt.mp t
  have v : |z^2+2*z+4| < 19 := by
    rw [abs_lt]; constructor <;> nlinarith [sq_nonneg (z+1)]
  rw [show z^3-8 = (z-2)*(z^2+2*z+4) by ring,abs_mul]
  nlinarith [abs_nonneg (z-2)]

theorem proposition_3_2_8 {l : Filter ℝ} (h : Tendsto f l (𝓝 x)) (k : Tendsto g l (𝓝 y)) :
    Tendsto (fun z => f z+g z) l (𝓝 (x+y)) ∧ Tendsto (fun z => f z-g z) l (𝓝 (x-y)) ∧
    Tendsto (fun z => f z*g z) l (𝓝 (x*y)) ∧
    (y ≠ 0 → Tendsto (fun z => f z/g z) l (𝓝 (x/y))) :=
  ⟨h.add k,h.sub k,h.mul k,h.div k⟩

theorem proposition_3_2_9 (u : c ∈ Ioo a b) (t : ∀ z ∈ Ioo a b, f z ≤ g z)
    (h : At f c x) (k : At g c y) : x ≤ y :=
  le_of_tendsto_of_tendsto h k
    (Filter.Eventually.mono (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds u.1 u.2) : ∀ᶠ z in 𝓝[≠] c, z ∈ Ioo a b) (fun z hz => t z hz))

theorem proposition_3_2_10 (p : 0 < a) :
    At (fun z => a^z) 0 1 ∧ Tendsto (fun z : ℝ => a^(1/z)) atTop (𝓝 1) := by
  have t : Tendsto (fun z : ℝ => a^z) (𝓝 0) (𝓝 1) := by
    simpa using (Real.continuous_const_rpow p.ne').tendsto 0
  exact ⟨t.mono_left nhdsWithin_le_nhds,by
    simpa [Function.comp_def,one_div] using t.comp (tendsto_inv_atTop_zero (𝕜 := ℝ))⟩

theorem exercise_3_2_1_a (p : 0 < a) : At (fun z => z^3) a (a^3) :=
  ((continuous_id.pow 3).tendsto a).mono_left nhdsWithin_le_nhds
theorem exercise_3_2_1_b (p : 0 < a) : At (fun z => z^(-2:ℤ)) a (a^(-2:ℤ)) := by
  exact (continuousAt_zpow₀ a (-2) (.inl p.ne')).continuousWithinAt
theorem exercise_3_2_1_d (p : 0 < a) (t : ℝ) : At (fun z => z^t) a (a^t) :=
  (tendsto_id.rpow_const (.inl p.ne')).mono_left nhdsWithin_le_nhds
theorem exercise_3_2_1_c (p : 0 < a) : At (fun z => z^(1/2:ℝ)) a (a^(1/2:ℝ)) :=
  exercise_3_2_1_d p _

theorem exercise_3_2_2 (p : 1 < a) :
    Tendsto (fun x : ℝ => a^(-x)) atTop (𝓝 0) ∧ Tendsto (logb a) atTop atTop :=
  ⟨by simpa [Real.rpow_neg (zero_le_one.trans p.le),Pi.inv_def] using
    (tendsto_rpow_atTop_of_base_gt_one a p).inv_tendsto_atTop,tendsto_logb_atTop p⟩

theorem exercise_3_2_3_counterexample : (2:ℝ)-4 ≠ 0 ∧ ((2:ℝ)^2-4)/(2-4) = 0 := by norm_num
theorem exercise_3_2_3_corrected : At (fun z => (z^2-4)/(z-4)) 2 0 := by
  have t : ContinuousAt (fun z : ℝ => (z^2-4)/(z-4)) 2 := by fun_prop (disch := norm_num)
  simpa only [At, Function.comp_def, exercise_3_2_3_counterexample.2] using (t.continuousWithinAt (s := {(2:ℝ)}ᶜ)).tendsto
theorem p128_l25 : At (fun z => (z^2-4)/(z-2)) 2 4 := by
  have h : At (fun z => z+2) 2 4 := by
    have k : ContinuousAt (fun z : ℝ => z+2) 2 := by fun_prop
    have t := (k.continuousWithinAt (s := {(2:ℝ)}ᶜ)).tendsto
    norm_num [At] at t ⊢; exact t
  apply remark_3_2_6 h one_pos
  intro z t _
  field_simp [sub_ne_zero.mpr t]; ring

def periodicSample (z : ℝ) := cos (z*(2*π))
theorem exercise_3_2_4 : (∀ n : ℕ, periodicSample n = 1 ∧ periodicSample (n+1/2) = -1) ∧
    Lim (fun n => periodicSample n) 1 ∧ ¬ ∃ L, Tendsto periodicSample atTop (𝓝 L) := by
  have v (n : ℕ) : periodicSample n = 1 ∧ periodicSample (n+1/2) = -1 := by
    unfold periodicSample
    rw [show ((n:ℝ)+1/2)*(2*π) = π+n*(2*π) by ring,cos_add_nat_mul_two_pi,cos_pi]
    simpa using cos_add_nat_mul_two_pi 0 n
  have h : Lim (fun n => periodicSample n) 1 := tendsto_const_nhds.congr fun n => (v n).1.symm
  refine ⟨v,h,?_⟩
  rintro ⟨L,k⟩
  have u : Lim (fun n => periodicSample (n+1/2)) (-1) :=
    tendsto_const_nhds.congr fun n => (v n).2.symm
  have s : Tendsto (fun n : ℕ => (n:ℝ)+1/2) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop
  linarith [tendsto_nhds_unique h (k.comp tendsto_natCast_atTop_atTop),
    tendsto_nhds_unique u (k.comp s)]
abbrev remark_3_2_4 := exercise_3_2_4

theorem exercise_3_2_7 {l : Filter ℝ} (h : Tendsto f l atTop) (k : Tendsto g l atTop) :
    Tendsto (fun z => -f z) l atBot ∧ Tendsto (fun z => f z+g z) l atTop ∧
    Tendsto (fun z => f z-(-g z)) l atTop ∧ Tendsto (fun z => f z*g z) l atTop ∧
    Tendsto (fun z => f z*(-g z)) l atBot ∧
    (∀ u : ℝ → ℝ, ∀ t, Tendsto u l (𝓝 t) →
      Tendsto (fun z => u z/g z) l (𝓝 0) ∧ Tendsto (fun z => f z+u z) l atTop ∧
      (0 < t → Tendsto (fun z => u z*f z) l atTop)) := by
  refine ⟨tendsto_neg_atTop_atBot.comp h,h.atTop_add_atTop k,
    by simpa using h.atTop_add_atTop k,h.atTop_mul_atTop₀ k,?_,?_⟩
  · simpa [Function.comp_def] using tendsto_neg_atTop_atBot.comp (h.atTop_mul_atTop₀ k)
  · intro u t v
    exact ⟨by simpa [div_eq_mul_inv] using v.mul k.inv_tendsto_atTop,
      h.atTop_add v,fun p => v.pos_mul_atTop p h⟩

theorem p129_l11 : Tendsto (fun z : ℝ => z-z) atTop (𝓝 0) ∧
    Tendsto (fun z : ℝ => 2*z-z) atTop atTop ∧
    Tendsto (fun z : ℝ => z/z) atTop (𝓝 1) ∧
    Tendsto (fun z : ℝ => z^2/z) atTop atTop := by
  refine ⟨by simp, tendsto_id.congr (fun z => by simp; ring),?_,?_⟩
  · exact tendsto_const_nhds.congr' ((eventually_gt_atTop (0:ℝ)).mono fun z p =>
      (div_self p.ne').symm)
  · exact tendsto_id.congr' ((eventually_gt_atTop (0:ℝ)).mono fun z p => by
      change z = z^2/z; field_simp)

theorem exercise_3_2_8 (p : |x| < 1) : Lim (fun n => x^n) 0 :=
  tendsto_pow_atTop_nhds_zero_of_abs_lt_one p
theorem exercise_3_2_9_c (p : 0 < b) : At (fun z => b^z) 0 1 := (proposition_3_2_10 p).1
theorem exercise_3_2_9_d : At (fun z => log (1+z)) 0 0 := by
  have h : ContinuousAt (fun z : ℝ => log (1+z)) 0 := by fun_prop (disch := norm_num)
  simpa [At,ContinuousWithinAt] using h.continuousWithinAt (s := {(0:ℝ)}ᶜ)

abbrev FiniteAtInfinity := @definition_3_2_1
abbrev EscapeUp := @definition_3_2_2
abbrev EscapeDown := @p125_l38
abbrev ReverseInput := @p125_l39
abbrev ReflectedLimits := @p125_l39_iff
abbrev CubicEscape := @example_3_2_3
abbrev SamplingFailure := @remark_3_2_4
abbrev PuncturedLimit := @definition_3_2_5
abbrev IgnoreCentralValue := @remark_3_2_6
abbrev InputOutputDiagram := @p126_l16
abbrev CubeAtTwo := @example_3_2_7
abbrev FunctionAlgebra := @proposition_3_2_8
abbrev LocalOrder := @proposition_3_2_9
abbrev PowerNearZero := @proposition_3_2_10
abbrev ContinuousCube := @exercise_3_2_1_a
abbrev ContinuousInverseSquare := @exercise_3_2_1_b
abbrev ContinuousHalfPower := @exercise_3_2_1_c
abbrev FixedPower := @exercise_3_2_1_d
abbrev InversePowerLog := @exercise_3_2_2
abbrev DefinedAtTwo := @exercise_3_2_3_counterexample
abbrev QuotientAtTwo := @exercise_3_2_3_corrected
abbrev RemovableQuotient := @p128_l25
abbrev IntegerWave := @exercise_3_2_4
abbrev InfiniteAlgebra := @exercise_3_2_7
abbrev IndeterminateForms := @p129_l11
abbrev DecayingPowers := @exercise_3_2_8
abbrev PositiveBaseAtZero := @exercise_3_2_9_c
abbrev LogAtOne := @exercise_3_2_9_d

end
end Bridger.RealAnalysisConstructive.Chapter03
