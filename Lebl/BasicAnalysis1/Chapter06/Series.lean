import Lebl.BasicAnalysis1.Chapter06.Derivatives
import Lebl.BasicAnalysis1.Chapter02.PowerExercises
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter06
open Set Filter Chapter02 Chapter04 Chapter05
open scoped Topology
variable {u v : Sequence} {a x r ρ : ℝ}

def poly (u : Sequence) (a : ℝ) (n : ℕ) (x : ℝ) := prefixSum (Power u (x-a)) n
def value (u : Sequence) (a x : ℝ) := ∑' k, Power u (x-a) k
def dc (u : Sequence) (k : ℕ) := idx k * u (k+1)
def ic (u : Sequence) : Sequence
  | 0 => 0
  | k+1 => u k/idx k

theorem innerOfConv {z : ℝ} (h : seriesConv (Power u z)) : inside u |z| := by
  rcases classifyPower u with i|⟨r,i⟩
  · exact fun x _ => i x
  exact fun x hx => i.2.1 _ (hx.trans_le (not_lt.mp fun e => i.2.2 z e h))

theorem p240_l142 (h : inside u ρ) (hx : |x-a| < ρ) :
    absolute (Power u (x-a)) ∧ OrderedSum (Power u (x-a)) (value u a x) :=
  ⟨h _ hx,(absoluteBridge.mp (h _ hx)).hasSum.tendsto_sum_nat⟩
abbrev AbsoluteInteriorValue := @p240_l142

theorem p241_l03 (h : inside u ρ) (i : 0 ≤ r) (j : r < ρ) :
    Summable (fun n => |u n| * r^n) ∧ ∀ n, ∀ x ∈ Icc (a-r) (a+r),
      ‖Power u (x-a) n‖ ≤ |u n| * r^n := by
  constructor
  · simpa only [Power,p106_l65,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg i] using
      (absoluteBridge.mp (h r (by rwa [abs_of_nonneg i]))).norm
  intro n x hx
  rw [Real.norm_eq_abs,Power,p106_l65,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _)
    (abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩) n) (abs_nonneg _)
abbrev InteriorPowerMajorant := @p241_l03

theorem p241_l63 (u : Sequence) (a : ℝ) (n : ℕ) : Continuous (poly u a n) := by
  unfold poly prefixSum Power p106_l65
  fun_prop
abbrev PowerPrefixContinuous := p241_l63
abbrev polyCont := p241_l63

theorem core (h : inside u ρ) (i : 0 ≤ r) (j : r < ρ) (a : ℝ) :
    UC (poly u a) (value u a) (Icc (a-r) (a+r)) := by
  obtain ⟨m,w⟩ := p241_l03 (a := a) h i j
  exact tendstoUniformlyOn_tsum_nat (f := fun n x => Power u (x-a) n) m w

theorem proposition_6_2_11 (h : inside u ρ) (a : ℝ) :
    (∀ r, 0 < r → r < ρ → UC (fun n => poly u a (n+1)) (value u a) (Icc (a-r) (a+r))) ∧
    ContinuousOn (value u a) (Ioo (a-ρ) (a+ρ)) := by
  refine ⟨fun r i j => shiftUniform (core h i.le j a),fun x hx => ?_⟩
  have i : |x-a| < ρ := abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  obtain ⟨r,l,j⟩ := exists_between i
  obtain ⟨p,q⟩ := abs_lt.mp l
  have c := theorem_6_2_2 (fun n => (polyCont u a n).continuousOn)
    (core h ((abs_nonneg _).trans l.le) j a)
  have k : x ∈ Ioo (a-r) (a+r) := ⟨by linarith,by linarith⟩
  exact ((c x (Ioo_subset_Icc_self k)).continuousAt (Icc_mem_nhds k.1 k.2)).continuousWithinAt
abbrev UniformPowerSeries := @proposition_6_2_11

theorem p240_l150 (h : entire (Power u)) (a : ℝ) :
    Continuous (value u a) ∧ ∀ r, 0 ≤ r → UC (poly u a) (value u a) (Icc (a-r) (a+r)) := by
  refine ⟨continuous_iff_continuousAt.mpr (fun x => ?_),fun r hr =>
    core (ρ := r+1) (fun z _ => h z) hr (lt_add_one _) a⟩
  have k : x ∈ Ioo (a-(|x-a|+1)) (a+(|x-a|+1)) :=
    ⟨by linarith [neg_le_abs (x-a)],by linarith [le_abs_self (x-a)]⟩
  exact ((proposition_6_2_11 (ρ := |x-a|+1) (fun z _ => h z) a).2 x k).continuousAt
    (isOpen_Ioo.mem_nhds k)
abbrev EntirePowerSeries := @p240_l150

theorem p241_l61 (h : inside u ρ) (i : 0 ≤ r) (j : r < ρ) (a : ℝ) :
    definition_6_1_12 (poly u a) (Icc (a-r) (a+r)) :=
  (proposition_6_1_13 (fun n => boundRI (lemma_5_2_7 (by linarith)
    (polyCont u a n).continuousOn))).mpr ⟨_,core h i j a⟩
abbrev PowerPolynomialsCauchy := @p241_l61

theorem p242_l18 (h : NontrivialPower u) :
    rootRate u ≠ ⊤ ∧ (rootRate u = 0 → entire (Power u)) ∧
      (∀ R : ℝ, 0 < R → rootRate u = R → Radius (Power u) (1/R)) :=
  ⟨fun e => (p107_l50 u).2.mp ((proposition_2_6_11 u).1 e) h,(proposition_2_6_11 u).2⟩
abbrev FiniteGrowthRate := @p242_l18

theorem p242_l19 {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, idx n ^ reciprocal n < 1+ε :=
  example_2_2_14.eventually (gt_mem_nhds (lt_add_of_pos_right _ p))
abbrev EventualSelfRootBound := @p242_l19

theorem p242_l29 (u : Sequence) :
    rootRate (fun n => n*u n) = rootRate u := (exercise_2_6_10_b u).1
abbrev RootRateWithIndexWeight := p242_l29

theorem weightTail (u : Sequence) (z : ℝ) :
    Tail (Power (fun n => n*u n) z) 1 = fun k => z*Power (dc u) z k := by
  ext k
  simp only [Tail,definition_2_1_14,Power,p106_l65,dc,idx,Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem p242_l30 (u : Sequence) :
    (∀ ρ, Radius (Power u) ρ → Radius (Power (dc u)) ρ) ∧
      (entire (Power u) → entire (Power (dc u))) := by
  have inner (z : ℝ) (h : absolute (Power (fun n => n*u n) z)) : absolute (Power (dc u) z) := by
    by_cases hz : z = 0
    · subst z; exact (p106_l73 _).1
    have t : Summable (Tail (Power (fun n => n*u n) z) 1) :=
      (summable_nat_add_iff 1).mpr (absoluteBridge.mp h)
    rw [weightTail] at t
    exact absoluteBridge.mpr (by simpa [← mul_assoc,hz] using t.mul_left z⁻¹)
  refine ⟨fun r h => ?_,fun h z => inner z ((exercise_2_6_10_b u).2.2 h z)⟩
  have w := (exercise_2_6_10_b u).2.1 r h
  refine ⟨h.1,fun z hz => inner z (w.2.1 _ hz),fun z hz k => w.2.2 _ hz ?_⟩
  rw [proposition_2_5_6 1,weightTail]
  obtain ⟨v,t⟩ := k
  exact ⟨_,scaleOrdered z t⟩
abbrev DerivativeRadius := p242_l30

theorem dcInside (h : inside u ρ) : inside (dc u) ρ := by
  rcases classifyPower u with e|⟨r,e⟩
  · exact fun z _ => (p242_l30 u).2 e z
  have j : ρ ≤ r := by
    by_contra! k
    obtain ⟨z,l,v⟩ := exists_between k
    have w := abs_of_pos (e.1.trans_lt l)
    exact e.2.2 z (by rwa [w]) (proposition_2_5_15 (h z (by rwa [w])))
  exact fun z hz => ((p242_l30 u).1 _ e).2.1 z (hz.trans_le j)

theorem p242_l34 (u : Sequence) (a : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (poly u a (n+1)) (poly (dc u) a n x) x := by
  induction n with
  | zero =>
    unfold poly
    simpa [prefixSum,Power,p106_l65] using hasDerivAt_const x (u 0)
  | succ n ih =>
    have d : HasDerivAt (fun y => u (n+1)*(y-a)^(n+1)) (dc u n*(x-a)^n) x := by
      convert! (((hasDerivAt_id' x).sub_const a).fun_pow (n+1)).const_mul (u (n+1)) using 1
      simp [dc,idx]; ring
    have e (v : Sequence) (m : ℕ) (y : ℝ) : poly v a (m+1) y = poly v a m y+v m*(y-a)^m :=
      remark_2_5_3 _ _
    rw [show poly u a (n+1+1) = fun y => poly u a (n+1) y+u (n+1)*(y-a)^(n+1)
      from funext (e u (n+1)),e (dc u) n x]
    exact ih.add d
abbrev DerivativeOfPowerPrefix := p242_l34

theorem corollary_6_2_13 (h : inside u ρ) (hx : |x-a| < ρ) :
    HasDerivAt (value u a) (value (dc u) a x) x ∧
    OrderedSum (Power (dc u) (x-a)) (value (dc u) a x) := by
  obtain ⟨r,i,j⟩ := exists_between hx
  have k := (abs_nonneg _).trans i.le
  have m : x ∈ Ioo (a-r) (a+r) := by
    obtain ⟨l,v⟩ := abs_lt.mp i
    exact ⟨by linarith,by linarith⟩
  have w := passDeriv ordConnected_Icc
    (F := fun n => poly u a (n+1)) (fun n y _ => (p242_l34 u a n y).hasDerivWithinAt)
    (core (dcInside h) k j a) (proposition_6_1_7 (shiftUniform (core h k j a)))
  exact ⟨(w x (Ioo_subset_Icc_self m)).hasDerivAt (Icc_mem_nhds m.1 m.2),
    (p240_l142 (dcInside h) hx).2⟩
abbrev DifferentiatePowerSeries := @corollary_6_2_13

theorem p240_l144 (h : inside u ρ) (a : ℝ) (n : ℕ) :
    inside (dc^[n] u) ρ ∧ ∀ r, 0 < r → r < ρ →
      UC (poly (dc^[n] u) a) (value (dc^[n] u) a) (Icc (a-r) (a+r)) := by
  have k : inside (dc^[n] u) ρ := by
    induction n with
    | zero => exact h
    | succ n ih => rw [Function.iterate_succ_apply']; exact dcInside ih
  exact ⟨k,fun _ i j => core k i.le j a⟩
abbrev UniformAllDerivativeSeries := @p240_l144

theorem p241_l69 (h : inside u ρ) (a : ℝ) (n : ℕ) :
    EqOn (iteratedDeriv n (value u a)) (value (dc^[n] u) a) (Ioo (a-ρ) (a+ρ)) ∧
    ∀ x ∈ Ioo (a-ρ) (a+ρ), DifferentiableAt ℝ (iteratedDeriv n (value u a)) x := by
  have w (k : ℕ) (x : ℝ) (hx : x ∈ Ioo (a-ρ) (a+ρ)) :=
    (corollary_6_2_13 (p240_l144 h a k).1 (x := x) (a := a)
      (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).1
  have q : EqOn (iteratedDeriv n (value u a)) (value (dc^[n] u) a) (Ioo (a-ρ) (a+ρ)) := by
    induction n with
    | zero => simp; exact fun _ _ => rfl
    | succ n ih =>
      rw [iteratedDeriv_succ,Function.iterate_succ_apply']
      intro x hx
      have e : iteratedDeriv n (value u a) =ᶠ[𝓝 x] value (dc^[n] u) a :=
        (isOpen_Ioo.eventually_mem hx).mono fun _ i => ih i
      exact e.deriv_eq.trans (w n x hx).deriv
  exact ⟨q,fun x hx => ((w n x hx).congr_of_eventuallyEq
    ((isOpen_Ioo.eventually_mem hx).mono fun _ i => q i)).differentiableAt⟩
abbrev PowerSeriesSmoothInside := @p241_l69

theorem dcIc (u : Sequence) : dc (ic u) = u := by
  ext n
  simp [dc,ic,mul_div_cancel₀ _ (idxPos n).ne']

theorem p241_l88 (u : Sequence) (a x : ℝ) (n : ℕ) :
    area (poly u a n) a x = prefixSum (fun k => u k/idx k*(x-a)^(k+1)) n := by
  have d (t : ℝ) : HasDerivAt (poly (ic u) a (n+1)) (poly u a n t) t := by
    simpa only [dcIc] using p242_l34 (ic u) a n t
  rw [everywhere (polyCont u a n) d]
  simp [poly,prefixSum,Finset.sum_range_succ',Power,p106_l65,ic]
abbrev IntegratePowerPrefix := p241_l88
theorem icInside (h : inside u ρ) : inside (ic u) ρ := by
  intro z hz
  refine absoluteBridge.mpr ((summable_nat_add_iff 1).mp ?_)
  have m := (absoluteBridge.mp (h z hz)).norm.mul_left |z|
  refine Summable.of_norm_bounded m fun n => ?_
  simp only [Power,p106_l65,ic,Real.norm_eq_abs,abs_mul,abs_div,abs_of_pos (idxPos _),
    abs_pow,pow_succ]
  have l : |u n| / idx n ≤ |u n| :=
    div_le_self (abs_nonneg _) (show 1 ≤ idx n by simp [idx])
  calc
    _ ≤ |u n| * (|z|^n*|z|) := mul_le_mul_of_nonneg_right l (by positivity)
    _ = _ := by ring

theorem exercise_6_2_19 (u : Sequence) :
    (∀ ρ, Radius (Power u) ρ → Radius (Power (ic u)) ρ) ∧
    (entire (Power u) → entire (Power (ic u))) := by
  refine ⟨fun r h => ⟨h.1,icInside h.2.1,fun z hz w => ?_⟩,
    fun h z => icInside (ρ := |z|+1) (fun y _ => h y) z (lt_add_one _)⟩
  have k := dcInside (innerOfConv w)
  rw [dcIc] at k
  obtain ⟨y,i,j⟩ := exists_between hz
  have l := abs_of_pos (h.1.trans_lt i)
  exact h.2.2 y (by rwa [l]) (proposition_2_5_15 (k _ (by rwa [l])))
abbrev PrimitiveRadius := exercise_6_2_19

theorem centerValue (u : Sequence) (a : ℝ) : value u a a = u 0 := by
  rw [value,sub_self]
  exact tendsto_nhds_unique (absoluteBridge.mp (p106_l73 u).1).hasSum.tendsto_sum_nat
    (p106_l73 u).2

theorem corollary_6_2_12 (h : inside u ρ) (hx : |x-a| < ρ) :
    inside (ic u) ρ ∧ RI (value u a) (min a x) (max a x) ∧
    OrderedSum (fun k => u k/idx k*(x-a)^(k+1)) (area (value u a) a x) := by
  obtain ⟨r,l,j⟩ := exists_between hx
  have p := (abs_nonneg _).trans_lt l
  have i : a ∈ Icc (a-r) (a+r) := ⟨by linarith,by linarith⟩
  have k : x ∈ Icc (a-r) (a+r) := by
    obtain ⟨w,z⟩ := abs_lt.mp l; exact ⟨by linarith,by linarith⟩
  have s := Icc_subset_Icc (le_min i.1 k.1) (max_le i.2 k.2)
  have t := core h p.le j a
  have c := theorem_6_2_2 (fun n => (polyCont u a n).continuousOn) t
  have w := p240_l15 ordConnected_Icc t (fun n => (polyCont u a n).continuousOn) i k
  exact ⟨icInside h,lemma_5_2_7 ((min_le_left ..).trans (le_max_left ..)) (c.mono s),
    w.congr' (Eventually.of_forall (p241_l88 u a x))⟩
abbrev IntegratePowerSeries := @corollary_6_2_12

def expCoeff (k : ℕ) := (1:ℝ)/k.factorial
theorem expFixed : dc expCoeff = expCoeff := by
  ext k
  simp only [dc,expCoeff,idx,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  field_simp

theorem example_6_2_14 (x : ℝ) : absolute (expTerm x) ∧ OrderedSum (expTerm x) (Real.exp x) ∧
    Real.exp 0 = 1 ∧ HasDerivAt Real.exp (Real.exp x) x := by
  have eq (z) : Power expCoeff z = expTerm z := by
    ext k
    simp [Power,p106_l65,expCoeff,expTerm,div_eq_mul_inv,mul_comm]
  have h : entire (Power expCoeff) := by
    intro z; rw [eq]; exact (example_2_6_7 z).1
  have w : value expCoeff 0 = Real.exp := by
    ext z
    rw [value,sub_zero,eq]
    exact tendsto_nhds_unique (absoluteBridge.mp (example_2_6_7 z).1).hasSum.tendsto_sum_nat
      (example_2_6_7 z).2
  have d := (corollary_6_2_13 (u := expCoeff) (ρ := |x|+1) (a := 0) (x := x)
    (fun z _ => h z) (by simpa using lt_add_one |x|)).1
  rw [expFixed,w] at d
  exact ⟨(example_2_6_7 x).1,(example_2_6_7 x).2,Real.exp_zero,d⟩
abbrev ExponentialSolution := example_6_2_14

theorem example_6_2_15 (hx : x ∈ Ioo (-1:ℝ) 1) :
    OrderedSum (fun k => idx k*x^k) (1/(1-x)^2) ∧
    OrderedSum (fun k => idx k*x^(k+1)) (x/(1-x)^2) := by
  have h : ‖x‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_lt.mpr hx
  have t := hasSum_coe_mul_geometric_of_norm_lt_one h
  have s : OrderedSum (fun k => idx k*x^k) (1/(1-x)^2) := by
    have w := addOrdered t.tendsto_sum_nat (proposition_2_5_5 hx.1 hx.2)
    have v : x/(1-x)^2+1/(1-x) = 1/(1-x)^2 := by
      field_simp [(sub_pos.mpr hx.2).ne']; ring
    rw [v] at w
    simpa [idx,add_mul] using w
  refine ⟨s,?_⟩
  convert scaleOrdered x s using 1
  · ext k; rw [pow_succ]; ring
  · ring
abbrev WeightedGeometricValue := @example_6_2_15

theorem vanishingCoefficients (h : inside u ρ) (p : 0 < ρ)
    (z : ∀ k, iteratedDeriv k (value u a) a = 0) (n : ℕ) : u n = 0 := by
  induction n generalizing u with
  | zero => simpa [centerValue] using z 0
  | succ n ih =>
    have e : deriv (value u a) =ᶠ[𝓝 a] value (dc u) a := by
      filter_upwards [Metric.ball_mem_nhds a p] with x hx
      exact (corollary_6_2_13 h (x := x) (a := a)
        (by rwa [Metric.mem_ball,Real.dist_eq] at hx)).1.deriv
    have t : ∀ k, iteratedDeriv k (value (dc u) a) a = 0 := by
      intro k
      rw [← e.iteratedDeriv_eq k,← iteratedDeriv_succ']
      exact z _
    exact (mul_eq_zero.mp (show idx n*u (n+1) = 0 from ih (dcInside h) t)).resolve_left
      (idxPos n).ne'

theorem exercise_6_2_20_a (p : 0 < ρ) (h : ∀ x ∈ Ioo (a-ρ) (a+ρ), seriesConv (Power u (x-a)))
    (z : ∀ k, iteratedDeriv k (value u a) a = 0) :
    (∀ k, u k = 0) ∧ ∀ x ∈ Ioo (a-ρ) (a+ρ), value u a x = 0 := by
  have t : inside u ρ := by
    intro x hx
    obtain ⟨r,i,j⟩ := exists_between hx
    have k := (abs_nonneg _).trans_lt i
    have l := h (a+r) ⟨by linarith,by linarith⟩
    rw [add_sub_cancel_left] at l
    exact innerOfConv l _ (by rwa [abs_of_pos k])
  have g := vanishingCoefficients t p z
  exact ⟨g,fun _ _ => by simp [value,Power,p106_l65,g]⟩
abbrev FlatPowerSeries := @exercise_6_2_20_a

theorem exercise_6_2_20_b (p : 0 < ρ) (h : ∀ x ∈ Ioo (a-ρ) (a+ρ), seriesConv (Power u (x-a)))
    (z : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ioo (a-ε) (a+ε), value u a x = 0) :
    ∀ x ∈ Ioo (a-ρ) (a+ρ), value u a x = 0 := by
  obtain ⟨ε,i,j⟩ := z
  have e : value u a =ᶠ[𝓝 a] fun _ => 0 := (eventually_mem_set.mpr (Ioo_mem_nhds
    (show a-ε < a by linarith) (show a < a+ε by linarith))).mono j
  apply (exercise_6_2_20_a p h ?_).2
  intro k
  simp [e.iteratedDeriv_eq k,iteratedDeriv_const]
abbrev IdentityOnConvergenceInterval := @exercise_6_2_20_b

end Lebl.BasicAnalysis1.Chapter06
