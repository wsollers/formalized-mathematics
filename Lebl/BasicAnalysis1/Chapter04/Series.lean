import Lebl.BasicAnalysis1.Chapter02.Series
import Lebl.BasicAnalysis1.Chapter04.Peano
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecificLimits.Normed

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter04
open Set Filter Real Chapter03
open scoped Topology

def p173_l33 (f : ℝ → ℝ) (I : Set ℝ) := ∀ n, TimesDifferentiable n f I
abbrev InfinitelyDifferentiable := p173_l33

def p173_l34 (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) (k : ℕ) :=
  iteratedDerivWithin k f I c / k.factorial * (x-c)^k
abbrev TaylorSeriesTerm := p173_l34

theorem p173_l35 (f : ℝ → ℝ) (I : Set ℝ) (c x : ℝ) (n : ℕ) :
    Chapter02.prefixSum (TaylorSeriesTerm f I c x) (n+1) = taylorWithinEval f n I c x :=
  (definition_4_3_1 f n I c x).symm
abbrev TaylorPrefixesArePolynomials := p173_l35

def p173_l42 (f : ℝ → ℝ) (I : Set ℝ) :=
  InfinitelyDifferentiable f I ∧ ∀ c ∈ I, ∃ r > 0, Ioo (c-r) (c+r) ⊆ I ∧
    ∀ x ∈ Ioo (c-r) (c+r), Chapter02.OrderedSum (TaylorSeriesTerm f I c x) (f x)
abbrev LocallyEqualToTaylorSeries := p173_l42

theorem p171_l46 (n : ℕ) :
    iteratedDeriv (2*n) sin 0 = 0 ∧ iteratedDeriv (2*n+1) sin 0 = (-1:ℝ)^n ∧
    taylorWithinEval sin (2*n) univ 0 = taylorWithinEval sin (2*n+1) univ 0 -
      (fun x => (-1:ℝ)^n / (2*n+1).factorial * x^(2*n+1)) := by
  have u : iteratedDeriv (2*n+1) sin 0 = (-1:ℝ)^n := by
    rw [iteratedDeriv_odd_sin]; simp
  refine ⟨by rw [iteratedDeriv_even_sin]; simp,u,?_⟩
  funext x
  rw [Pi.sub_apply,taylorStep sin (2*n)]
  simp only [iteratedDerivWithin_univ,u,sub_zero,smul_eq_mul]
  ring
abbrev SineAlternatingOddTerms := p171_l46

theorem p173_l11 (n : ℕ) (x : ℝ) :
    |Remainder sin n univ 0 x| ≤ |x|^(n+1)/(n+1).factorial := by
  by_cases z : x = 0
  · simp [z,Remainder,p172_l19]
  have d (k) : DifferentiableOn ℝ (iteratedDerivWithin k sin univ) univ := by
    rw [iteratedDerivWithin_univ]
    exact (differentiable_iteratedDeriv_sin k).differentiableOn
  obtain ⟨y,_,e⟩ := lagrange (n := n) (f := sin) ordConnected_univ (fun k _ => d k)
    (d n).continuousOn ((d n).mono interior_subset) (mem_univ 0)
    (show x ∈ univ \ {0} from ⟨mem_univ _,z⟩)
  rw [sub_zero,iteratedDerivWithin_univ,div_eq_iff (pow_ne_zero _ z)] at e
  rw [e,abs_mul,abs_div,abs_of_pos (show 0 < ((n+1).factorial:ℝ) by positivity),
    abs_pow,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_left (by positivity) (abs_iteratedDeriv_sin_le_one _ _)) (by positivity)
abbrev SineFactorialErrorBound := p173_l11

def geomRatio (x : ℝ) := x/(1-x)

theorem geomError (n : ℕ) (x : ℝ) (h : x < 1) :
    geomRatio x - (∑ i ∈ Finset.range n, x^(i+1)) = x^(n+1)/(1-x) := by
  unfold geomRatio
  simp_rw [pow_succ,← Finset.sum_mul]
  have ne := sub_ne_zero.mpr h.ne'
  field_simp
  nlinarith [congrArg (fun y => y*x) (geom_sum_mul_neg x n)]

theorem p173_l15 (n : ℕ) (x : ℝ) :
    taylorWithinEval geomRatio n (Iio 1) 0 x = ∑ i ∈ Finset.range n, x^(i+1) := by
  induction n generalizing x with
  | zero => simp [geomRatio]
  | succ n ih =>
    have s : ContDiffOn ℝ (n+1 : ℕ) geomRatio (Iio 1) :=
      contDiffOn_id.div (contDiffOn_const.sub contDiffOn_id)
        (fun _ h => sub_ne_zero.mpr (ne_of_gt h))
    have q := coefficientLimit (n := n) (f := geomRatio) ordConnected_Iio
      (show (0:ℝ) ∈ Iio 1 from mem_Iio.mpr zero_lt_one)
      ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv isOpen_Iio.uniqueDiffOn).mp s).2
    have l : Limit (Iio 1) (fun y : ℝ => 1/(1-y)) 0 1 := by
      have u : ContinuousAt (fun y : ℝ => 1/(1-y)) 0 :=
        continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by norm_num)
      simpa using (punctContinuous.mp (u.continuousWithinAt (s := Iio 1)))
    have c := clusterMono (Ioo_subset_Iio_self (a := (0:ℝ)))
      (clusterIoo zero_lt_one (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩))
    have e := proposition_3_1_4 c q (M := 1) (l.congr' (by
      filter_upwards [self_mem_nhdsWithin] with y m
      have ne : y ≠ 0 := m.2
      have hy : y < 1 := m.1
      have v := sub_ne_zero.mpr hy.ne'
      rw [Remainder,p172_l19,ih,geomError _ _ hy,sub_zero]
      field_simp))
    rw [taylorStep,ih,e,one_mul,sub_zero,Finset.sum_range_succ]
abbrev RationalTaylorGeometricPrefixes := p173_l15

theorem p173_l19 (x : ℝ) (h : x < 1) :
    (∀ n, Remainder geomRatio n (Iio 1) 0 x = x^(n+1)/(1-x)) ∧
    (-1 < x → Tendsto (fun n => taylorWithinEval geomRatio n (Iio 1) 0 x) atTop (𝓝 (geomRatio x))) ∧
    (x < -1 → StrictMono (fun n => |Remainder geomRatio n (Iio 1) 0 x|)) := by
  have e (n) : Remainder geomRatio n (Iio 1) 0 x = x^(n+1)/(1-x) := by
    rw [Remainder,p172_l19,p173_l15,geomError _ _ h]
  refine ⟨e,fun l => ?_,fun l => ?_⟩
  · have u := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (abs_lt.mpr ⟨l,h⟩)).comp
      (tendsto_add_atTop_nat 1)
    have t := (tendsto_const_nhds (x := geomRatio x)).sub (u.div_const (1-x))
    rw [zero_div,sub_zero] at t
    exact t.congr' (Eventually.of_forall fun n => by
      simp [Function.comp_apply,← e,Remainder,p172_l19])
  · intro m n lt
    dsimp only
    rw [e,e,abs_div,abs_div,abs_pow,abs_pow]
    exact div_lt_div_of_pos_right
      (pow_lt_pow_right₀ (by linarith [neg_le_abs x]) (Nat.succ_lt_succ lt))
      (abs_pos.mpr (sub_ne_zero.mpr h.ne'))
abbrev ExactGeometricErrorAndGrowth := p173_l19

theorem p173_l20 {x : ℝ} (h : x ∈ Ioo (-1:ℝ) 1) (n : ℕ) :
    |Remainder geomRatio (n+1) (Iio 1) 0 x| =
      |x| * |Remainder geomRatio n (Iio 1) 0 x| ∧
    |Remainder geomRatio (n+1) (Iio 1) 0 x| ≤ |Remainder geomRatio n (Iio 1) 0 x| := by
  have e := (p173_l19 x h.2).1
  have step : |Remainder geomRatio (n+1) (Iio 1) 0 x| =
      |x| * |Remainder geomRatio n (Iio 1) 0 x| := by
    rw [e,e,pow_succ' x (n+1),mul_div_assoc,abs_mul]
  exact ⟨step,step.trans_le (mul_le_of_le_one_left (abs_nonneg _) (abs_lt.mpr h).le)⟩
abbrev GeometricErrorContracts := @p173_l20

theorem p173_l21 (x : ℝ) :
    Chapter02.seriesConv (fun i : ℕ => x^(i+1)) ↔ x ∈ Ioo (-1:ℝ) 1 := by
  constructor
  · intro s
    obtain ⟨n,u⟩ := ((Chapter02.proposition_2_5_9 s).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))).exists
    rw [abs_pow] at u
    exact abs_lt.mp (lt_of_not_ge fun h => u.not_ge (one_le_pow₀ h))
  · intro m
    refine ⟨geomRatio x,?_⟩
    have t := (p173_l19 x m.2).2.1 m.1
    simp only [p173_l15] at t
    exact t
abbrev ConvergenceExactlyOnOpenUnitInterval := p173_l21

theorem p173_l42_example :
    InfinitelyDifferentiable expNegInvGlue univ ∧
    (∀ x, Chapter02.OrderedSum (TaylorSeriesTerm expNegInvGlue univ 0 x) 0) ∧
    (∀ x > 0, expNegInvGlue x ≠ 0) ∧ ¬ LocallyEqualToTaylorSeries expNegInvGlue univ := by
  have d (n : ℕ) : Differentiable ℝ (iteratedDeriv n expNegInvGlue) := by
    have h : ContDiff ℝ (n+1 : ℕ) expNegInvGlue := expNegInvGlue.contDiff
    exact (contDiff_nat_iff_iteratedDeriv.mp h).2 n (Nat.lt_succ_self _)
  have flat (n : ℕ) : ∀ y ≤ (0:ℝ), iteratedDeriv n expNegInvGlue y = 0 := by
    induction n with
    | zero => simpa using fun y hy => expNegInvGlue.zero_of_nonpos (x := y) hy
    | succ n ih =>
      intro y hy
      have t : HasDerivWithinAt (iteratedDeriv n expNegInvGlue) 0 (Iic y) y :=
        (hasDerivWithinAt_const y (Iic y) (0:ℝ)).congr_of_mem
          (fun z m => ih z (le_trans m hy)) (mem_Iic.mpr le_rfl)
      rw [iteratedDeriv_succ]
      exact (((d n y).hasDerivAt.hasDerivWithinAt (s := Iic y)).derivWithin
        (uniqueDiffWithinAt_Iic y)).symm.trans (t.derivWithin (uniqueDiffWithinAt_Iic y))
  have z (x : ℝ) : HasSum (TaylorSeriesTerm expNegInvGlue univ 0 x) 0 := by
    unfold TaylorSeriesTerm p173_l34
    simpa [iteratedDerivWithin_univ,flat _ 0 le_rfl] using (hasSum_zero (β := ℕ) (α := ℝ))
  refine ⟨fun n k _ => by rw [iteratedDerivWithin_univ]; exact (d k).differentiableOn,
    fun x => (z x).tendsto_sum_nat,fun _ hx => (expNegInvGlue.pos_of_pos hx).ne',fun a => ?_⟩
  obtain ⟨r,h,_,w⟩ := a.2 0 (mem_univ 0)
  exact (expNegInvGlue.pos_of_pos (half_pos h)).ne'
    (tendsto_nhds_unique (w (r/2) ⟨by linarith,by linarith⟩) (z _).tendsto_sum_nat)
abbrev SmoothButTaylorSumMissesValues := p173_l42_example

end Lebl.BasicAnalysis1.Chapter04
