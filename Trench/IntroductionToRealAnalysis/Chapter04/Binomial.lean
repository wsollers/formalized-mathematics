import Trench.IntroductionToRealAnalysis.Chapter04.Endpoints

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real Lebl.BasicAnalysis1.Chapter02 Lebl.BasicAnalysis1.Chapter06
open scoped Topology
variable {x q : ℝ}

lemma binInside (q : ℝ) : inside (Ring.choose q) 1 := by
  intro x hx
  exact absoluteBridge.mpr (by
    apply summable_norm_iff.mp
    simpa only [Real.norm_eq_abs] using!
      Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_26_b q x hx)

lemma constByDerivative {f : ℝ → ℝ} {I : Set ℝ} {a x : ℝ} (s : I.OrdConnected)
    (d : ∀ t ∈ I, HasDerivAt f 0 t) (ha : a ∈ I) (hx : x ∈ I) : f x = f a := by
  have h := derivativeControl (g := fun _ => 0) (f := f) s
    (fun t ht => (d t ht).hasDerivWithinAt) le_rfl (by simp)
  simpa [sub_eq_zero] using h x hx a ha

lemma binODE (q : ℝ) (hx : |x| < 1) :
    (1+x)*value (dc (Ring.choose q)) 0 x = q*value (Ring.choose q) 0 x := by
  let u := Ring.choose q
  have e : |x-0| < 1 := by simpa using hx
  have t := (p240_l142 (binInside q) e).2
  have d := (p240_l142 (dcInside (binInside q)) e).2
  have w : OrderedSum (fun n => (n:ℝ)*u n*(x-0)^n) (x*value (dc u) 0 x) := by
    have k := weightTail u (x-0)
    have l := (p089_l24 (x := Power (fun n => n*u n) (x-0)) 1).mp
      (show OrderedSum (Tail (Power (fun n => n*u n) (x-0)) 1) (x*value (dc u) 0 x) by
        rw [k]; simpa using scaleOrdered x d)
    simpa [Power,p106_l65,prefixSum,u] using! l
  have j : (fun n => dc u n*(x-0)^n) + (fun (n : ℕ) => (n:ℝ)*u n*(x-0)^n) =
      fun n => q*(u n*(x-0)^n) := by
    ext n
    rw [Pi.add_apply,dc]
    have c : u (n+1) = u n*(q-n)/idx n :=
      Bruckner.ElementaryRealAnalysis.Chapter03.Advanced.choose_step q n
    rw [c]
    have := idxPos n
    field_simp; ring
  rw [add_mul,one_mul]
  exact theorem_4_3_2 (addOrdered d w) (by
    change OrderedSum ((fun n => dc u n*(x-0)^n) + (fun (n : ℕ) => (n:ℝ)*u n*(x-0)^n)) _
    rw [j]; exact scaleOrdered q t)

-- @288:35-47 BinomialIntegratingFactor
theorem exercise_4_5_20 (q : ℝ) (hx : |x| < 1) :
    (1+x)^(-q)*value (Ring.choose q) 0 x = 1 := by
  let f := fun x : ℝ => (1+x)^(-q)*value (Ring.choose q) 0 x
  have d (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 1) : HasDerivAt f 0 t := by
    have p : 0 < 1+t := by linarith [ht.1]
    have h := (corollary_6_2_13 (binInside q) (x := t) (a := 0)
      (by simpa using abs_lt.mpr ht)).1
    have k := (((hasDerivAt_id' t).const_add (1:ℝ)).rpow_const (p := -q) (Or.inl p.ne')).mul h
    convert! k using 1
    rw [rpow_sub_one p.ne']
    have z := binODE q (abs_lt.mpr ht)
    field_simp
    linear_combination -(1+t)^(-q) * z
  have e := constByDerivative ordConnected_Ioo d (a := 0) (by norm_num) (abs_lt.mp hx)
  simpa [f,centerValue] using e
-- @276:42-277:56 GeneralizedBinomialExpansion
theorem example_4_5_10 (q : ℝ) (hx : |x| < 1) :
    OrderedSum (Power (Ring.choose q) x) ((1+x)^q) := by
  have t := (p240_l142 (binInside q) (x := x) (a := 0) (by simpa using hx)).2
  rw [sub_zero] at t
  have p : 0 < 1+x := by linarith [(abs_lt.mp hx).1]
  have e := exercise_4_5_20 q hx
  rw [rpow_neg p.le,← div_eq_inv_mul,div_eq_iff (rpow_pos_of_pos p q).ne',one_mul] at e
  rwa [e] at t
-- @276:42-276:82 FiniteBinomialExpansion
abbrev p276_l42 := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_26_a
-- @278:63-279:51 RealVandermondeConvolution
theorem example_4_5_12 (p q : ℝ) :
    Convolution (Ring.choose p) (Ring.choose q) = Ring.choose (p+q) := by
  let c := Convolution (Ring.choose p) (Ring.choose q)
  have d : inside c 1 := fun x hx => by
    unfold c; rw [powerProduct]; exact exercise_2_6_2 (binInside p _ hx) (binInside q _ hx)
  apply corollary_4_5_7 (a := 0) d (binInside _) one_pos
  filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) one_pos] with t ht
  have hx : |t| < 1 := abs_lt.mpr ht
  have h : |t-0| < 1 := by simpa using hx
  have u := theorem_2_6_5 (example_4_5_10 p hx) (example_4_5_10 q hx) (.inl (binInside p t hx))
  rw [← powerProduct,← rpow_add (show 0 < 1+t by linarith [ht.1])] at u
  have i := (p240_l142 d h).2
  have j := (p240_l142 (binInside (p+q)) h).2
  rw [sub_zero] at i j
  exact (theorem_4_3_2 i u).trans (theorem_4_3_2 (example_4_5_10 _ hx) j)

lemma binAtOne (h : -1 < q) : OrderedSum (Ring.choose q) ((2:ℝ)^q) := by
  obtain ⟨s,t⟩ := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_26_c q h
  have u : OrderedSum (Ring.choose q) s := by
    have e : Bruckner.ElementaryRealAnalysis.Chapter03.PowerSeriesTerms (Ring.choose q) 1 = Ring.choose q := by
      funext n; simp [Bruckner.ElementaryRealAnalysis.Chapter03.PowerSeriesTerms,Bruckner.ElementaryRealAnalysis.Chapter03.p193_l22]
    rw [← e]; exact t
  have l := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := Ring.choose q) u
  have k : Tendsto (fun x : ℝ => (1+x)^q) (𝓝[<] 1) (𝓝 ((2:ℝ)^q)) := by
    have d : ContinuousAt (fun x : ℝ => (1+x)^q) 1 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by norm_num))
    simpa [one_add_one_eq_two] using d.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 1))
  have e : s = (2:ℝ)^q := by
    refine tendsto_nhds_unique (l.congr' ?_) k
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 1)] with x hx
    have b := abs_lt.mpr hx
    exact theorem_4_3_2 (absoluteBridge.mp (binInside q _ b)).hasSum.tendsto_sum_nat
      (example_4_5_10 _ b)
  rwa [e] at u
-- @285:27-79 BinomialAbsoluteEndpoints
theorem example_4_5_17 (h : 0 ≤ q) :
    absolute (Power (Ring.choose q) 1) ∧ absolute (Power (Ring.choose q) (-1)) ∧
      OrderedSum (Ring.choose q) ((2:ℝ)^q) := by
  have t : absolute (Power (Ring.choose q) 1) :=
    (Bruckner.ElementaryRealAnalysis.Chapter03.example_3_42 q).mpr h
  exact ⟨t,(exercise_4_5_1 _ _).mpr t,binAtOne (by linarith)⟩
-- @285:80-89 BinomialZeroExponentException
theorem p285_l81_counterexample : OrderedSum (Power (Ring.choose (0:ℝ)) (-1)) 1 ∧
    ¬ OrderedSum (Power (Ring.choose (0:ℝ)) (-1)) 0 := by
  have h : OrderedSum (Power (Ring.choose (0:ℝ)) (-1)) 1 := by
    simpa using! (p276_l42 0 (-1)).2
  exact ⟨h,fun k => one_ne_zero (theorem_4_3_2 h k)⟩
-- @285:80-89 PositiveBinomialAtMinusOne
abbrev p285_l81_corrected := Bruckner.ElementaryRealAnalysis.Chapter03.exercise_3_6_26_d
-- @289:47-59 NegativeBinomialThreshold
theorem exercise_4_5_30 (h : q < 0) :
    (seriesConv (Ring.choose q) ↔ -1 < q) ∧ (-1 < q → OrderedSum (Ring.choose q) ((2:ℝ)^q)) := by
  refine ⟨?_,binAtOne⟩
  have e : Bruckner.ElementaryRealAnalysis.Chapter03.BinomialSeriesTerm q 1 = Ring.choose q := by
    funext n; simp [Bruckner.ElementaryRealAnalysis.Chapter03.BinomialSeriesTerm,Bruckner.ElementaryRealAnalysis.Chapter03.p183_l22]
  simpa [e] using!
      (Bruckner.ElementaryRealAnalysis.Chapter03.p184_l08 h).2.2

-- @287:58-63 GaussianDifferentialEquation
theorem exercise_4_5_12 {u : ℕ → ℝ} {r : ℝ} (p : 0 < r) (h : inside u r)
    (d : ∀ t ∈ Ioo (-r) r, HasDerivAt (value u 0) (-2*t*value u 0 t) t)
    (e : value u 0 0 = 1) :
    EqOn (value u 0) (fun t => exp (-(t^2))) (Ioo (-r) r) ∧
    ∀ n, u n = Bruckner.ElementaryRealAnalysis.Chapter10.RadiusExercises.evenSlots
      (fun k => (-1:ℝ)^k/k.factorial) n := by
  have k : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_neg_of_pos p,p⟩
  have w : EqOn (value u 0) (fun t => exp (-(t^2))) (Ioo (-r) r) := by
    intro x hx
    have l := constByDerivative (f := fun t => exp (t^2)*value u 0 t)
      ordConnected_Ioo (fun t ht => by
        convert! (((hasDerivAt_id' t).pow 2).exp.mul (d t ht)) using 1
        norm_num; ring) k hx
    simp only [e,zero_pow (by decide : 2 ≠ 0),exp_zero,mul_one] at l
    dsimp only
    rw [exp_neg,← one_div,eq_div_iff (exp_pos _).ne',mul_comm]
    exact l
  refine ⟨w,fun n => ?_⟩
  have z := (w.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds k)).iteratedDeriv_eq n
  rw [corollary_4_5_6 h p] at z
  rw [← answer_4_5_12.2.1 n,← z,mul_div_cancel_left₀ _ (by positivity)]

abbrev BinomialIntegratingFactor := @exercise_4_5_20 -- 288:35-47
abbrev GeneralizedBinomialExpansion := @example_4_5_10 -- 276:42-277:56
abbrev FiniteBinomialExpansion := @p276_l42 -- 276:42-276:82
abbrev RealVandermondeConvolution := @example_4_5_12 -- 278:63-279:51
abbrev BinomialAbsoluteEndpoints := @example_4_5_17 -- 285:27-79
abbrev BinomialZeroExponentException := @p285_l81_counterexample -- 285:80-89
abbrev PositiveBinomialAtMinusOne := @p285_l81_corrected -- 285:80-89
abbrev NegativeBinomialThreshold := @exercise_4_5_30 -- 289:47-59
abbrev GaussianDifferentialEquation := @exercise_4_5_12 -- 287:58-63

end Trench.IntroductionToRealAnalysis.Chapter04
