import Trench.IntroductionToRealAnalysis.Chapter04.Uniform

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04
open Filter Set Real RealSequences PowerFunctions
open Lebl.BasicAnalysis1.Chapter06 (supN p236_l56)
open FunctionSums (PointwiseLimitOn PointwiseSeriesOn UniformLimitOn UniformSeriesOn FunctionPartialSum
  SinePowerTerm HarmonicSineTerm)
open scoped Topology
variable {S : Set ℝ} {F G : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a b c r : ℝ}

-- @254:53-255:3 OrderedFunctionSeries
abbrev definition_4_4_12 := FunctionPartialSum
-- @254:53-255:3 PointwiseSeriesLimit
abbrev p254_l53 := PointwiseSeriesOn
-- @255:3-5 UniformSeriesLimit
abbrev p255_l03 := UniformSeriesOn
-- @255:6-255:52 GeometricSeriesFailureOnFullInterval
abbrev example_4_4_10 := FunctionSums.geometric
-- @255:38-255:52 GeometricSeriesOnClosedCore
abbrev p255_l38 := @geometricCore
-- @256:3-7 PointwiseFiniteAlteration
theorem p256_l03_pointwise (h : ∀ᶠ n in atTop, EqOn (F n) (G n) S) (x : ℝ) (hx : x ∈ S) :
    seriesConv (fun n => F n x) ↔ seriesConv (fun n => G n x) :=
  exercise_4_3_3_a (h.mono fun _ k => k hx)

-- @256:3-7 PointwiseSeriesWithoutInitialTerms
theorem p256_l04_pointwise (k : ℕ) (x : ℝ) :
    seriesConv (fun n => F n x) ↔ seriesConv (fun n => F (n+k) x) :=
  tailConv k

-- @256:3-7 UniformFiniteAlteration
theorem p256_l03 (h : ∀ᶠ n in atTop, EqOn (F n) (G n) S) :
    (∃ f, UniformSeriesOn F f S) ↔ ∃ g, UniformSeriesOn G g S := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp h
  rw [FunctionSums.blocks,FunctionSums.blocks]
  constructor <;> intro p ε he <;> obtain ⟨N,t⟩ := p ε he <;>
    refine ⟨max N K,fun m hm n hn x hx => ?_⟩
  all_goals
    have e : (∑ i ∈ Finset.Icc m n, F i x) = ∑ i ∈ Finset.Icc m n, G i x :=
      Finset.sum_congr rfl fun i hi => hK i
        (le_trans (max_le_iff.mp hm).2 (Finset.mem_Icc.mp hi).1) hx
    simpa only [e] using t m (max_le_iff.mp hm).1 n hn x hx

-- @256:3-7 UniformSeriesWithoutInitialTerms
theorem p256_l04 (k : ℕ) :
    (∃ f, UniformSeriesOn F f S) ↔ ∃ g, UniformSeriesOn (fun n => F (n+k)) g S := by
  rw [FunctionSums.blocks,FunctionSums.blocks]
  have e (m n : ℕ) (x : ℝ) :
      (∑ i ∈ Finset.Icc m n, F (i+k) x) = ∑ i ∈ Finset.Icc (m+k) (n+k), F i x := by
    refine Finset.sum_bij' (fun i _ => i+k) (fun i _ => i-k) ?_ ?_ ?_ ?_ ?_
    all_goals intros <;> simp only [Finset.mem_Icc] at * <;> first | rfl | omega
  constructor
  · intro u ε hε
    obtain ⟨N,w⟩ := u ε hε
    refine ⟨N,fun m hm n hn x hx => ?_⟩
    rw [e]
    exact w _ (by omega) _ (by omega) x hx
  · intro u ε hε
    obtain ⟨N,w⟩ := u ε hε
    refine ⟨N+k,fun m hm n hn x hx => ?_⟩
    have b := w (m-k) (by omega) (n-k) (by omega) x hx
    rwa [e,Nat.sub_add_cancel (by omega : k ≤ m),Nat.sub_add_cancel (by omega : k ≤ n)] at b

-- @256:11-22 UniformSeriesCauchyCriterion
abbrev theorem_4_4_13 := FunctionSums.blocks
-- @256:23-23 UniformTermDecay
abbrev corollary_4_4_14 := @FunctionSums.terms
-- @256:26-42 WeierstrassIncludingMagnitudes
abbrev theorem_4_4_15 := @FunctionSums.majorant

-- @257:45-48 AbsoluteSeriesAtEachPoint
def p257_l47 (F : ℕ → ℝ → ℝ) (S : Set ℝ) := ∀ x ∈ S, absolute (fun n => F n x)
-- @257:45-48 UniformSeriesOfAbsoluteValues
def p257_l45 (F : ℕ → ℝ → ℝ) (S : Set ℝ) :=
  ∃ f, UniformSeriesOn (fun n x => |F n x|) f S
abbrev strongAbs := p257_l45
lemma byMajorant {M : ℕ → ℝ} (s : Summable M)
    (h : ∀ n, ∀ x ∈ S, |F n x| ≤ M n) : strongAbs F S := ⟨_,(FunctionSums.majorant h s).2.1⟩
lemma shiftedSquares : Summable (fun n => 1/(idx n)^2) := by
  simpa [idx] using (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
-- @257:3-13 GlobalQuadraticMajorants
theorem example_4_4_11 :
    strongAbs (fun n x => 1/(x^2+idx n^2)) univ ∧
    strongAbs (fun n x => sin (idx n*x)/idx n^2) univ := by
  constructor
  · apply byMajorant shiftedSquares
    intro n x _
    rw [abs_of_pos (by have := idxPos n; positivity)]
    exact one_div_le_one_div_of_le (pow_pos (idxPos n) _) (le_add_of_nonneg_left (sq_nonneg _))
  · apply byMajorant shiftedSquares
    intro n x _
    rw [abs_div,abs_of_pos (pow_pos (idxPos n) _)]
    exact div_le_div_of_nonneg_right (abs_sin_le_one _) (pow_pos (idxPos n) _).le

lemma geomCore {q : ℝ → ℝ} (h : IsCompact S) (d : ContinuousOn q S)
    (p : ∀ x ∈ S, |q x| < 1) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ S, |q x| ≤ r := by
  rcases S.eq_empty_or_nonempty with e|ne
  · exact ⟨0,le_rfl,one_pos,by simp [e]⟩
  obtain ⟨x,hx,k⟩ := h.exists_isMaxOn ne d.abs
  exact ⟨_,abs_nonneg _,p x hx,fun _ hy => k hy⟩
lemma fractCore (h : IsCompact S) (p : S ⊆ Ioi (-(1:ℝ)/2)) :
    ∃ r, 0 ≤ r ∧ r < 1 ∧ ∀ x ∈ S, |x/(1+x)| ≤ r := by
  have k (x) (hx : x ∈ S) : -(1:ℝ)/2 < x := p hx
  apply geomCore (q := fun x => x/(1+x)) h
  · exact continuousOn_id.div (continuousOn_const.add continuousOn_id)
      (fun x hx => by change 1+x ≠ 0; linarith [k x hx])
  intro x hx
  have z : 0 < 1+x := by linarith [k x hx]
  rw [abs_div,abs_of_pos z,div_lt_iff₀ z,one_mul,abs_lt]
  constructor <;> linarith [k x hx]
-- @257:14-34 FractionalGeometricUniformByRatio
theorem p257_l14 (d : 0 ≤ r) (e : r < 1) (k : ∀ x ∈ S, |x/(1+x)| ≤ r) :
    strongAbs (fun n x => (x/(1+x))^n) S :=
  byMajorant (summable_geometric_of_lt_one d e)
    (fun n x hx => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (k x hx) n)

-- @257:35-40 ExactFractionalRatioInterval
theorem p257_l35 {x : ℝ} (p : -1/2 < x) (d : 0 ≤ r) (e : r < 1) :
    |x/(1+x)| ≤ r ↔ x ∈ Icc (-r/(1+r)) (r/(1-r)) := by
  have h : 0 < 1+x := by linarith
  rw [abs_le,le_div_iff₀ h,div_le_iff₀ h,mem_Icc,div_le_iff₀ (by positivity),
    le_div_iff₀ (sub_pos.mpr e)]
  constructor <;> rintro ⟨i,j⟩ <;> constructor <;> linarith

-- @257:14-41 CompactFractionalGeometric
theorem example_4_4_12 (h : IsCompact S) (p : S ⊆ Ioi (-(1:ℝ)/2)) :
    strongAbs (fun n x => (x/(1+x))^n) S := by
  obtain ⟨r,e,k,h⟩ := fractCore h p
  exact p257_l14 e k h

-- @257:42-44 FractionalGeometricUnitTermMagnitude
theorem p257_l43 (p : -1/2 < b) (q : -1/2 < a) (n : ℕ) :
    p246_l35 (Ioo (-1/2) b) (fun x => (x/(1+x))^n) = 1 ∧
    p246_l35 (Ici a) (fun x => (x/(1+x))^n) = 1 := by
  have exactNorm {D : Set ℝ} {l : Filter ℝ} [l.NeBot] {s : ℝ}
      (h : D ∈ l) (k : D ⊆ Ioi (-1/2))
      (t : Tendsto (fun x : ℝ => x/(1+x)) l (𝓝 s)) (e : |s| = 1) :
      p246_l35 D (fun x => (x/(1+x))^n) = 1 := by
    refine le_antisymm (mag_le fun x hx => ?_) ?_
    · have j : -1/2 < x := k hx
      have v : 0 < 1+x := by linarith
      have w : |x/(1+x)| ≤ 1 := by
        rw [abs_div,abs_of_pos v,div_le_iff₀ v,one_mul,abs_le]
        constructor <;> linarith
      rw [Real.enorm_eq_ofReal_abs,abs_pow]
      simpa using ENNReal.ofReal_le_ofReal (pow_le_one₀ (abs_nonneg _) w (n := n))
    · have w := ENNReal.tendsto_ofReal (t.pow n).abs
      rw [abs_pow,e,one_pow,ENNReal.ofReal_one] at w
      apply le_of_tendsto w
      filter_upwards [h] with x hx
      simpa only [Real.enorm_eq_ofReal_abs] using at_le_mag hx (fun y => (y/(1+y))^n)
  constructor
  · refine exactNorm (Ioo_mem_nhdsGT p) (fun _ hx => hx.1) (s := -1) ?_ (by norm_num)
    have d : Tendsto (fun x : ℝ => x) (𝓝[>] (-1/2)) (𝓝 (-1/2)) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    convert d.div (d.const_add 1) (by norm_num) using 2 <;> norm_num
  · refine exactNorm (Ici_mem_atTop a) (fun _ hx => q.trans_le hx) (s := 1) ?_ (by norm_num)
    have t : Tendsto (fun x : ℝ => 1+x) atTop atTop :=
      tendsto_atTop_mono (fun x => le_add_of_nonneg_left zero_le_one) tendsto_id
    have u := (tendsto_inv_atTop_zero.comp t).const_sub 1
    rw [sub_zero] at u
    refine u.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    simp only [Function.comp_apply]; field_simp; ring

-- @257:42-44 FractionalGeometricFailsAtEitherOpenEnd
theorem p257_l42 (p : -1/2 < b) (q : -1/2 < a) :
    (¬∃ f, UniformSeriesOn (fun n x => (x/(1+x))^n) f (Ioo (-1/2) b)) ∧
    (¬∃ f, UniformSeriesOn (fun n x => (x/(1+x))^n) f (Ici a)) := by
  have obstruction {D : Set ℝ}
      (h : ∀ n : ℕ, p246_l35 D (fun x => (x/(1+x))^n) = 1) :
      ¬∃ f, UniformSeriesOn (fun n x => (x/(1+x))^n) f D := by
    rintro ⟨f,u⟩
    obtain ⟨n,k⟩ := uniformlyEps.mp (corollary_4_4_14 u) (1/2) (by norm_num)
    have z : (1 : ENNReal) ≤ ENNReal.ofReal (1/2) := by
      rw [← h n]
      apply mag_le
      intro x hx
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (by simpa using (k n le_rfl x hx).le)
    exact (not_le.mpr (ENNReal.ofReal_lt_one.mpr (by norm_num))) z
  exact ⟨obstruction fun n => (p257_l43 p q n).1,obstruction fun n => (p257_l43 p q n).2⟩
-- @258:3-259:50 UniformDirichletVariation
abbrev theorem_4_4_16 := @FunctionSums.variation
-- @259:51-60 MonotoneUniformDirichlet
abbrev corollary_4_4_17 := @FunctionSums.monotoneFactors

-- @259:69-75 IndexRestrictionDoesNotControlPhase
theorem p259_l69_counterexample :
    (∀ k : ℤ, (1:ℝ) ≠ 2*k*π) ∧ sin ((0:ℝ)/2) = 0 := by
  refine ⟨fun k h => ?_,by simp⟩
  have p := sin_pos_of_pos_of_lt_pi (by norm_num : (0:ℝ) < 1/2)
    (by linarith [Real.pi_gt_three])
  rw [show (1:ℝ)/2 = k*π by linarith,sin_int_mul_pi] at p
  exact p.false

-- @259:69-75 SinePrefixBoundAtNonsingularPhase
theorem p259_l69_corrected (x : ℝ) (h : sin (x/2) ≠ 0) (n : ℕ) :
    |∑ j ∈ Finset.range n, sin (idx j*x)| ≤ 1/|sin (x/2)| := by
  have q := abs_pos.mpr h
  change |∑ j ∈ Finset.range n, sin (((j:ℝ)+1)*x)| ≤ _
  rw [FunctionSums.sineSum _ _ h,
    abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_div_iff₀ (by positivity) q,
    one_mul]
  apply mul_le_mul_of_nonneg_right _ q.le
  exact (abs_sub _ _).trans
    (by linarith [abs_cos_le_one (x/2),abs_cos_le_one ((2*n+1)*x/2)])

-- @259:61-260:21 HarmonicSineAwayFromPeriods
theorem example_4_4_13 (p : 0 < r) (h : ∀ x ∈ S, r ≤ |sin (x/2)|) :
    ∃ f, UniformSeriesOn HarmonicSineTerm f S := by
  have k (n : ℕ) (x : ℝ) (hx : x ∈ S) :
      |FunctionPartialSum (fun j y => sin (idx j*y)) n x| ≤ 1/r := by
    have q := p.trans_le (h x hx)
    exact (p259_l69_corrected x (abs_pos.mp q) n).trans (one_div_le_one_div_of_le p (h x hx))
  have e : HarmonicSineTerm = fun j x => reciprocal j * sin (idx j*x) := by
    ext j x
    change sin (idx j*x)/idx j = 1/idx j * sin (idx j*x)
    ring
  rw [e]
  exact FunctionSums.scalarFactors k (.inr (fun _ _ t => one_div_le_one_div_of_le (idxPos _) (idxMono t)))
    reciprocalZero
-- @260:4-14 HarmonicSineOnPeriodicClosedCores
theorem p260_l04 (p : 0 < r) (q : r < π) :
    ∃ f, UniformSeriesOn HarmonicSineTerm f
      (⋃ k : ℤ, Icc (2*k*π+r) (2*(k+1)*π-r)) := by
  apply example_4_4_13 (sin_pos_of_pos_of_lt_pi (half_pos p) (by linarith : r/2 < π))
  intro x hx
  obtain ⟨k,hk⟩ := mem_iUnion.mp hx
  let y := x/2-k*π
  have a : r/2 ≤ y := by unfold y; linarith [hk.1]
  have b : y ≤ π-r/2 := by unfold y; linarith [hk.2]
  rw [show x/2 = y+k*π by unfold y; ring,sin_add_int_mul_pi,abs_mul,abs_zpow,abs_neg,
    abs_one,one_zpow,one_mul]
  refine le_trans ?_ (le_abs_self _)
  rcases le_total y (π/2) with t|t
  · exact monotoneOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,t⟩ a
  rw [← sin_pi_sub y]
  exact monotoneOn_sin ⟨by linarith,by linarith⟩ ⟨by linarith,by linarith⟩ (by linarith)
-- @260:15-21 HarmonicSineAbsoluteObstruction
theorem p260_l15 (x : ℝ) (h : sin x ≠ 0) :
    ¬ absolute (fun n => HarmonicSineTerm n x) := by
  simpa [HarmonicSineTerm,SinePowerTerm,absolute,seriesConv] using!
    ((exercise_4_3_32_b one_pos le_rfl x).mpr h).2
-- @260:22-44 AlternatingShiftedSquares
theorem example_4_4_14 : ∃ f, UniformSeriesOn
    (fun n x => (-1:ℝ)^(n+1)*(1/(idx n+x^2))) f univ := by
  apply FunctionSums.monotoneFactors (M := 1)
  · intro n x _
    change |∑ i ∈ Finset.range n, (-1:ℝ)^(i+1)| ≤ 1
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,geom_sum_eq (by norm_num : (-1:ℝ) ≠ 1)]
    have h := abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])
    rw [abs_le]; constructor <;> norm_num <;> linarith
  · exact fun x _ => .inr fun i j h => one_div_le_one_div_of_le
      (add_pos_of_pos_of_nonneg (idxPos _) (sq_nonneg _)) (add_le_add_left (idxMono h) _)
  · apply smallOn (d := reciprocal) tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards with n x _
    rw [sub_zero,abs_of_pos (by have := idxPos n; positivity)]
    exact one_div_le_one_div_of_le (idxPos n) (le_add_of_nonneg_right (sq_nonneg x))
-- @260:47-50 UniformSeriesContinuousAtPoint
theorem theorem_4_4_18 (h : UniformSeriesOn F f S) (ha : a ∈ S)
    (k : ∀ n, ContinuousWithinAt (F n) S a) : ContinuousWithinAt f S a :=
  theorem_4_4_7 h ha fun n => tendsto_finsetSum (Finset.range n) fun i _ => (k i).tendsto
-- @260:51-261:6 FractionalGeometricContinuous
theorem example_4_4_15 : ContinuousOn (fun x : ℝ => ∑' n : ℕ, (x/(1+x))^n) (Ioi (-1/2)) := by
  have e : EqOn (fun x : ℝ => ∑' n : ℕ, (x/(1+x))^n) (fun x => 1+x) (Ioi (-1/2)) := by
    intro x hx
    obtain ⟨_,_,k,l⟩ := fractCore (S := {x}) isCompact_singleton (singleton_subset_iff.mpr hx)
    dsimp only
    rw [tsum_geometric_of_abs_lt_one ((l x rfl).trans_lt k)]
    have p : 0 < 1+x := by linarith [show -(1:ℝ)/2 < x from hx]
    rw [show 1-x/(1+x) = (1+x)⁻¹ by field_simp; ring,inv_inv]
  exact (continuousOn_const.add continuousOn_id).congr e
-- @261:15-23 AlternatingSquareSumContinuous
theorem p261_l15 : ∃ f, UniformSeriesOn (fun n x => (-1:ℝ)^(n+1)*(1/(idx n+x^2))) f univ ∧
    Continuous f := by
  obtain ⟨f,h⟩ := example_4_4_14
  refine ⟨f,h,continuousOn_univ.mp (FunctionSums.continuousSum h fun n => ?_)⟩
  have := idxPos n
  exact continuousOn_const.mul (continuousOn_const.div
    (continuousOn_const.add (continuousOn_id.pow 2)) (by intro x _; change idx n+x^2 ≠ 0; positivity))
-- @261:27-40 UniformTaggedTermwiseIntegral
theorem theorem_4_4_19 (hF : ∀ n, Lebl.BasicAnalysis1.Chapter05.RI (F n) a b)
    (hu : UniformSeriesOn F f (Icc a b)) :
    Lebl.BasicAnalysis1.Chapter05.RI f a b ∧
    OrderedSum (fun n => Lebl.BasicAnalysis1.Chapter05.area (F n) a b)
      (Lebl.BasicAnalysis1.Chapter05.area f a b) := by
  have s (n : ℕ) : Lebl.BasicAnalysis1.Chapter05.Has (fun x => ∑ k ∈ Finset.range n, F k x) a b
      (∑ k ∈ Finset.range n, Lebl.BasicAnalysis1.Chapter05.area (F k) a b) := by
    induction n with
    | zero =>
      simpa using
        (Lebl.BasicAnalysis1.Chapter05.proposition_5_2_4 (hF 0) (hF 0) 0).1
    | succ n ih =>
      have k := Lebl.BasicAnalysis1.Chapter05.exercise_5_2_2 ih.1 (hF n)
      rw [ih.2] at k
      simpa only [Finset.sum_range_succ] using k
  obtain ⟨p,q⟩ := theorem_4_4_10_a (fun n => (s n).1) hu
  exact ⟨p,q.congr fun n => (s n).2⟩
-- @261:41-261:74 IntegratedGeometricDifference
theorem example_4_4_16 (u : a ∈ Ioo (-1:ℝ) 1) (v : b ∈ Ioo (-1:ℝ) 1) :
    OrderedSum (fun n => (b^(n+1)-a^(n+1))/idx n) (log (1-a)-log (1-b)) := by
  have h := (theorem_4_3_3 (FunctionSums.logarithm v).2 (FunctionSums.logarithm u).2 1).2.2
  simpa [idx,sub_div,Pi.sub_def,Pi.add_def,Pi.neg_def,neg_div,sub_eq_add_neg,add_comm,add_div] using h
-- @262:5-39 AnchoredTermwiseDerivative
abbrev theorem_4_4_20 := @FunctionSums.derivativeSum
-- @262:76-263:27 UniformExponentialExpansion
theorem example_4_4_18 (r : ℝ) :
    UniformSeriesOn (fun k x => x^k/k.factorial) exp (Icc (-r) r) ∧
    ∀ x, HasDerivAt exp (exp x) x := ⟨FunctionSums.exponential r,hasDerivAt_exp⟩
-- @263:28-56 MissingAnchorObstruction
theorem example_4_4_19 (r : ℝ) :
    (∀ x : ℝ, ¬seriesConv (fun n => cos (x/idx n))) ∧
    strongAbs (fun n x => -(1/idx n)*sin (x/idx n)) (Icc (-r) r) := by
  constructor
  · intro x
    apply noSumOfNonzero _ one_ne_zero
    simpa [idx,Function.comp_def] using (continuous_cos.tendsto 0).comp
      ((tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat 1))
  · apply byMajorant (shiftedSquares.mul_left r)
    intro n x hx
    rw [abs_mul,abs_neg,abs_of_pos (one_div_pos.mpr (idxPos n))]
    refine (mul_le_mul_of_nonneg_left abs_sin_le_abs (one_div_pos.mpr (idxPos n)).le).trans ?_
    rw [abs_div,abs_of_pos (idxPos n)]
    have := idxPos n
    field_simp
    exact abs_le.mpr hx

-- @265:59-69 FractionalGeometricWithRoot
theorem exercise_4_4_17_a (h : IsCompact S) (p : S ⊆ Ioi (-(1:ℝ)/2)) :
    strongAbs (fun n x => 1/√(idx n)*(x/(1+x))^(n+1)) S := by
  obtain ⟨r,e,k,h⟩ := fractCore h p
  apply byMajorant ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one e k))
  intro n x hx
  rw [abs_mul,abs_of_pos (one_div_pos.mpr (sqrt_pos.mpr (idxPos n))),abs_pow]
  have l : 1 ≤ √(idx n) := by
    rw [one_le_sqrt]; unfold idx; linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (mul_le_of_le_one_left (by positivity) (one_div_le_one_div_of_le one_pos l |>.trans
    (by simp))).trans (pow_le_pow_left₀ (abs_nonneg _) (h x hx) _)
-- @265:70-77 FractionalGeometricThreeHalves
theorem exercise_4_4_17_b :
    strongAbs (fun n x => 1/idx n^(3/2:ℝ)*(x/(1+x))^(n+1)) (Ici (-1/2)) := by
  have h : Summable (fun n => 1/idx n^(3/2:ℝ)) := by
    simpa [idx] using (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2))
  apply byMajorant h
  intro n x hx
  have p : -(1:ℝ)/2 ≤ x := hx
  have l : 0 < 1+x := by linarith
  have k : |x/(1+x)| ≤ 1 := by
    rw [abs_div,abs_of_pos l,div_le_iff₀ l,one_mul,abs_le]; constructor <;> linarith
  rw [abs_mul,abs_pow,abs_of_pos (by have := idxPos n; positivity : 0 < 1/idx n^(3/2:ℝ))]
  exact mul_le_of_le_one_right (by have := idxPos n; positivity)
    (pow_le_one₀ (abs_nonneg _) k)
-- @265:78-80 GoldenIntervalMajorant
theorem exercise_4_4_17_c (h : IsClosed S)
    (p : S ⊆ Ioo ((1-√5)/2) ((1+√5)/2)) :
    strongAbs (fun n x => (n:ℝ)*x^n*(1-x)^n) S := by
  have k := isCompact_Icc.of_isClosed_subset h (p.trans Ioo_subset_Icc_self)
  obtain ⟨r,e,z,u⟩ := geomCore (q := fun x => x*(1-x)) k (by fun_prop) (by
    intro x hx
    obtain ⟨l,v⟩ := p hx
    rw [abs_lt]
    constructor <;> nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 5),
      mul_pos (sub_pos.mpr l) (sub_pos.mpr v),sq_nonneg (x-1/2)])
  apply byMajorant (summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
    (by rwa [Real.norm_eq_abs,abs_of_nonneg e]))
  intro n x hx
  rw [mul_assoc,← mul_pow,abs_mul,abs_pow,abs_of_nonneg (Nat.cast_nonneg _),pow_one]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (u x hx) n) (by positivity)
-- @265:81-84 GlobalQuadraticDenominator
theorem exercise_4_4_17_d : strongAbs (fun n x => 1/(idx n*(x^2+idx n))) univ := by
  apply byMajorant shiftedSquares
  intro n x _
  have := idxPos n
  rw [abs_of_pos (by positivity),sq (idx n)]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (sq_nonneg _)) this.le)
-- @265:85-87 UniformExponentRay
theorem exercise_4_4_17_e (hr : 1 < r) :
    strongAbs (fun n x => 1/idx n^x) (Ici r) := by
  have h : Summable (fun n => 1/idx n^r) := by
    simpa [idx] using (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hr)
  apply byMajorant h
  intro n x hx
  have := idxPos n
  rw [abs_of_pos (by positivity)]
  exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le
    (by unfold idx; linarith [Nat.cast_nonneg (α := ℝ) n]) hx)
-- @265:88-90 PuncturedCompactRatio
theorem exercise_4_4_17_f (h : IsCompact S) (p : ∀ x ∈ S, x ≠ 0) :
    strongAbs (fun n x => ((1-x^2)/(1+x^2))^n*sin (n*x)) S := by
  obtain ⟨r,e,z,u⟩ := geomCore (q := fun x => (1-x^2)/(1+x^2)) h
    ((continuousOn_const.sub (continuousOn_id.pow 2)).div
      (continuousOn_const.add (continuousOn_id.pow 2)) (by intro x _; simp; positivity)) (by
    intro x hx
    have k : 0 < 1+x^2 := by positivity
    rw [abs_div,abs_of_pos k,div_lt_iff₀ k,one_mul,abs_lt]
    constructor <;> nlinarith [sq_pos_of_ne_zero (p x hx)])
  apply byMajorant (summable_geometric_of_lt_one e z)
  intro n x hx
  rw [abs_mul,abs_pow]
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    (pow_le_pow_left₀ (abs_nonneg _) (u x hx) n)
-- @265:91-93 ContinuousTrigonometricSeries
theorem exercise_4_4_18 {u : ℕ → ℝ} (h : absolute u) :
    Continuous (fun x : ℝ => ∑' n, u n*cos (n*x)) ∧
    Continuous (fun x : ℝ => ∑' n, u n*sin (n*x)) := by
  have t := (absoluteBridge.mp h).abs
  constructor
  · apply continuousOn_univ.mp
    exact FunctionSums.continuousSum (FunctionSums.majorant (F := fun n x => u n*cos (n*x)) (fun n x _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)) t).1
      (by intro n; fun_prop)
  · apply continuousOn_univ.mp
    exact FunctionSums.continuousSum (FunctionSums.majorant (F := fun n x => u n*sin (n*x)) (fun n x _ => by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) t).1
      (by intro n; fun_prop)
-- @265:94-97 ConditionalConstantComparison
theorem exercise_4_4_19_a {u : ℕ → ℝ} (h : Conditional u) :
    (∃ f, UniformSeriesOn (fun n _ => u n) f univ) ∧
    (∀ n, p246_l35 univ (fun _ => |u n|) = p246_l35 univ (fun _ => u n)) ∧
    ¬ ∃ g, UniformSeriesOn (fun n _ => |u n|) g univ := by
  obtain ⟨⟨a,t⟩,k⟩ := h
  refine ⟨⟨fun _ => a,uniformlyEps.mpr fun ε he => ?_⟩,fun n => ?_,?_⟩
  · obtain ⟨N,w⟩ := limitEps.mp t ε he
    exact ⟨N,fun n hn _ _ => w n hn⟩
  · simp [p246_l35,Real.enorm_eq_ofReal_abs]
  · rintro ⟨g,hg⟩
    exact k ⟨g 0,hg.tendsto_at (mem_univ 0)⟩
-- @265:98-100 PointwiseMajorantCorrection
theorem exercise_4_4_19_b_corrected (h : ∀ n, ∀ x ∈ S, |G n x| ≤ |F n x|)
    (k : strongAbs F S) : strongAbs G S := by
  obtain ⟨f,hf⟩ := k
  exact FunctionSums.majorized (fun n x hx => by rw [abs_abs]; exact h n x hx) hf
-- @265:98-100 SummableUniformMajorantsRespectComparison
theorem p265_l98 {M : ℕ → ℝ} (h : Summable M)
    (k : ∀ n, ∀ x ∈ S, |G n x| ≤ M n) : strongAbs G S := by
  exact byMajorant h k
-- @265:101-104 SeparateAbsoluteAndUniform
def exercise_4_4_20_a (F : ℕ → ℝ → ℝ) (S : Set ℝ) :=
  (∃ f, UniformSeriesOn F f S) ∧ p257_l47 F S
-- @265:102-104 TruncatedAlternatingSeriesSeparatesUniformNotions
theorem p265_l102 : ∃ A, exercise_4_4_20_a A univ ∧ ¬strongAbs A univ := by
  let b := fun n : ℕ => fun x : ℝ => if (n:ℝ) ≤ x then reciprocal n else 0
  let A := fun n : ℕ => fun x : ℝ => (-1:ℝ)^n*b n x
  refine ⟨A,⟨?_,?_⟩,?_⟩
  · apply FunctionSums.monotoneFactors (A := fun n _ => (-1:ℝ)^n) (B := b) (M := 1)
    · intro n x _
      change |∑ i ∈ Finset.range n, (-1:ℝ)^i| ≤ 1
      rw [geom_sum_eq (by norm_num : (-1:ℝ) ≠ 1)]
      have h := abs_le.mp (show |(-1:ℝ)^n| ≤ 1 by simp [abs_pow])
      rw [abs_le]; constructor <;> norm_num <;> linarith
    · intro x _
      refine .inr fun i j h => ?_
      by_cases p : (j:ℝ) ≤ x
      · simp only [b,if_pos p,if_pos ((Nat.cast_le.mpr h).trans p)]
        exact one_div_le_one_div_of_le (idxPos _) (idxMono h)
      simp only [b,if_neg p]
      split
      · exact (p190_l26.1 _).le
      · exact le_rfl
    · apply smallOn (d := reciprocal) reciprocalZero
      filter_upwards with n x _
      simp only [b,sub_zero]
      split <;> simp [abs_of_pos (p190_l26.1 n),(p190_l26.1 n).le,(idxPos n).le,abs_of_pos (idxPos n)]
  · intro x _
    obtain ⟨N,h⟩ := exists_nat_gt x
    refine ⟨_,p212_l03 N fun i hi => ?_⟩
    simp [A,b,not_le.mpr (h.trans_le (Nat.cast_le.mpr hi))]
  intro h
  apply harmonicDiverges.2
  refine theorem_4_3_5.mpr fun ε p => ?_
  obtain ⟨N,t⟩ := (FunctionSums.blocks _ _).mp h ε p
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have e : (∑ i ∈ Finset.Icc m k, |A i k|) = ∑ i ∈ Finset.Icc m k, reciprocal i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp [A,b,(Finset.mem_Icc.mp hi).2,abs_mul,abs_pow,abs_of_pos (p190_l26.1 i),(idxPos i).le]
  rw [Nat.succ_eq_add_one,Finset.Ico_add_one_right_eq_Icc,← e]
  exact t m hm k (by omega) k (mem_univ _)
-- @266:3-5 UniformAbsoluteImpliesUniform
theorem exercise_4_4_20_b (h : strongAbs F S) : exercise_4_4_20_a F S := by
  obtain ⟨f,t⟩ := h
  exact ⟨FunctionSums.majorized (fun n x _ => le_rfl) t,fun x hx => ⟨_,t.tendsto_at hx⟩⟩
-- @266:6-8 AbsoluteUniformMajorant
abbrev exercise_4_4_21 := @byMajorant
-- @266:9-10 UniformMonotoneTestExercise
abbrev exercise_4_4_22 := @corollary_4_4_17
-- @266:11-12 SeriesContinuityExercise
abbrev exercise_4_4_23 := @theorem_4_4_18
-- @266:26-27 SeriesIntegrationExercise
abbrev exercise_4_4_25 := @theorem_4_4_19
-- @266:28-29 UniformPrefixRiemannLimit
theorem exercise_4_4_26_a (h : ∀ n, Lebl.BasicAnalysis1.Chapter05.RI
    (FunctionPartialSum F n) a b) (u : UniformSeriesOn F f (Icc a b)) :
    Lebl.BasicAnalysis1.Chapter05.RI f a b ∧
    Lim (fun n => Lebl.BasicAnalysis1.Chapter05.area (FunctionPartialSum F n) a b)
      (Lebl.BasicAnalysis1.Chapter05.area f a b) := theorem_4_4_10_a h u
-- @266:28-29 BoundedPrefixRiemannLimit
theorem exercise_4_4_26_b {M : ℝ} (h : ∀ n, Lebl.BasicAnalysis1.Chapter05.RI
    (FunctionPartialSum F n) a b) (k : Lebl.BasicAnalysis1.Chapter05.RI f a b)
    (u : PointwiseSeriesOn F f (Icc a b))
    (w : ∀ n, supN (Icc a b) (FunctionPartialSum F n) ≤ M) :
    Lim (fun n => Lebl.BasicAnalysis1.Chapter05.area (FunctionPartialSum F n) a b)
      (Lebl.BasicAnalysis1.Chapter05.area f a b) := p236_l56 h k u w
-- @266:61-62 SeriesDifferentiationExercise
abbrev exercise_4_4_28 := @theorem_4_4_20

abbrev OrderedFunctionSeries := @definition_4_4_12 -- 254:53-255:3
abbrev PointwiseSeriesLimit := @p254_l53 -- 254:53-255:3
abbrev UniformSeriesLimit := @p255_l03 -- 255:3-5
abbrev GeometricSeriesFailureOnFullInterval := @example_4_4_10 -- 255:6-255:52
abbrev GeometricSeriesOnClosedCore := @p255_l38 -- 255:38-255:52
abbrev PointwiseFiniteAlteration := @p256_l03_pointwise -- 256:3-7
abbrev PointwiseSeriesWithoutInitialTerms := @p256_l04_pointwise -- 256:3-7
abbrev UniformFiniteAlteration := @p256_l03 -- 256:3-7
abbrev UniformSeriesWithoutInitialTerms := @p256_l04 -- 256:3-7
abbrev UniformSeriesCauchyCriterion := @theorem_4_4_13 -- 256:11-22
abbrev UniformTermDecay := @corollary_4_4_14 -- 256:23-23
abbrev WeierstrassIncludingMagnitudes := @theorem_4_4_15 -- 256:26-42
abbrev AbsoluteSeriesAtEachPoint := @p257_l47 -- 257:45-48
abbrev UniformSeriesOfAbsoluteValues := @p257_l45 -- 257:45-48
abbrev GlobalQuadraticMajorants := @example_4_4_11 -- 257:3-13
abbrev FractionalGeometricUniformByRatio := @p257_l14 -- 257:14-34
abbrev ExactFractionalRatioInterval := @p257_l35 -- 257:35-40
abbrev CompactFractionalGeometric := @example_4_4_12 -- 257:14-41
abbrev FractionalGeometricUnitTermMagnitude := @p257_l43 -- 257:42-44
abbrev FractionalGeometricFailsAtEitherOpenEnd := @p257_l42 -- 257:42-44
abbrev UniformDirichletVariation := @theorem_4_4_16 -- 258:3-259:50
abbrev MonotoneUniformDirichlet := @corollary_4_4_17 -- 259:51-60
abbrev IndexRestrictionDoesNotControlPhase := @p259_l69_counterexample -- 259:69-75
abbrev SinePrefixBoundAtNonsingularPhase := @p259_l69_corrected -- 259:69-75
abbrev HarmonicSineAwayFromPeriods := @example_4_4_13 -- 259:61-260:21
abbrev HarmonicSineOnPeriodicClosedCores := @p260_l04 -- 260:4-14
abbrev HarmonicSineAbsoluteObstruction := @p260_l15 -- 260:15-21
abbrev AlternatingShiftedSquares := @example_4_4_14 -- 260:22-44
abbrev UniformSeriesContinuousAtPoint := @theorem_4_4_18 -- 260:47-50
abbrev FractionalGeometricContinuous := @example_4_4_15 -- 260:51-261:6
abbrev AlternatingSquareSumContinuous := @p261_l15 -- 261:15-23
abbrev UniformTaggedTermwiseIntegral := @theorem_4_4_19 -- 261:27-40
abbrev IntegratedGeometricDifference := @example_4_4_16 -- 261:41-261:74
abbrev AnchoredTermwiseDerivative := @theorem_4_4_20 -- 262:5-39
abbrev UniformExponentialExpansion := @example_4_4_18 -- 262:76-263:27
abbrev MissingAnchorObstruction := @example_4_4_19 -- 263:28-56
abbrev FractionalGeometricWithRoot := @exercise_4_4_17_a -- 265:59-69
abbrev FractionalGeometricThreeHalves := @exercise_4_4_17_b -- 265:70-77
abbrev GoldenIntervalMajorant := @exercise_4_4_17_c -- 265:78-80
abbrev GlobalQuadraticDenominator := @exercise_4_4_17_d -- 265:81-84
abbrev UniformExponentRay := @exercise_4_4_17_e -- 265:85-87
abbrev PuncturedCompactRatio := @exercise_4_4_17_f -- 265:88-90
abbrev ContinuousTrigonometricSeries := @exercise_4_4_18 -- 265:91-93
abbrev ConditionalConstantComparison := @exercise_4_4_19_a -- 265:94-97
abbrev PointwiseMajorantCorrection := @exercise_4_4_19_b_corrected -- 265:98-100
abbrev SummableUniformMajorantsRespectComparison := @p265_l98 -- 265:98-100
abbrev SeparateAbsoluteAndUniform := @exercise_4_4_20_a -- 265:101-104
abbrev TruncatedAlternatingSeriesSeparatesUniformNotions := @p265_l102 -- 265:102-104
abbrev UniformAbsoluteImpliesUniform := @exercise_4_4_20_b -- 266:3-5
abbrev AbsoluteUniformMajorant := @exercise_4_4_21 -- 266:6-8
abbrev UniformMonotoneTestExercise := @exercise_4_4_22 -- 266:9-10
abbrev SeriesContinuityExercise := @exercise_4_4_23 -- 266:11-12
abbrev SeriesIntegrationExercise := @exercise_4_4_25 -- 266:26-27
abbrev UniformPrefixRiemannLimit := @exercise_4_4_26_a -- 266:28-29
abbrev BoundedPrefixRiemannLimit := @exercise_4_4_26_b -- 266:28-29
abbrev SeriesDifferentiationExercise := @exercise_4_4_28 -- 266:61-62

end Trench.IntroductionToRealAnalysis.Chapter04
