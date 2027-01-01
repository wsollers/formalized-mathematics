import Trench.IntroductionToRealAnalysis.Chapter04.FunctionSums
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.RadiusLiminf
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Power series with real coefficients: radius, endpoint behaviour, division and
coefficients. These are the facts that Section 4.5 needs before the numbered results. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter04.PowerSums
open Filter Set Real Ordered FormalMultilinearSeries
open FunctionSums hiding exponential
open scoped Topology NNReal ENNReal
variable {a b : ℕ → ℝ} {c r ρ x : ℝ} {f g : ℝ → ℝ} {D : Set ℝ}

abbrev PowerSeriesTerms (a : ℕ → ℝ) (x : ℝ) (k : ℕ) : ℝ := a k*x^k
abbrev PowerConverges (a : ℕ → ℝ) (x : ℝ) : Prop := Conv (PowerSeriesTerms a x)
abbrev PowerAbsolutely (a : ℕ → ℝ) (x : ℝ) : Prop := Summable fun n => |PowerSeriesTerms a x n|
abbrev PowerConditional (a : ℕ → ℝ) (x : ℝ) : Prop := PowerConverges a x ∧ ¬PowerAbsolutely a x
abbrev PowerRadius (a : ℕ → ℝ) : ℝ≥0∞ := (ofScalars ℝ a).radius
abbrev CenteredTerms (a : ℕ → ℝ) (c : ℝ) (k : ℕ) (x : ℝ) : ℝ := PowerSeriesTerms a (x-c) k
abbrev ConvergenceSet (a : ℕ → ℝ) (c : ℝ) : Set ℝ := {x | PowerConverges a (x-c)}
abbrev RepresentsOn (a : ℕ → ℝ) (c : ℝ) (f : ℝ → ℝ) (D : Set ℝ) : Prop :=
  PointwiseSeriesOn (CenteredTerms a c) f D
abbrev AbsolutelyUniformOn (a : ℕ → ℝ) (c : ℝ) (D : Set ℝ) : Prop :=
  (∃ g, UniformSeriesOn (CenteredTerms a c) g D) ∧
  (∃ g, UniformSeriesOn (fun k x => |CenteredTerms a c k x|) g D) ∧
  ∀ x ∈ D, PowerAbsolutely a (x-c)

theorem PowerAbsolutely.converges (h : PowerAbsolutely a x) : PowerConverges a x :=
  ⟨_,(Summable.of_abs h).hasSum.tendsto_sum_nat⟩

lemma bounded (h : PowerConverges a x) : ∃ C, ∀ n, |a n| * |x|^n ≤ C := by
  obtain ⟨s,t⟩ := h
  obtain ⟨C,k⟩ := (vanish t).norm.bddAbove_range
  exact ⟨C,fun n => by simpa [abs_mul,abs_pow] using k (mem_range_self n)⟩

lemma onRadius (h : PowerConverges a x) : ENNReal.ofReal |x| ≤ PowerRadius a := by
  obtain ⟨C,k⟩ := bounded h
  rw [← Real.enorm_eq_ofReal_abs]
  exact le_radius_of_bound _ C fun n => by simpa [ofScalars_norm] using k n

lemma within (h : ENNReal.ofReal |x| < PowerRadius a) : PowerAbsolutely a x := by
  rw [← Real.enorm_eq_ofReal_abs] at h
  refine ((ofScalars ℝ a).summable_norm_mul_pow h).congr fun n => ?_
  rw [ofScalars_norm,coe_nnnorm,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_pow]

lemma inner {y : ℝ} (h : PowerConverges a y) (k : |x| < |y|) : PowerAbsolutely a x :=
  within (((ENNReal.ofReal_lt_ofReal_iff ((abs_nonneg _).trans_lt k)).mpr k).trans_le (onRadius h))

theorem rootRadius (a : ℕ → ℝ) : PowerRadius a =
    (limsup (fun n => ((‖a n‖₊^(1/(n:ℝ)):ℝ≥0):ℝ≥0∞)) atTop)⁻¹ := by
  have e (n : ℕ) : ‖ofScalars ℝ a n‖₊ = ‖a n‖₊ := NNReal.eq (ofScalars_norm ℝ a n)
  simpa only [e,inv_inv] using congrArg (·⁻¹) (ofScalars ℝ a).radius_inv_eq_limsup

theorem ratioRadius (a : ℕ → ℝ) {L : ℝ≥0∞}
    (h : Tendsto (fun n => ENNReal.ofReal |a (n+1)|/ENNReal.ofReal |a n|) atTop (𝓝 L)) :
    PowerRadius a = L⁻¹ :=
  ofScalars_radius_eq_inv_of_tendsto_ENNReal ℝ a (by simpa only [Real.norm_eq_abs] using h)

theorem domainRadius (a : ℕ → ℝ) :
    OrderedSum (PowerSeriesTerms a 0) (a 0) ∧
    PowerRadius a = sSup (ENNReal.ofReal '' {t : ℝ | PowerConverges a t}) ∧
    (∀ x : ℝ, ENNReal.ofReal |x| < PowerRadius a → PowerAbsolutely a x) ∧
    (∀ x : ℝ, PowerRadius a < ENNReal.ofReal |x| → ¬PowerConverges a x) := by
  refine ⟨?_,le_antisymm ?_ ?_,fun _ => within,fun x h k => h.not_ge (onRadius k)⟩
  · have := (hasSum_single (f := PowerSeriesTerms a 0) 0 fun n hn => by simp [hn]).tendsto_sum_nat
    simpa only [PowerSeriesTerms,pow_zero,mul_one] using! this
  · refine ENNReal.le_of_forall_nnreal_lt fun s h => le_sSup ⟨s,?_,ENNReal.ofReal_coe_nnreal⟩
    exact (within (by simpa using h)).converges
  · refine sSup_le ?_
    rintro _ ⟨t,h,rfl⟩
    exact (ENNReal.ofReal_le_ofReal (le_abs_self t)).trans (onRadius h)

lemma uniform (p : 0 ≤ ρ) (h : ENNReal.ofReal ρ < PowerRadius a) (hD : ∀ x ∈ D, |x-c| ≤ ρ) :
    AbsolutelyUniformOn a c D := by
  obtain ⟨u,v,w⟩ := majorant (F := CenteredTerms a c) (E := D) (M := fun n => |a n*ρ^n|)
    (fun n x hx => by
      simp only [abs_mul,abs_pow,abs_of_nonneg p]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hD x hx) _) (abs_nonneg _))
    (within (by rwa [abs_of_nonneg p]))
  exact ⟨⟨_,u⟩,⟨_,v⟩,fun x hx => (nonneg fun _ => abs_nonneg _).mp (w x hx)⟩

theorem trichotomy (a : ℕ → ℝ) (c : ℝ) :
    (PowerRadius a = 0 → ConvergenceSet a c = {c}) ∧
    (PowerRadius a = ⊤ → ∀ u v : ℝ, AbsolutelyUniformOn a c (Icc u v)) ∧
    (∀ r : ℝ, 0 < r → PowerRadius a = ENNReal.ofReal r →
      ∀ u v : ℝ, Icc u v ⊆ Ioo (c-r) (c+r) → AbsolutelyUniformOn a c (Icc u v)) := by
  refine ⟨fun h => ?_,fun h u v => ?_,fun r p h u v s => ?_⟩
  · ext x
    refine ⟨fun k => by_contra fun n => ?_,?_⟩
    · have l := onRadius (show PowerConverges a (x-c) from k)
      rw [h] at l
      exact l.not_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr (sub_ne_zero.mpr n)))
    · rintro rfl
      exact ⟨a 0,by rw [sub_self]; exact (domainRadius a).1⟩
  · exact uniform ((abs_nonneg (u-c)).trans (le_max_left _ |v-c|)) (by simp [h]) fun x hx =>
      abs_le_max_abs_abs (by linarith [hx.1]) (by linarith [hx.2])
  · rcases lt_or_ge v u with e|e
    · rw [Icc_eq_empty e.not_ge]
      exact uniform le_rfl (by simpa [h] using p) (by simp)
    have k {z : ℝ} (hz : z ∈ Icc u v) : |z-c| < r :=
      abs_lt.mpr ⟨by linarith [(s hz).1],by linarith [(s hz).2]⟩
    refine uniform ((abs_nonneg (u-c)).trans (le_max_left _ |v-c|)) ?_ fun x hx =>
      abs_le_max_abs_abs (by linarith [hx.1]) (by linarith [hx.2])
    rw [h,ENNReal.ofReal_lt_ofReal_iff p]
    exact max_lt (k ⟨le_rfl,e⟩) (k ⟨e,le_rfl⟩)

/-- Abel's theorem at an endpoint, and uniform convergence inside. -/
theorem continuousOn_domain (hf : RepresentsOn a c f (ConvergenceSet a c)) :
    ContinuousOn f (ConvergenceSet a c) := by
  intro x hx
  by_cases h : ∃ z ∈ ConvergenceSet a c, |x-c| < |z-c|
  · obtain ⟨z,hz,l⟩ := h
    obtain ⟨ρ,i,j⟩ := exists_between l
    have p := (abs_nonneg _).trans i.le
    have n : Icc (c-ρ) (c+ρ) ⊆ ConvergenceSet a c := fun y hy => (inner hz
      ((abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩ : |y-c| ≤ ρ).trans_lt j)).converges
    obtain ⟨g,hg⟩ := (uniform (a := a) (c := c) (D := Icc (c-ρ) (c+ρ)) p
      (((ENNReal.ofReal_lt_ofReal_iff (p.trans_lt j)).mpr j).trans_le (onRadius hz))
      fun y hy => abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩).1
    have k : ContinuousOn f (Icc (c-ρ) (c+ρ)) :=
      (continuousSum hg fun _ => by unfold CenteredTerms; fun_prop).congr fun y hy =>
        tendsto_nhds_unique (hf y (n hy)) (hg.tendsto_at hy)
    have m := abs_lt.mp i
    exact (k.continuousAt (Icc_mem_nhds (by linarith [m.1]) (by linarith [m.2]))).continuousWithinAt
  push Not at h
  rcases eq_or_ne x c with rfl|e
  · refine (continuousWithinAt_singleton (f := f) (x := x)).mono fun y hy => ?_
    have := h y hy
    rw [sub_self,abs_zero] at this
    exact sub_eq_zero.mp (abs_eq_zero.mp (this.antisymm (abs_nonneg _)))
  have e' := sub_ne_zero.mpr e
  rw [← continuousWithinAt_sdiff_self]
  let t := fun y => (y-c)/(x-c)
  have ht : Tendsto t (𝓝[ConvergenceSet a c \ {x}] x) (𝓝 1) := by
    have k : ContinuousAt t x := by unfold t; fun_prop
    simpa [t,e'] using k.tendsto.mono_left nhdsWithin_le_nhds
  have hl : ∀ᶠ y in 𝓝[ConvergenceSet a c \ {x}] x, t y < 1 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    refine lt_of_le_of_ne ((le_abs_self _).trans ?_) fun q => hy.2 ?_
    · rw [abs_div]; exact div_le_one_of_le₀ (h y hy.1) (abs_nonneg _)
    · have := (div_eq_one_iff_eq e').mp q
      exact (by linarith : y = x)
  have k := (Real.tendsto_tsum_powerSeries_nhdsWithin_lt (hf x hx)).comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,hl⟩)
  refine k.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hl,ht.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 1))]
    with y hy u v
  have q : y-c = t y*(x-c) := by unfold t; field_simp
  have s : PowerAbsolutely a (y-c) := inner hx (by
    rw [q,abs_mul]
    exact mul_lt_of_lt_one_left (abs_pos.mpr e') (abs_lt.mpr ⟨v,u⟩))
  refine Eq.trans (tsum_congr fun n => ?_)
    (tendsto_nhds_unique (Summable.of_abs s).hasSum.tendsto_sum_nat (hf y hy.1))
  simp only [CenteredTerms,PowerSeriesTerms]; rw [q,mul_pow]; ring

theorem zeroSeries : RepresentsOn a 0 f D ↔ ∀ y ∈ D, OrderedSum (fun k => a k*y^k) (f y) := by
  simp only [RepresentsOn,PointwiseSeriesOn,PointwiseLimitOn,CenteredTerms,PowerSeriesTerms,sub_zero,
    OrderedSum,FunctionPartialSum]

theorem absoluteInterior (h : RepresentsOn a 0 f (Ioo (-r) r)) {y : ℝ} (hy : y ∈ Ioo (-r) r) :
    PowerAbsolutely a y := by
  obtain ⟨z,i,j⟩ := exists_between (abs_lt.mpr hy)
  have p := (abs_nonneg _).trans i.le
  exact inner ⟨_,zeroSeries.mp h z ⟨by linarith [(abs_nonneg y).trans_lt (i.trans j)],j⟩⟩
    (by rwa [abs_of_nonneg p])

theorem jets (p : 0 < r) (h : RepresentsOn a 0 f (Ioo (-r) r)) :
    AnalyticAt ℝ f 0 ∧ ∀ m, iteratedDeriv m f 0 = m.factorial*a m := by
  have k : HasFPowerSeriesOnBall f (ofScalars ℝ a) 0 (ENNReal.ofReal r) := by
    refine ⟨ENNReal.le_of_forall_nnreal_lt fun s hs => ?_,ENNReal.ofReal_pos.mpr p,fun {y} hy => ?_⟩
    · have l : (s:ℝ) < r := by
        rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_lt_ofReal_iff p] at hs; exact hs
      simpa using onRadius (absoluteInterior h ⟨by linarith [s.coe_nonneg],l⟩).converges
    · rw [Metric.mem_eball,edist_zero_right,Real.enorm_eq_ofReal_abs,
        ENNReal.ofReal_lt_ofReal_iff p] at hy
      have l := (Summable.of_abs (absoluteInterior h (abs_lt.mp hy))).hasSum
      rw [tendsto_nhds_unique l.tendsto_sum_nat (zeroSeries.mp h y (abs_lt.mp hy))] at l
      simpa [ofScalars_apply_eq,smul_eq_mul,PowerSeriesTerms,mul_comm] using l
  refine ⟨k.analyticAt,fun m => ?_⟩
  have l := k.factorial_smul 1 m
  rw [ofScalars_apply_eq] at l
  simpa [iteratedDeriv,nsmul_eq_mul] using l.symm

def LongDivision (a b : ℕ → ℝ) (k : ℕ) : ℝ :=
  (a k-∑ j : Fin k, LongDivision a b j.val*b (k-j.val))/b 0
termination_by k
decreasing_by exact j.isLt

theorem divisionStep (a b : ℕ → ℝ) (k : ℕ) : LongDivision a b k =
    (a k-∑ j ∈ Finset.range k, LongDivision a b j*b (k-j))/b 0 := by
  rw [LongDivision,← Fin.sum_univ_eq_sum_range (fun j => LongDivision a b j*b (k-j))]

lemma divisionProduct (e : b 0 ≠ 0) (n : ℕ) :
    ∑ j ∈ Finset.range (n+1), LongDivision a b j*b (n-j) = a n := by
  rw [Finset.sum_range_succ,divisionStep a b n,Nat.sub_self,div_mul_cancel₀ _ e]; ring

lemma divisionBound {q A B : ℝ} (e : b 0 ≠ 0) (p : 0 < q) (ha : ∀ n, |a n| ≤ A*q^n)
    (hb : ∀ n, |b n| ≤ B*q^n) :
    ∃ K M : ℝ, 0 < M ∧ ∀ n, |LongDivision a b n| ≤ K*M^n := by
  have β := abs_pos.mpr e
  have hB : 0 < B := β.trans_le (by simpa using hb 0)
  have hA : 0 ≤ A := (abs_nonneg _).trans (by simpa using ha 0)
  let t := 1+B/|b 0|
  have ht : 0 < t := by positivity
  refine ⟨A/|b 0|,q*t,by positivity,fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have s : ∑ j ∈ Finset.range n, |LongDivision a b j * b (n-j)| ≤ A*q^n*(t^n-1) := by
      calc _ ≤ ∑ j ∈ Finset.range n, A/|b 0| * B*q^n*t^j := Finset.sum_le_sum fun j hj => by
            have l := Finset.mem_range.mp hj
            rw [abs_mul]
            refine (mul_le_mul (ih j l) (hb _) (abs_nonneg _) (by positivity)).trans_eq ?_
            rw [mul_pow,show n = j+(n-j) by omega,pow_add,Nat.add_sub_cancel_left]; ring
        _ = A*q^n*((∑ j ∈ Finset.range n, t^j)*(t-1)) := by
            rw [← Finset.mul_sum]; simp only [t]; ring
        _ = _ := by rw [geom_sum_mul]
    rw [divisionStep,abs_div,div_le_iff₀ β]
    calc _ ≤ |a n| + |∑ j ∈ Finset.range n, LongDivision a b j*b (n-j)| := abs_sub _ _
      _ ≤ A*q^n+A*q^n*(t^n-1) :=
          add_le_add (ha n) ((Finset.abs_sum_le_sum_abs _ _).trans s)
      _ = _ := by rw [mul_pow]; field_simp; ring

lemma scaledBound (p : 0 < r) (h : PowerConverges a r) : ∃ A, ∀ n, |a n| ≤ A*(r⁻¹)^n := by
  obtain ⟨A,k⟩ := bounded h
  refine ⟨A,fun n => ?_⟩
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (pow_pos p n)]
  simpa [abs_of_pos p] using k n

def unit (n : ℕ) : ℝ := if n = 0 then 1 else 0
lemma unitSum (x : ℝ) : OrderedSum (PowerSeriesTerms unit x) 1 := by
  have := (hasSum_single (f := PowerSeriesTerms unit x) 0
    fun n hn => by simp [unit,hn]).tendsto_sum_nat
  simpa only [PowerSeriesTerms,unit,if_true,pow_zero,mul_one] using! this

lemma quotientValue (e : b 0 ≠ 0) (p : 0 < r) (ha : PowerConverges a r) (hb : PowerConverges b r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ ∀ y ∈ Ioo (-δ) δ, ∀ A B : ℝ, OrderedSum (PowerSeriesTerms a y) A →
      OrderedSum (PowerSeriesTerms b y) B →
      ∃ C, OrderedSum (PowerSeriesTerms (LongDivision a b) y) C ∧ C*B = A := by
  obtain ⟨A,i⟩ := scaledBound p ha
  obtain ⟨B,j⟩ := scaledBound p hb
  obtain ⟨K,M,hM,k⟩ := divisionBound e (inv_pos.mpr p) i j
  refine ⟨min r M⁻¹,by positivity,min_le_left _ _,fun y hy A B hA hB => ?_⟩
  have l := abs_lt.mpr hy
  have m : M*|y| < 1 := by
    have := mul_lt_mul_of_pos_left (lt_min_iff.mp l).2 hM
    rwa [mul_inv_cancel₀ hM.ne'] at this
  have q : |y| < |r| := by rw [abs_of_pos p]; exact (lt_min_iff.mp l).1
  have sc : PowerAbsolutely (LongDivision a b) y := by
    refine .of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_)
      ((summable_geometric_of_lt_one (by positivity) m).mul_left K)
    rw [abs_mul,abs_pow,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (k n) (by positivity)
  have v := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
    (f := PowerSeriesTerms (LongDivision a b) y) (g := PowerSeriesTerms b y) sc (inner hb q)
  have w (n : ℕ) : ∑ j ∈ Finset.range (n+1),
      PowerSeriesTerms (LongDivision a b) y j*PowerSeriesTerms b y (n-j) = PowerSeriesTerms a y n := by
    rw [PowerSeriesTerms,← divisionProduct (a := a) e n,Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [show y^n = y^j*y^(n-j) by
      rw [← pow_add,Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]
    simp only [PowerSeriesTerms]; ring
  have val {u : ℕ → ℝ} {s : ℝ} (h : PowerAbsolutely u y) (t : OrderedSum (PowerSeriesTerms u y) s) :
      ∑' n, PowerSeriesTerms u y n = s :=
    tendsto_nhds_unique (Summable.of_abs h).hasSum.tendsto_sum_nat t
  rw [tsum_congr w,val (inner ha q) hA,val (inner hb q) hB] at v
  exact ⟨_,(Summable.of_abs sc).hasSum.tendsto_sum_nat,v⟩

theorem quotient (p : 0 < r) (hf : RepresentsOn a 0 f (Ioo (-r) r))
    (hg : RepresentsOn b 0 g (Ioo (-r) r)) (e : b 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ (∀ y ∈ Ioo (-δ) δ, g y ≠ 0) ∧
      RepresentsOn (LongDivision a b) 0 (fun t => f t/g t) (Ioo (-δ) δ) := by
  have m : r/2 ∈ Ioo (-r) r := ⟨by linarith,by linarith⟩
  have cf : PowerConverges a (r/2) := ⟨_,zeroSeries.mp hf _ m⟩
  have cg : PowerConverges b (r/2) := ⟨_,zeroSeries.mp hg _ m⟩
  obtain ⟨δ,i,j,k⟩ := quotientValue e (half_pos p) cf cg
  obtain ⟨η,l,n,o⟩ := quotientValue e (half_pos p) ⟨1,unitSum _⟩ cg
  have sub {y : ℝ} (h : y ∈ Ioo (-(min δ η)) (min δ η)) :
      y ∈ Ioo (-δ) δ ∧ y ∈ Ioo (-η) η ∧ y ∈ Ioo (-r) r := by
    have h := abs_lt.mpr h
    exact ⟨abs_lt.mp (h.trans_le (min_le_left _ _)),abs_lt.mp (h.trans_le (min_le_right _ _)),
      abs_lt.mp (by linarith [min_le_left δ η])⟩
  have nz {y : ℝ} (h : y ∈ Ioo (-(min δ η)) (min δ η)) : g y ≠ 0 := by
    obtain ⟨C,_,t⟩ := o y (sub h).2.1 1 (g y) (unitSum y) (zeroSeries.mp hg y (sub h).2.2)
    exact right_ne_zero_of_mul (t ▸ one_ne_zero)
  refine ⟨min δ η,lt_min i l,(min_le_left _ _).trans (by linarith),fun y => nz,
    zeroSeries.mpr fun y h => ?_⟩
  obtain ⟨C,s,t⟩ := k y (sub h).1 (f y) (g y) (zeroSeries.mp hf y (sub h).2.2)
    (zeroSeries.mp hg y (sub h).2.2)
  rw [← eq_div_iff (nz h)] at t
  exact t ▸ s

abbrev evenSlots (u : ℕ → ℝ) (k : ℕ) : ℝ := if k%2 = 0 then u (k/2) else 0
def exponential (k : ℕ) : ℝ := 1/(k.factorial:ℝ)
def sine (k : ℕ) : ℝ := if k%2 = 1 then (-1:ℝ)^(k/2)/(k.factorial:ℝ) else 0
def cosine (k : ℕ) : ℝ := if k%2 = 0 then (-1:ℝ)^(k/2)/(k.factorial:ℝ) else 0
def quadratic (A B C : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then A else if k = 1 then B else if k = 2 then C else 0
abbrev tangentCoeffs := LongDivision sine cosine

theorem exponentialSeries (D : Set ℝ) : RepresentsOn exponential 0 exp D :=
  zeroSeries.mpr fun x _ => by
    rw [Real.exp_eq_exp_ℝ]
    simpa [exponential,div_eq_inv_mul] using (NormedSpace.expSeries_div_hasSum_exp x).tendsto_sum_nat

lemma evenOdd {u : ℕ → ℝ} {s t : ℝ} (h : HasSum (fun k => u (2*k)) s)
    (k : HasSum (fun k => u (2*k+1)) t) : OrderedSum u (s+t) :=
  (h.even_add_odd k).tendsto_sum_nat

theorem sineSeries (D : Set ℝ) : RepresentsOn sine 0 sin D := zeroSeries.mpr fun x _ => by
  rw [← zero_add (sin x)]
  refine evenOdd (by simp [sine,hasSum_zero]) ((Real.hasSum_sin x).congr_fun fun k => ?_)
  rw [sine,if_pos (by omega),show (2*k+1)/2 = k by omega]; ring

theorem cosineSeries (D : Set ℝ) : RepresentsOn cosine 0 cos D := zeroSeries.mpr fun x _ => by
  rw [← add_zero (cos x)]
  refine evenOdd ((Real.hasSum_cos x).congr_fun fun k => ?_)
    (by simp [cosine,hasSum_zero,Nat.add_mod])
  rw [cosine,if_pos (by omega),show 2*k/2 = k by omega]; ring

theorem quadraticSeries (A B C : ℝ) (D : Set ℝ) :
    RepresentsOn (quadratic A B C) 0 (fun x => A+B*x+C*x^2) D := zeroSeries.mpr fun x _ => by
  have h := (hasSum_sum_of_ne_finset_zero (f := fun k => quadratic A B C k*x^k)
    (s := Finset.range 3) fun k hk => by
      have : ¬k < 3 := by simpa using hk
      rw [quadratic,if_neg (by omega),if_neg (by omega),if_neg (by omega),zero_mul]).tendsto_sum_nat
  simpa [Finset.sum_range_succ,quadratic] using h

theorem tangent :
    (∃ δ : ℝ, 0 < δ ∧ (∀ x ∈ Ioo (-δ) δ, cos x ≠ 0) ∧ RepresentsOn tangentCoeffs 0 tan (Ioo (-δ) δ)) ∧
    tangentCoeffs 0 = 0 ∧ tangentCoeffs 1 = 1 ∧ tangentCoeffs 2 = 0 ∧
    tangentCoeffs 3 = 1/3 ∧ tangentCoeffs 4 = 0 ∧ tangentCoeffs 5 = 2/15 := by
  constructor
  · obtain ⟨δ,p,_,n,h⟩ := quotient one_pos (sineSeries _) (cosineSeries _) (by simp [cosine])
    exact ⟨δ,p,n,by simpa only [← tan_eq_sin_div_cos] using h⟩
  have s (k : ℕ) : tangentCoeffs k = _ := divisionStep sine cosine k
  have h0 : tangentCoeffs 0 = 0 := by rw [s]; simp [sine]
  have h1 : tangentCoeffs 1 = 1 := by rw [s]; norm_num [Finset.sum_range_succ,h0,sine,cosine]
  have h2 : tangentCoeffs 2 = 0 := by
    rw [s]; norm_num [Finset.sum_range_succ,h0,h1,sine,cosine]
  have h3 : tangentCoeffs 3 = 1/3 := by
    rw [s]; norm_num [Finset.sum_range_succ,h0,h1,h2,sine,cosine,Nat.factorial]
  have h4 : tangentCoeffs 4 = 0 := by
    rw [s]; norm_num [Finset.sum_range_succ,h0,h1,h2,h3,sine,cosine,Nat.factorial]
  refine ⟨h0,h1,h2,h3,h4,?_⟩
  rw [s]; norm_num [Finset.sum_range_succ,h0,h1,h2,h3,h4,sine,cosine,Nat.factorial]

theorem doubleSine : sin 0 = 0 ∧ (2:ℝ)*cos 0 = 2 ∧
    RepresentsOn (fun k => 2*cosine k) 0 (fun x => 2*cos x) univ ∧
    (∀ x : ℝ, sin x ≠ 0 → sin (2*x)/sin x = 2*cos x) ∧
    RepresentsOn (fun k => 2*cosine k) 0 (fun x => sin (2*x)/sin x) (Ioo (-π) π \ {0}) := by
  have h : RepresentsOn (fun k => 2*cosine k) 0 (fun x => 2*cos x) univ :=
    zeroSeries.mpr fun x _ => by
      simpa only [OrderedSum,mul_assoc,Finset.mul_sum] using
        (zeroSeries.mp (cosineSeries univ) x trivial).const_mul 2
  have k (x : ℝ) (e : sin x ≠ 0) : sin (2*x)/sin x = 2*cos x := by
    rw [sin_two_mul,div_eq_iff e]; ring
  refine ⟨sin_zero,by simp,h,k,zeroSeries.mpr fun x hx => ?_⟩
  rw [k x]
  · exact zeroSeries.mp h x trivial
  · intro z
    exact hx.2 ((sin_eq_zero_iff_of_lt_of_lt hx.1.1 hx.1.2).mp z)

theorem gaussian : AnalyticAt ℝ (fun x : ℝ => exp (-(x^2))) 0 ∧
    (∀ m : ℕ, iteratedDeriv m (fun x : ℝ => exp (-(x^2))) 0/(m.factorial:ℝ) =
      evenSlots (fun n => (-1:ℝ)^n/(n.factorial:ℝ)) m) ∧
    ∀ x : ℝ, OrderedSum (fun n : ℕ => (-1:ℝ)^n*x^(2*n)/(n.factorial:ℝ)) (exp (-(x^2))) := by
  have s (x : ℝ) : HasSum (fun n : ℕ => (-1:ℝ)^n*x^(2*n)/(n.factorial:ℝ)) (exp (-(x^2))) := by
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp (-(x^2))).congr_fun fun n => ?_
    rw [neg_pow (x^2),pow_mul]
  have h : RepresentsOn (evenSlots fun n => (-1:ℝ)^n/(n.factorial:ℝ)) 0
      (fun x => exp (-(x^2))) (Ioo (-1) 1) := zeroSeries.mpr fun x _ => by
    rw [← add_zero (exp _)]
    refine evenOdd ((s x).congr_fun fun n => ?_) (by simp [hasSum_zero,Nat.add_mod])
    simp; ring
  obtain ⟨p,q⟩ := jets one_pos h
  exact ⟨p,fun m => by rw [q,mul_div_cancel_left₀ _ (by positivity)],fun x => (s x).tendsto_sum_nat⟩

abbrev InverseDiagonal (k : ℕ) : ℝ := if k = 0 then 0 else 1/(k:ℝ)^k

theorem inverseDiagonal :
    ConvergenceSet InverseDiagonal 0 = univ ∧ ∀ x, PowerAbsolutely InverseDiagonal x := by
  have h (x : ℝ) : PowerAbsolutely InverseDiagonal x := by
    obtain ⟨N,hN⟩ := exists_nat_ge (2*|x|)
    refine .of_norm_bounded_eventually_nat (g := fun n => (1/2:ℝ)^n)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)) ?_
    filter_upwards [eventually_ge_atTop (N+1)] with n hn
    have p : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
    have q : 2*|x| ≤ n := hN.trans (by exact_mod_cast (by omega : N ≤ n))
    rw [Real.norm_eq_abs,abs_abs,PowerSeriesTerms,InverseDiagonal,if_neg (by omega),
      one_div_mul_eq_div,← div_pow,abs_pow,abs_div,abs_of_pos p]
    exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ p).mpr (by linarith)) n
  exact ⟨eq_univ_of_forall fun x => (h (x-0)).converges,h⟩

theorem logSeries (x : ℝ) : Conv (fun n => log (next n)*x^(n+2)) ↔ |x| < 1 := by
  constructor
  · rintro ⟨s,t⟩
    by_contra h
    push Not at h
    refine (log_pos (by norm_num : (1:ℝ) < 2)).not_ge (ge_of_tendsto (vanish t).norm
      (.of_forall fun n => ?_) |>.trans_eq norm_zero)
    have k : log 2 ≤ log (next n) := log_le_log (by norm_num) (by simp [next])
    rw [Real.norm_eq_abs,abs_mul,abs_pow]
    exact (k.trans (le_abs_self _)).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_pow₀ h))
  · intro h
    have s := (summable_nat_add_iff 2).mpr
      (summable_norm_pow_mul_geometric_of_norm_lt_one 1 (by simpa using h : ‖x‖ < 1))
    refine ⟨_,(Summable.of_norm_bounded s fun n => ?_).hasSum.tendsto_sum_nat⟩
    have p : (1:ℝ) ≤ next n := by simp [next]; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    simp only [pow_one,norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_of_nonneg (log_nonneg p)]
    exact ((log_le_sub_one_of_pos (by linarith)).trans (by linarith)).trans (le_abs_self _)

lemma radiusOf {v : ℕ → ℝ} (R : ℝ) (p : 0 < R) (hv : ∀ n, 0 < |v n|)
    (h : Tendsto (fun n => |v n|/|v (n+1)|) atTop (𝓝 1)) :
    PowerRadius (fun n => v n/R^n) = ENNReal.ofReal R := by
  lift R to ℝ≥0 using p.le
  rw [ENNReal.ofReal_coe_nnreal]
  have p : (0:ℝ) < R := p
  refine ofScalars_radius_eq_of_tendsto ℝ _ (NNReal.coe_pos.mp p).ne' ?_
  have k := h.mul_const (R:ℝ)
  rw [one_mul] at k
  refine k.congr fun n => ?_
  have := hv n; have := hv (n+1)
  simp only [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos p,Nat.succ_eq_add_one]
  rw [pow_succ]
  field_simp

/-- All five kinds of behaviour at the two ends of an interval of convergence. -/
theorem endpoints (R : ℝ) (p : 0 < R) :
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerAbsolutely a (-R) ∧ PowerAbsolutely a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ ¬PowerConverges a (-R) ∧ PowerConditional a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerConditional a (-R) ∧ ¬PowerConverges a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ PowerConditional a (-R) ∧ PowerConditional a R) ∧
    (∃ a, PowerRadius a = ENNReal.ofReal R ∧ ¬PowerConverges a (-R) ∧ ¬PowerConverges a R) := by
  have right (v : ℕ → ℝ) : PowerSeriesTerms (fun n => v n/R^n) R = v := by
    ext n; simp only [PowerSeriesTerms]; field_simp
  have left (v : ℕ → ℝ) : PowerSeriesTerms (fun n => v n/R^n) (-R) = alternating v := by
    ext n; simp only [PowerSeriesTerms,alternating]; rw [neg_pow]; field_simp
  have ax (v : ℕ → ℝ) (n : ℕ) : |alternating v n| = |v n| := by simp [abs_mul,abs_pow]
  have q : Tendsto (fun n => index (n+1)/index n) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_inv_atTop_zero.comp indexTop)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    have := indexPos n
    simp only [index,Function.comp_apply] at *; push_cast; field_simp
  let h := fun n => 1/index n
  have ha (n) : |h n| = h n := abs_of_pos (one_div_pos.mpr (indexPos n))
  have hm : Antitone h := fun m n l => one_div_le_one_div_of_le (indexPos m) (by simpa [index] using l)
  have h0 : Tendsto h atTop (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp indexTop).congr fun n => ?_
    simp only [h,one_div,Function.comp_apply]
  have hr {v : ℕ → ℝ} (e : ∀ n, |v n| = h n) : PowerRadius (fun n => v n/R^n) = ENNReal.ofReal R :=
    radiusOf R p (fun n => by rw [e]; exact one_div_pos.mpr (indexPos n))
      (q.congr fun n => by rw [e,e]; simp only [h]; field_simp)
  have nabs {v : ℕ → ℝ} (e : ∀ n, |v n| = h n) : ¬Summable fun n => |v n| := by
    simp_rw [e]; exact fun s => harmonic ((nonneg fun n => (one_div_pos.mpr (indexPos n)).le).mpr s)
  have alt : Conv (alternating h) := (leibniz hm h0).imp fun _ t => t.1
  have twice (v : ℕ → ℝ) : alternating (alternating v) = v := by
    ext n; simp only [alternating]; rw [← mul_assoc,← mul_pow]; norm_num
  refine ⟨⟨fun n => h n^2/R^n,?_,?_,?_⟩,⟨fun n => alternating h n/R^n,hr fun n => by rw [ax,ha],?_,?_,?_⟩,
    ⟨fun n => h n/R^n,hr ha,⟨?_,?_⟩,?_⟩,?_,⟨fun n => 1/R^n,?_,?_,?_⟩⟩
  · refine radiusOf R p (fun n => by have := indexPos n; simp only [h]; positivity) ?_
    have := q.pow 2
    rw [one_pow] at this
    refine this.congr fun n => ?_
    have := indexPos n; have := indexPos (n+1)
    simp only [h,abs_pow]; rw [abs_of_pos (by positivity),abs_of_pos (by positivity)]; field_simp
  · unfold PowerAbsolutely; rw [left]; simp_rw [ax]
    exact (absolute.mp ((nonneg fun _ => abs_nonneg _).mpr
      ((nonneg fun n => by positivity).mp ((witnessConv 2).mpr (by norm_num))).abs)).abs
  · unfold PowerAbsolutely; rw [right]
    exact ((nonneg fun n => by positivity).mp ((witnessConv 2).mpr (by norm_num))).abs
  · unfold PowerConverges; rw [left,twice]; exact harmonic
  · unfold PowerConverges; rw [right]; exact alt
  · unfold PowerAbsolutely; rw [right]; exact nabs fun n => by rw [ax,ha]
  · unfold PowerConverges; rw [left]; exact alt
  · unfold PowerAbsolutely; rw [left]; exact nabs fun n => by rw [ax,ha]
  · unfold PowerConverges; rw [right]; exact harmonic
  · let σ : ℕ → ℝ := fun n => if n%4 < 2 then 1 else -1
    have sa (n) : |σ n| = 1 := by simp only [σ]; split_ifs <;> simp
    let v := fun n => σ n*h n
    have va (n) : |v n| = h n := by simp only [v]; rw [abs_mul,sa,ha,one_mul]
    have b (n : ℕ) : ∑ i ∈ Finset.range n, σ i =
        if n%4 = 0 then 0 else if n%4 = 2 then 2 else 1 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]; simp only [σ]
        have : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
        rcases this with e|e|e|e <;> simp [e,Nat.add_mod] <;> norm_num
    have b' (n : ℕ) : ∑ i ∈ Finset.range n, alternating σ i =
        if n%4 = 1 then 1 else if n%4 = 3 then -1 else 0 := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,ih]; simp only [σ,alternating]
        have : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
        have even (l : n%2 = 0) : (-1:ℝ)^n = 1 := (Nat.even_iff.mpr l).neg_one_pow
        have odd (l : n%2 = 1) : (-1:ℝ)^n = -1 := (Nat.odd_iff.mpr l).neg_one_pow
        rcases this with e|e|e|e
        · rw [even (by omega)]; simp [e,Nat.add_mod]
        · rw [odd (by omega)]; simp [e,Nat.add_mod]
        · rw [even (by omega)]; simp [e,Nat.add_mod]
        · rw [odd (by omega)]; simp [e,Nat.add_mod]
    refine ⟨fun n => v n/R^n,hr va,⟨?_,?_⟩,?_,?_⟩
    · unfold PowerConverges; rw [left]
      have := dirichlet (a := alternating σ) (M := 2) hm h0 fun n => by
        rw [b']; split_ifs <;> norm_num
      simpa only [alternating,v,mul_assoc] using this
    · unfold PowerAbsolutely; rw [left]; exact nabs fun n => by rw [ax,va]
    · unfold PowerConverges; rw [right]
      exact dirichlet (M := 2) hm h0 fun n => by rw [b]; split_ifs <;> norm_num
    · unfold PowerAbsolutely; rw [right]; exact nabs va
  · exact radiusOf R p (by simp) (by simp)
  · unfold PowerConverges; rw [left (fun _ => 1)]
    rintro ⟨s,t⟩
    have := (vanish t).norm
    simp at this
  · unfold PowerConverges; rw [right (fun _ => 1)]
    rintro ⟨s,t⟩
    have := vanish t
    simp at this

lemma rootScale {C q : ℝ} (hC : 0 < C) :
    Tendsto (fun n : ℕ => ((C^(1/(n:ℝ))*q:ℝ):EReal)) atTop (𝓝 (q:EReal)) := by
  have t := ((continuousAt_const_rpow hC.ne').tendsto.comp
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).mul_const q
  rw [rpow_zero,one_mul] at t
  exact (continuous_coe_real_ereal.tendsto _).comp t

lemma rootPower {C q : ℝ} (hC : 0 ≤ C) (hq : 0 ≤ q) {n : ℕ} (h : n ≠ 0) :
    (C*q^n)^(1/(n:ℝ)) = C^(1/(n:ℝ))*q := by
  rw [mul_rpow hC (by positivity),one_div,pow_rpow_inv_natCast hq h]

/-- Growth of roots lies between the extreme growth ratios. -/
theorem rootRatio (u : ℕ → ℝ) (h : ∀ᶠ n in atTop, u n ≠ 0) :
    lower (fun n => |u (n+1)/u n|) ≤ lower (fun n => |u n|^(1/(n:ℝ))) ∧
    upper (fun n => |u n|^(1/(n:ℝ))) ≤ upper (fun n => |u (n+1)/u n|) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  constructor
  · refine EReal.ge_of_forall_gt_iff_ge.mp fun q hq => ?_
    rcases le_or_gt q 0 with z|z
    · refine le_liminf_of_le (by isBoundedDefault) (.of_forall fun n => ?_)
      exact EReal.coe_le_coe_iff.mpr (z.trans (by positivity))
    obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_lt_of_lt_liminf hq)
    let m := max M N
    have k (n : ℕ) (hn : m ≤ n) : |u m|/q^m*q^n ≤ |u n| := by
      induction n, hn using Nat.le_induction with
      | base => rw [div_mul_cancel₀ _ (pow_pos z _).ne']
      | succ n hn ih =>
        have l := EReal.coe_lt_coe_iff.mp (hM n ((le_max_left _ _).trans hn))
        change q < |u (n+1)/u n| at l
        rw [abs_div,lt_div_iff₀ (abs_pos.mpr (hN n ((le_max_right _ _).trans hn)))] at l
        rw [pow_succ,← mul_assoc,mul_comm _ q]
        exact (mul_le_mul_of_nonneg_left ih z.le).trans l.le
    have c : 0 < |u m|/q^m := div_pos (abs_pos.mpr (hN m (le_max_right _ _))) (pow_pos z _)
    rw [← (rootScale (q := q) c).liminf_eq]
    refine liminf_le_liminf ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    rw [EReal.coe_le_coe_iff,← rootPower c.le z.le (by omega)]
    exact rpow_le_rpow (by positivity) (k n (by omega)) (by positivity)
  · refine EReal.le_of_forall_lt_iff_le.mp fun q hq => ?_
    obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hq)
    let m := max M N
    have z : 0 < q := (abs_nonneg _).trans_lt (EReal.coe_lt_coe_iff.mp (hM m (le_max_left _ _)))
    have k (n : ℕ) (hn : m ≤ n) : |u n| ≤ |u m|/q^m*q^n := by
      induction n, hn using Nat.le_induction with
      | base => rw [div_mul_cancel₀ _ (pow_pos z _).ne']
      | succ n hn ih =>
        have l := EReal.coe_lt_coe_iff.mp (hM n ((le_max_left _ _).trans hn))
        change |u (n+1)/u n| < q at l
        rw [abs_div,div_lt_iff₀ (abs_pos.mpr (hN n ((le_max_right _ _).trans hn)))] at l
        rw [pow_succ,← mul_assoc,mul_comm _ q]
        exact l.le.trans (mul_le_mul_of_nonneg_left ih z.le)
    have c : 0 < |u m|/q^m := div_pos (abs_pos.mpr (hN m (le_max_right _ _))) (pow_pos z _)
    rw [← (rootScale (q := q) c).limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop (m+1)] with n hn
    rw [EReal.coe_le_coe_iff,← rootPower c.le z.le (by omega)]
    exact rpow_le_rpow (abs_nonneg _) (k n (by omega)) (by positivity)

end Trench.IntroductionToRealAnalysis.Chapter04.PowerSums
