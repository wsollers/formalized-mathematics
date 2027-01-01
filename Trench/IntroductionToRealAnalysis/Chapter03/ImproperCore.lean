import Trench.IntroductionToRealAnalysis.Chapter03.RiemannAlgebra
import Trench.IntroductionToRealAnalysis.Chapter02.RealFunctions
import Trench.IntroductionToRealAnalysis.Chapter04.PowerFunctions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
The fundamental theorem of calculus, improper integrals, step functions and
limits under the integral sign for the Riemann integral of this chapter.
-/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter03.Darboux
open Set Filter MeasureTheory Real Chapter02.RealFunctions
open Chapter04.PowerFunctions (PW UC uniformlyEps)
open Chapter04.RealSequences (Lim conv)
open scoped Topology ENNReal Interval
variable {a b c d x y m M v ε L p : ℝ} {f g F G : ℝ → ℝ} {s I : Set ℝ} {l : Filter ℝ}

/-! ### The fundamental theorem -/

theorem incrementTag (h : ContinuousOn F (Icc a b)) (k : InteriorD F f a b)
    (p : Part a b) : p.tag f (F b-F a) := by
  induction p with
  | point => exact sub_self _
  | cell e =>
    obtain ⟨x,hx,t⟩ := meanValue e h k
    exact ⟨x,Ioo_subset_Icc_self hx,t⟩
  | join p q i j =>
    refine ⟨_,_,i (h.mono (Icc_subset_Icc_right q.le)) fun x u => k x ⟨u.1,u.2.trans_le q.le⟩,
      j (h.mono (Icc_subset_Icc_left p.le)) fun x u => k x ⟨p.le.trans_lt u.1,u.2⟩,?_⟩
    ring

theorem evaluate (h : ContinuousOn F (Icc a b)) (k : InteriorD F f a b)
    (i : RI f a b) : area f a b = F b - F a := by
  rw [i.integral]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le i.1 h k i.integrable

theorem primitive (e : a ≤ b) (h : ContinuousOn f (Icc a b))
    (k : ∀ t ∈ Icc a b, HasDerivAt F (f t) t) : area f a b = F b-F a :=
  evaluate (fun t i => (k t i).continuousAt.continuousWithinAt)
    (fun t i => k t (Ioo_subset_Icc_self i)) (continuousRI e h)

theorem continuousLocal (i : s.OrdConnected) (h : ContinuousOn f s) : LocalOn f s :=
  fun _ j _ k e => continuousRI e (h.mono (i.out j k))

theorem everywhere (h : Continuous f) (k : ∀ t, HasDerivAt F (f t) t) (a b : ℝ) :
    area f a b = F b-F a := by
  rw [(continuousLocal ordConnected_univ h.continuousOn).integral (mem_univ a) (mem_univ b)]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => k t) (h.intervalIntegrable a b)

theorem squareArea : area (fun t => t^2) 0 1 = 1/3 := by
  rw [continuousBridge zero_le_one (by fun_prop),integral_pow]; norm_num

theorem areaLipschitz (h : RI f a b) (hc : c ∈ Icc a b) :
    ∃ K : ℝ, 0 < K ∧ ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |area f c x-area f c y| ≤ K*|x-y| := by
  obtain ⟨K,k,w⟩ := absoluteBound h.2.1
  refine ⟨K,k,fun x i y j => ?_⟩
  rw [h.localOn.split hc j i,add_sub_cancel_left,h.localOn.integral j i]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := f) fun t q =>
    w t (ordConnected_Icc.uIcc_subset j i (uIoc_subset_uIcc q))

theorem limitOfLe {l : Filter ℝ} (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, |f t-x| ≤ ε) :
    Tendsto f l (𝓝 x) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.mpr fun ε i => by
    simpa [Real.dist_eq] using h ε i

theorem LocalOn.derivative (o : s.OrdConnected) (h : LocalOn f s) (hc : c ∈ s) (hx : x ∈ s)
    (k : ContinuousWithinAt f s x) : HasDerivWithinAt (area f c) (f x) s x := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε u
  obtain ⟨δ,d,w⟩ := Metric.continuousWithinAt_iff.mp k ε u
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x d)]
    with y i j
  have e : area f c y-area f c x-(y-x)•f x = ∫ t in x..y, (f t-f x) := by
    rw [h.split hc hx i,h.integral hx i,intervalIntegral.integral_sub (h.integrable hx i)
      intervalIntegrable_const,intervalIntegral.integral_const]; ring
  rw [e]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun t q => ?_
  have q := uIoc_subset_uIcc q
  refine (w (o.uIcc_subset hx i q) ?_).le
  rw [Real.dist_eq]
  rw [Metric.mem_ball,Real.dist_eq,abs_sub_comm] at j
  exact (abs_sub_left_of_mem_uIcc q).trans_lt (by rwa [abs_sub_comm])

theorem areaDerivativeAt (h : RI f a b) (hc : c ∈ Icc a b) :
    ContinuousOn (area f c) (Icc a b) ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f c) (f x) (Icc a b) x := by
  refine ⟨?_,fun x i k => h.localOn.derivative ordConnected_Icc hc i k⟩
  obtain ⟨K,k,w⟩ := areaLipschitz h hc
  exact (LipschitzOnWith.of_dist_le_mul (K := ⟨K,k.le⟩) fun x i y j => by
    simpa [Real.dist_eq] using! w x i y j).continuousOn

theorem areaDerivative (h : RI f a b) :
    ContinuousOn (area f a) (Icc a b) ∧ ∀ x ∈ Icc a b, ContinuousWithinAt f (Icc a b) x →
      HasDerivWithinAt (area f a) (f x) (Icc a b) x :=
  areaDerivativeAt h (left_mem_Icc.mpr h.1)

theorem areaPrimitive (h : ContinuousOn f (Icc a b)) (i : c ∈ Icc a b) :
    DerivativesOn (area f c) f (Icc a b) :=
  fun x j => (areaDerivativeAt (continuousRI (i.1.trans i.2) h) i).2 x j (h x j)

theorem logArea (h : 0 < a) (k : 0 < b) : area (fun x => 1/x) a b = log b-log a := by
  have C : ContinuousOn (fun x : ℝ => 1/x) (Ioi 0) :=
    continuousOn_const.div continuousOn_id fun x i => (ne_of_gt i)
  rw [(continuousLocal ordConnected_Ioi C).integral h k,integral_one_div_of_pos h k,
    log_div k.ne' h.ne']

/-! ### Improper integrals -/

def Ray (f : ℝ → ℝ) (a : ℝ) := ∀ b, a ≤ b → RI f a b
def HasTail (f : ℝ → ℝ) (a L : ℝ) := Ray f a ∧ Tendsto (area f a) atTop (𝓝 L)
def HasHead (f : ℝ → ℝ) (b L : ℝ) :=
  (∀ a, a ≤ b → RI f a b) ∧ Tendsto (fun t => area f t b) atBot (𝓝 L)
def AtRight (f : ℝ → ℝ) (a b L : ℝ) :=
  a < b ∧ (∀ x ∈ Ico a b, RI f a x) ∧ Tendsto (area f a) (𝓝[<] b) (𝓝 L)
def AtLeft (f : ℝ → ℝ) (a b L : ℝ) :=
  a < b ∧ (∀ x ∈ Ioc a b, RI f x b) ∧ Tendsto (fun x => area f x b) (𝓝[>] a) (𝓝 L)

theorem Ray.localOn (h : Ray f a) : LocalOn f (Ici a) :=
  fun _ i y j e => (h y j).part i e le_rfl

theorem Ray.split (h : Ray f a) (i : a ≤ b) (j : b ≤ c) :
    area f a c = area f a b + area f b c :=
  h.localOn.split self_mem_Ici i (i.trans j)

theorem endpointFree (e : a < b) (h : Bd f a b) (k : ∀ x ∈ Ico a b, RI f a x) :
    RI f a b ∧ AtRight f a b (area f a b) := by
  obtain ⟨_,v,w,_,r⟩ := exhaust e
  have V (n) : a ≤ v n := ((w n).1.trans (w n).2.1).le
  have H := (exhaustion h (u := fun _ => a) (fun n => ⟨le_rfl,V n,(w n).2.2.le⟩)
    tendsto_const_nhds r fun n => k _ ⟨V n,(w n).2.2⟩).1
  refine ⟨H,e,k,?_⟩
  have := (areaDerivative H).1 b (right_mem_Icc.mpr e.le)
  exact this.tendsto.mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT e))

def EndpointLaw (F : ℝ → ℝ) (s : Set ℝ) (l : Filter ℝ) :=
  (∀ L, Tendsto F l (𝓝 L) ↔ IsLUB (F '' s) L) ∧
  (¬ BddAbove (F '' s) → Tendsto F l atTop) ∧
  ∀ (u : ℕ → ℝ), Tendsto u atTop l → ∀ L, Tendsto F l (𝓝 L) ↔ Tendsto (F ∘ u) atTop (𝓝 L)

theorem endpointLaw [l.NeBot] (F : ℝ → ℝ) (k : s ∈ l)
    (w : ∀ x ∈ s, ∀ᶠ y in l, F x ≤ F y) : EndpointLaw F s l := by
  have A (L) (h : IsLUB (F '' s) L) : Tendsto F l (𝓝 L) := by
    refine tendsto_order.mpr ⟨fun c i => ?_,fun c i => ?_⟩
    · obtain ⟨_,⟨x,j,rfl⟩,n,_⟩ := h.exists_between i
      exact (w x j).mono fun y q => n.trans_le q
    · filter_upwards [k] with y j using (h.1 (mem_image_of_mem F j)).trans_lt i
  have B (h : ¬ BddAbove (F '' s)) : Tendsto F l atTop := by
    refine tendsto_atTop.mpr fun c => ?_
    obtain ⟨_,⟨x,j,rfl⟩,n⟩ := not_bddAbove_iff.mp h c
    exact (w x j).mono fun y q => n.le.trans q
  have N : (F '' s).Nonempty := (Filter.nonempty_of_mem k).image F
  have C (q : Filter ℕ) [q.NeBot] (u : ℕ → ℝ) (t : Tendsto u q l) (L)
      (h : Tendsto (F ∘ u) q (𝓝 L)) : IsLUB (F '' s) L := by
    by_cases i : BddAbove (F '' s)
    · have j := isLUB_csSup N i
      rwa [tendsto_nhds_unique h ((A _ j).comp t)]
    · exact (not_tendsto_nhds_of_tendsto_atTop ((B i).comp t) L h).elim
  refine ⟨fun L => ⟨fun h => ?_,A L⟩,B,fun u t L => ⟨fun h => h.comp t,fun h => A L (C _ u t L h)⟩⟩
  by_cases i : BddAbove (F '' s)
  · have j := isLUB_csSup N i
    rwa [tendsto_nhds_unique h (A _ j)]
  · exact (not_tendsto_nhds_of_tendsto_atTop (B i) L h).elim

theorem tailShift (h : LocalOn f s) (i : a ∈ s) (j : b ∈ s) (k : s ∈ l) :
    (Tendsto (area f a) l (𝓝 L) ↔ Tendsto (area f b) l (𝓝 (L-area f a b))) ∧
    (Tendsto (fun x => area f x b) l (𝓝 L) ↔
      Tendsto (fun x => area f x a) l (𝓝 (L-area f a b))) := by
  have A : (fun x => area f a x-area f a b) =ᶠ[l] area f b := by
    filter_upwards [k] with x q; rw [h.split i j q]; ring
  have B : (fun x => area f x b-area f a b) =ᶠ[l] fun x => area f x a := by
    filter_upwards [k] with x q; rw [h.split q i j]; ring
  constructor
  · rw [← tendsto_congr' A,tendsto_sub_const_iff]
  · rw [← tendsto_congr' B,tendsto_sub_const_iff]

theorem signedEndpoint [l.NeBot] (h : LocalOn f s) (i : a ∈ s) (k : s ∈ l)
    (w : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ Icc x y, 0 ≤ f z) :
    ((∀ x ∈ s, ∀ᶠ y in l, x ≤ y) → EndpointLaw (area f a) s l) ∧
    ((∀ x ∈ s, ∀ᶠ y in l, y ≤ x) → EndpointLaw (fun x => area f x a) s l) := by
  constructor <;> intro t <;> refine endpointLaw _ k fun x hx => ?_ <;>
    filter_upwards [t x hx,k] with y e j
  · rw [h.split i hx j]
    linarith [(h x hx y j e).nonneg (w x hx y j)]
  · rw [h.split j hx i]
    linarith [(h y j x hx e).nonneg (w y j x hx)]

theorem tailSup (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t) :
    (∀ L, HasTail f a L ↔ IsLUB (area f a '' Ici a) L) ∧
    (¬ BddAbove (area f a '' Ici a) → Tendsto (area f a) atTop atTop) := by
  have t := (signedEndpoint (l := atTop) h.localOn self_mem_Ici (Ici_mem_atTop a)
    fun x i _ _ z q => w z (le_trans i q.1)).1 fun x _ => eventually_ge_atTop x
  exact ⟨fun L => (and_iff_right h).trans (t.1 L),t.2.1⟩

theorem positiveConverges (h : Ray f a) (w : ∀ t ≥ a, 0 ≤ f t)
    (k : BddAbove (area f a '' Ici a)) : ∃ L, HasTail f a L :=
  ⟨_,((tailSup h w).1 _).mpr (isLUB_csSup (nonempty_Ici.image _) k)⟩

/-! ### Power kernels -/

def kernel (p x : ℝ) := 1/x^p

theorem kernelContinuous (p : ℝ) (h : 0 < a) : ContinuousOn (kernel p) (Icc a b) :=
  continuousOn_const.div (continuousOn_id.rpow_const fun _ i => .inl (h.trans_le i.1).ne')
    fun _ i => (rpow_pos_of_pos (h.trans_le i.1) p).ne'

theorem kernelArea (h : 0 < a) (i : a ≤ b) (k : p ≠ 1) :
    area (kernel p) a b = b^(1-p)/(1-p)-a^(1-p)/(1-p) := by
  refine primitive (F := fun x => x^(1-p)/(1-p)) i (kernelContinuous p h) fun t j => ?_
  have q := h.trans_le j.1
  have n : 1-p ≠ 0 := sub_ne_zero.mpr k.symm
  have D := (hasDerivAt_rpow_const (p := 1-p) (.inl q.ne')).div_const (1-p)
  rwa [mul_div_cancel_left₀ _ n,show 1-p-1 = -p by ring,rpow_neg q.le,← one_div] at D

theorem upperPower (w : 1 < p) : HasTail (kernel p) 1 (1/(p-1)) := by
  refine ⟨fun _ h => continuousRI h (kernelContinuous _ zero_lt_one),?_⟩
  have t := ((tendsto_rpow_neg_atTop (sub_pos.mpr w)).div_const (1-p)).sub_const (1/(1-p))
  rw [show 0/(1-p)-1/(1-p) = 1/(p-1) by rw [zero_div,zero_sub,← div_neg,neg_sub] ] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x i
  rw [kernelArea zero_lt_one i w.ne',one_rpow,neg_sub]

theorem kernelOneDiverges :
    Tendsto (area (kernel 1) 1) atTop atTop ∧
    Tendsto (fun x => area (kernel 1) x 1) (𝓝[>] 0) atTop := by
  have e : kernel 1 = fun t => 1/t := by ext t; simp [kernel]
  rw [e]
  constructor
  · refine tendsto_log_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x i
    rw [logArea one_pos i,log_one,sub_zero]
  · refine (tendsto_neg_atBot_atTop.comp tendsto_log_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x i
    rw [logArea i one_pos,log_one,zero_sub]; rfl

theorem squareTail (h : 0 < a) : HasTail (fun x => 1/x^2) a (1/a) := by
  have K : kernel 2 = fun x : ℝ => 1/x^2 := funext fun x => by simp [kernel]
  rw [← K]
  refine ⟨fun _ e => continuousRI e (kernelContinuous 2 h),?_⟩
  have t := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_sub (1/a)
  rw [sub_zero] at t
  refine t.congr' ?_
  filter_upwards [eventually_ge_atTop a] with x i
  rw [kernelArea h i (by norm_num),show (1:ℝ)-2 = -1 by norm_num,rpow_neg_one,rpow_neg_one]
  ring

/-! ### Sums and integrals of decreasing functions -/

def samples (f : ℝ → ℝ) (a : ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, f (a+i)
def SampleSum (f : ℝ → ℝ) (a S : ℝ) := Tendsto (samples f a) atTop (𝓝 S)

theorem decRay (h : AntitoneOn f (Ici a)) : Ray f a :=
  fun _ e => decreasingRI e (h.mono Icc_subset_Ici_self)

theorem integralComparison (k : ℤ) (h : AntitoneOn f (Ici k)) (p : ∀ x ≥ (k:ℝ), 0 ≤ f x) :
    ((∃ S, SampleSum f k S) ↔ ∃ L, HasTail f k L) ∧
    ∀ S L, SampleSum f k S → HasTail f k L → L ≤ S ∧ S ≤ f k+L := by
  have R := decRay h
  have J (n : ℕ) : (k:ℝ) ≤ k+n := by simp
  have A (n : ℕ) : area f k (k+n) ≤ samples f k n := by
    rw [(R _ (J n)).integral]
    exact (h.mono Icc_subset_Ici_self).integral_le_sum
  have B (n : ℕ) : samples f k (n+1) ≤ f k+area f k (k+n) := by
    rw [(R _ (J n)).integral,samples,Finset.sum_range_succ',add_comm]
    simpa using (h.mono Icc_subset_Ici_self).sum_le_integral (a := n)
  have U : Tendsto (fun n : ℕ => (k:ℝ)+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have N : Monotone (samples f k) := monotone_nat_of_le_succ fun n => by
    rw [samples,samples,Finset.sum_range_succ]
    linarith [p (k+n) (J n)]
  have T (S) (hS : SampleSum f k S) (L) (hL : HasTail f k L) : L ≤ S ∧ S ≤ f k+L :=
    ⟨le_of_tendsto_of_tendsto' (hL.2.comp U) hS A,
      le_of_tendsto_of_tendsto' (hS.comp (tendsto_add_atTop_nat 1))
        ((hL.2.comp U).const_add (f k)) B⟩
  refine ⟨⟨fun ⟨S,hS⟩ => positiveConverges R p ⟨S,?_⟩,fun ⟨L,hL⟩ => ?_⟩,
    fun S L u v => T S u L v⟩
  · rintro _ ⟨x,i,rfl⟩
    obtain ⟨n,j⟩ := exists_nat_ge (x-k)
    have e : x ≤ k+n := by linarith
    have q := (R.localOn x i _ (J n) e).nonneg fun t u => p t (le_trans i u.1)
    have := R.split i e
    linarith [A n,N.ge_of_tendsto hS n]
  · refine ⟨_,tendsto_atTop_ciSup N ⟨f k+L,?_⟩⟩
    rintro _ ⟨n,rfl⟩
    have q := (((tailSup R p).1 L).mp hL).1 (mem_image_of_mem _ (J n))
    exact (N n.le_succ).trans ((B n).trans (by linarith))

/-! ### Step functions -/

def ElementaryStep (s : Set ℝ) := s.indicator fun _ => (1:ℝ)
def Shape (s : Set ℝ) (c d : ℝ) := c ≤ d ∧ Ioo c d ⊆ s ∧ s ⊆ Icc c d
def overlap (a b c d : ℝ) := max 0 (min b d - max a c)

theorem stepArea (e : a ≤ b) (h : Shape s c d) : Has (ElementaryStep s) a b (overlap a b c d) := by
  have O (x) (i : x < c ∨ d < x) : ElementaryStep s x = 0 :=
    indicator_of_notMem (fun k => by rcases i with i|i <;> linarith [(h.2.2 k).1,(h.2.2 k).2]) _
  by_cases q : max a c ≤ min b d
  · have A := flat (f := ElementaryStep s) (le_max_left a c) 0 fun x i =>
      O x (.inl ((lt_max_iff.mp i.2).resolve_left i.1.not_gt))
    have B := flat (f := ElementaryStep s) q 1 fun x i =>
      indicator_of_mem (h.2.1 ⟨(le_max_right a c).trans_lt i.1,i.2.trans_le (min_le_right b d)⟩) _
    have C := flat (f := ElementaryStep s) (min_le_left b d) 0 fun x i =>
      O x (.inr ((min_lt_iff.mp i.1).resolve_left i.2.not_gt))
    have J := (A.join B).join C
    rwa [zero_mul,zero_mul,add_zero,zero_add,one_mul,
      ← max_eq_right (sub_nonneg.mpr q)] at J
  · have Z := flat (f := ElementaryStep s) e 0 fun x i => O x (by
      by_contra k
      push Not at k
      exact q ((max_le i.1.le k.1).trans (le_min i.2.le k.2)))
    rwa [zero_mul,← max_eq_left (show min b d-max a c ≤ 0 by linarith [not_le.mp q])] at Z

theorem stepsArea (e : a ≤ b) (n : ℕ) (s : ℕ → Set ℝ) (c d w : ℕ → ℝ)
    (h : ∀ i < n, Shape (s i) (c i) (d i)) :
    Has (fun x => ∑ i ∈ Finset.range n, w i * ElementaryStep (s i) x) a b
      (∑ i ∈ Finset.range n, w i * overlap a b (c i) (d i)) := by
  induction n with
  | zero => simpa using constantArea e 0
  | succ n q =>
    have A := q fun i j => h i (j.trans n.lt_succ_self)
    have B := stepArea e (h n n.lt_succ_self)
    simp only [Finset.sum_range_succ]
    have := A.1.add (B.1.scale (w n)).1
    rwa [A.2,(B.1.scale (w n)).2,B.2] at this

/-! ### The rational indicator -/

theorem dirichletCase : ¬RI dirichlet 0 1 := fun h => by
  have w : ∀ᵐ t, t ∉ Ioo (0:ℝ) 1 := Filter.Eventually.mono h.good fun t k i => dirichletJumps t (k i)
  have := measure_eq_zero_iff_ae_notMem.mpr w
  simp at this

/-! ### Limits under the integral -/

def supN {α : Type*} (S : Set α) (f : α → ℝ) := sSup (insert 0 ((fun x => |f x|) '' S))

variable {F D : ℕ → ℝ → ℝ}

theorem uniformIntegral (h : ∀ n, RI (F n) a b) (t : UC F f (Icc a b)) :
    RI f a b ∧ Lim (fun n => area (F n) a b) (area f a b) := by
  have w := uniformlyEps.mp t
  have B : Bd f a b := by
    obtain ⟨N,k⟩ := w 1 one_pos
    obtain ⟨K,_,q⟩ := absoluteBound (h N).2.1
    refine ⟨-(K+1),K+1,fun x i => abs_le.mp ?_⟩
    have := abs_sub_abs_le_abs_sub (f x) (F N x)
    rw [abs_sub_comm (f x)] at this
    linarith [q x i,k N le_rfl x i]
  have H : RI f a b := by
    refine .of_good (h 0).1 B ?_
    filter_upwards [ae_all_iff.mpr fun n => (h n).good] with x k i
    rw [Metric.continuousAt_iff']
    intro ε e
    obtain ⟨N,q⟩ := w (ε/3) (by positivity)
    have q := q N le_rfl
    filter_upwards [Metric.continuousAt_iff'.mp (k N i) (ε/3) (by positivity),
      Ioo_mem_nhds i.1 i.2] with y r j
    have A := q y (Ioo_subset_Icc_self j)
    have C := q x (Ioo_subset_Icc_self i)
    rw [Real.dist_eq] at r ⊢
    rw [abs_lt] at *
    constructor <;> linarith [A.1,A.2,C.1,C.2,r.1,r.2]
  refine ⟨H,Metric.tendsto_atTop.mpr fun ε e => ?_⟩
  have d : 0 < b-a+1 := by linarith [H.1]
  obtain ⟨N,q⟩ := w (ε/(b-a+1)) (by positivity)
  refine ⟨N,fun n i => ?_⟩
  have S := (h n).sub H
  rw [Real.dist_eq,← S.2]
  refine (absoluteValueBound S.1 fun x j => (q n i x j).le).trans_lt ?_
  rw [div_mul_eq_mul_div,div_lt_iff₀ d]
  exact mul_lt_mul_of_pos_left (by linarith) e

theorem boundedLimit (h : ∀ n, RI (F n) a b) (k : RI f a b)
    (u : PW F f (Icc a b)) (w : ∀ n, supN (Icc a b) (F n) ≤ M) :
    Lim (fun n => area (F n) a b) (area f a b) := by
  have W (n) (x) (i : x ∈ Icc a b) : |F n x| ≤ M := by
    obtain ⟨K,p,q⟩ := absoluteBound (h n).2.1
    refine (le_csSup ⟨K,?_⟩ (mem_insert_of_mem 0 (mem_image_of_mem _ i))).trans (w n)
    rintro _ (rfl|⟨y,j,rfl⟩)
    · exact p.le
    · exact q y j
  have J {x} (i : x ∈ Ι a b) : x ∈ Icc a b := by
    rw [uIoc_of_le k.1] at i; exact Ioc_subset_Icc_self i
  simp only [k.integral,(h _).integral]
  exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (.of_forall fun n => by rw [uIoc_of_le k.1]; exact (h n).integrable.1.aestronglyMeasurable)
    (.of_forall fun n => .of_forall fun x i => W n x (J i)) intervalIntegrable_const
    (.of_forall fun x i => u x (J i))

theorem segmentIntegral (o : I.OrdConnected) (h : DerivativesOn f g I) (k : ContinuousOn g I)
    (hc : c ∈ I) (hx : x ∈ I) : f x = f c + area g c x := by
  have w {u v} (i : u ∈ I) (j : v ∈ I) (e : u ≤ v) : area g u v = f v-f u := by
    have S := o.out i j
    exact evaluate (fun t q => (h t (S q)).continuousWithinAt.mono S)
      (fun t q => (h t (S (Ioo_subset_Icc_self q))).hasDerivAt
        (mem_of_superset (Icc_mem_nhds q.1 q.2) S)) (continuousRI e (k.mono S))
  rcases le_total c x with e|e
  · rw [w hc hx e]; ring
  · rw [(reversal g c x).1,w hx hc e]; ring

theorem derivativeLimit (o : I.OrdConnected) (bnd : I ⊆ Icc a b)
    (h : ∀ n, DerivativesOn (F n) (D n) I) (w : ∀ n, ContinuousOn (D n) I)
    (t : UC D g I) (hc : c ∈ I) (k : conv (fun n => F n c)) :
    ∃ f, UC F f I ∧ DerivativesOn f g I ∧ ContinuousOn g I := by
  obtain ⟨L,k⟩ := k
  have C : ContinuousOn g I := t.continuousOn (.of_forall w)
  have G := continuousLocal o C
  refine ⟨fun x => L+area g c x,?_,fun x i => (G.derivative o hc i (C x i)).const_add L,C⟩
  refine uniformlyEps.mpr fun ε e => ?_
  have d : 0 < b-a+1 := by linarith [(bnd hc).1,(bnd hc).2]
  obtain ⟨N,q⟩ := uniformlyEps.mp t (ε/2/(b-a+1)) (by positivity)
  obtain ⟨P,r⟩ := Metric.tendsto_atTop.mp k (ε/2) (by positivity)
  refine ⟨max N P,fun n i x j => ?_⟩
  have A := r n (le_of_max_le_right i)
  rw [Real.dist_eq] at A
  have H := continuousLocal o (w n)
  have B : |area (D n) c x-area g c x| < ε/2 := by
    rw [H.integral hc j,G.integral hc j,← intervalIntegral.integral_sub (H.integrable hc j)
      (G.integrable hc j)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => D n t-g t) (C := ε/2/(b-a+1)) fun y z =>
      (q n (le_of_max_le_left i) y (o.uIcc_subset hc j (uIoc_subset_uIcc z))).le).trans_lt ?_
    have X : |x-c| ≤ b-a := abs_le.mpr (by
      constructor <;> linarith [(bnd hc).1,(bnd hc).2,(bnd j).1,(bnd j).2])
    rw [div_mul_eq_mul_div,div_lt_iff₀ d]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  rw [segmentIntegral o (h n) (w n) hc j]
  rw [abs_lt] at *
  constructor <;> linarith [A.1,A.2,B.1,B.2]

end Trench.IntroductionToRealAnalysis.Chapter03.Darboux
