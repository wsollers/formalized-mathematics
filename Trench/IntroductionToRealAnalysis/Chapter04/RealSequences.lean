import Trench.IntroductionToRealAnalysis.Chapter04.PowerSums
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.MetricSpace.Sequences

/-!
Sequences and ordered sums indexed from zero, with the named sequences, extended envelopes,
tests and radii that this chapter's results share. Everything here rests on Mathlib.
-/

namespace Trench.IntroductionToRealAnalysis.Chapter04.RealSequences
open Filter Set
open scoped Topology

noncomputable section

abbrev Sequence := ℕ → ℝ

variable {x y u v : Sequence} {a b r : ℝ}

abbrev Lim (x : Sequence) (a : ℝ) := Tendsto x atTop (𝓝 a)
def conv (x : Sequence) := ∃ a, Lim x a
def bounded (x : Sequence) := ∃ B : ℝ, ∀ n, |x n| ≤ B
def monoSeq (x : Sequence) := Monotone x ∨ Antitone x
def Tail (x : Sequence) (k : ℕ) : Sequence := fun i => x (i+k)
def Subsequence (x y : Sequence) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ y = x ∘ φ
def sublimit (x : Sequence) (a : ℝ) := ∃ φ : ℕ → ℕ, StrictMono φ ∧ Lim (x ∘ φ) a
def ratio (x : Sequence) : Sequence := fun i => |x (i+1)| / |x i|
abbrev idx (n : ℕ) : ℝ := n + 1
abbrev reciprocal : Sequence := fun n => 1 / idx n
abbrev swing : Sequence := fun n => (-1 : ℝ) ^ (n+1)
abbrev odds (n : ℕ) := 2*n
abbrev evens (n : ℕ) := 2*n+1
def newton (r a : ℝ) := a - (a^2-r)/(2*a)

theorem idxPos (n : ℕ) : 0 < idx n := by positivity
theorem idxMono : Monotone idx := fun _ _ h => by simpa using h
theorem idxTop : Tendsto idx atTop atTop := Ordered.indexTop
theorem oddsStrict : StrictMono odds := fun _ _ h => by simpa using h
theorem evensStrict : StrictMono evens := fun _ _ h => by simpa using h

@[simp] theorem swingOdd (n : ℕ) : swing (odds n) = -1 := by simp [pow_succ,pow_mul]
@[simp] theorem swingEven (n : ℕ) : swing (evens n) = 1 := by simp [pow_succ,pow_mul]
@[simp] theorem swingAbs (n : ℕ) : |swing n| = 1 := by simp [abs_pow]

/-! ### Limits -/

theorem limitEps : Lim x a ↔ ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, |x n - a| < ε :=
  Metric.tendsto_atTop

theorem monotoneSteps :
    (Monotone x ↔ ∀ i, x i ≤ x (i+1)) ∧ (Antitone x ↔ ∀ i, x (i+1) ≤ x i) :=
  ⟨⟨fun h i => h i.le_succ,monotone_nat_of_le_succ⟩,fun h i => h i.le_succ,antitone_nat_of_succ_le⟩

theorem boundedSides : bounded x ↔ BddAbove (range x) ∧ BddBelow (range x) :=
  ⟨fun ⟨B,h⟩ => ⟨⟨B,forall_mem_range.2 fun n => (abs_le.mp (h n)).2⟩,
    ⟨-B,forall_mem_range.2 fun n => (abs_le.mp (h n)).1⟩⟩,
   fun ⟨⟨_,p⟩,⟨_,q⟩⟩ => ⟨_,fun n => abs_le_max_abs_abs (q ⟨n,rfl⟩) (p ⟨n,rfl⟩)⟩⟩

theorem limitUnique (h : Lim x a) (g : Lim x b) : a = b := tendsto_nhds_unique h g

theorem convBounded (h : conv x) : bounded x := by
  obtain ⟨a,h⟩ := h
  obtain ⟨B,p⟩ := h.abs.bddAbove_range
  exact ⟨B,fun n => p ⟨n,rfl⟩⟩

theorem reciprocalZero : Lim reciprocal 0 := tendsto_one_div_add_atTop_nhds_zero_nat

theorem swingDiverges : ¬conv swing := by
  rintro ⟨a,h⟩
  have p : (-1:ℝ) = a := tendsto_nhds_unique tendsto_const_nhds
    ((h.comp oddsStrict.tendsto_atTop).congr swingOdd)
  have q : (1:ℝ) = a := tendsto_nhds_unique tendsto_const_nhds
    ((h.comp evensStrict.tendsto_atTop).congr swingEven)
  linarith

theorem distanceLimit : Lim x a ↔ Lim (fun i => |x i-a|) 0 := tendsto_iff_norm_sub_tendsto_zero
theorem absLimit (u : Lim x a) : Lim (fun i => |x i|) |a| := u.abs
theorem zeroAbs : Lim x 0 ↔ Lim (fun i => |x i|) 0 := tendsto_zero_iff_abs_tendsto_zero x

theorem unboundedTop (u : Tendsto x atTop atTop) : ¬bounded x := fun ⟨B,h⟩ =>
  let ⟨n,k⟩ := (u.eventually_gt_atTop B).exists
  k.not_ge ((le_abs_self _).trans (h n))

theorem nextRatio : Lim (fun i => idx i / (idx i+1)) 1 :=
  ((tendsto_natCast_div_add_atTop (1:ℝ)).comp (tendsto_add_atTop_nat 1)).congr fun n => by simp

theorem subBound (h : bounded x) (φ : ℕ → ℕ) : bounded (x ∘ φ) :=
  let ⟨B,h⟩ := h; ⟨B,fun n => h (φ n)⟩

theorem boundedSublimit (h : bounded x) : ∃ a, sublimit x a := by
  obtain ⟨B,h⟩ := h
  obtain ⟨a,_,φ,p,q⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (-B) B)
    fun n => abs_le.mp (h n)
  exact ⟨a,φ,p,q⟩

theorem uniqueSublimit (h : bounded x) : Lim x a ↔ ∀ b, sublimit x b → b = a := by
  refine ⟨fun t b ⟨φ,p,q⟩ => tendsto_nhds_unique q (t.comp p.tendsto_atTop),fun k =>
    tendsto_of_subseq_tendsto fun ns hn => ?_⟩
  obtain ⟨θ,_,s⟩ := strictMono_subseq_of_tendsto_atTop hn
  obtain ⟨b,ψ,p,q⟩ := boundedSublimit (subBound h (ns ∘ θ))
  exact ⟨θ ∘ ψ,k b ⟨_,s.comp p,q⟩ ▸ q⟩

theorem cauchyEps : CauchySeq x ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ i ≥ M, ∀ j ≥ M, |x i - x j| < ε := Metric.cauchySeq_iff

theorem cauchyConv : CauchySeq x ↔ conv x :=
  ⟨cauchySeq_tendsto_of_complete,fun ⟨_,h⟩ => h.cauchySeq⟩

theorem contractiveCauchy (p : 0 < a) (q : a < 1)
    (h : ∀ i, |x (i+2)-x (i+1)| ≤ a*|x (i+1)-x i|) : CauchySeq x := by
  refine cauchySeq_of_le_geometric a |x 1-x 0| q fun n => ?_
  rw [dist_comm,Real.dist_eq]
  induction n with
  | zero => simp
  | succ n ih =>
    calc _ ≤ _ := h n
      _ ≤ a*(|x 1-x 0| * a^n) := mul_le_mul_of_nonneg_left ih p.le
      _ = _ := by ring

theorem newtonPositive (p : 0 < r) (h : 0 < x 0) (s : ∀ i, x (i+1) = newton r (x i)) :
    (∀ i, 0 < x i) ∧ (∀ i, √r ≤ x (i+1)) ∧ Antitone (Tail x 1) ∧ Lim x (√r) := by
  have e := Real.sq_sqrt p.le
  have sp := Real.sqrt_pos.mpr p
  have pos (i) : 0 < x i := by
    induction i with
    | zero => exact h
    | succ i ih =>
      rw [s,show newton r (x i) = (x i^2+r)/(2*x i) by unfold newton; field_simp; ring]
      positivity
  have low (i) : √r ≤ x (i+1) := by
    have k := pos i
    rw [s,← sub_nonneg,show newton r (x i)-√r = (x i-√r)^2/(2*x i) by
      unfold newton; field_simp; linear_combination -e]
    positivity
  have anti : Antitone (Tail x 1) := antitone_nat_of_succ_le fun n => by
    change x (n+1+1) ≤ x (n+1)
    have k := pos (n+1)
    have q : 0 ≤ (x (n+1)^2-r)/(2*x (n+1)) :=
      div_nonneg (by nlinarith [low n]) (by positivity)
    rw [s (n+1),newton]; linarith
  refine ⟨pos,low,anti,?_⟩
  have t := tendsto_atTop_ciInf anti ⟨√r,forall_mem_range.2 low⟩
  set L := ⨅ i, Tail x 1 i
  have hL : √r ≤ L := ge_of_tendsto' t low
  have L0 : 0 < L := sp.trans_le hL
  have f : Tendsto (fun i => Tail x 1 (i+1)) atTop (𝓝 (newton r L)) := by
    refine Tendsto.congr (fun i => (s (i+1)).symm) ?_
    exact t.sub (((t.pow 2).sub_const r).div (t.const_mul 2) (by positivity))
  have q := tendsto_nhds_unique f ((tendsto_add_atTop_iff_nat 1).mpr t)
  have z : L^2 = r := by
    unfold newton at q; field_simp at q; linarith
  have w : L = √r := by rw [← z,Real.sqrt_sq L0.le]
  exact (tendsto_add_atTop_iff_nat 1).mp (w ▸ t)

/-! ### Extended limits -/

abbrev liftSeq (x : Sequence) (i : ℕ) := (x i : EReal)
abbrev eHigh (x : Sequence) := limsup (liftSeq x) atTop
abbrev eLow (x : Sequence) := liminf (liftSeq x) atTop
abbrev eUpper (x : Sequence) (n : ℕ) := ⨆ i ≥ n, liftSeq x i
abbrev eLower (x : Sequence) (n : ℕ) := ⨅ i ≥ n, liftSeq x i

theorem infiniteBounds :
    (Tendsto x atTop atTop ↔ ∀ c, ∃ M, ∀ n ≥ M, c < x n) ∧
    (Tendsto x atTop atBot ↔ ∀ c, ∃ M, ∀ n ≥ M, x n < c) :=
  ⟨⟨fun h c => eventually_atTop.mp (h.eventually_gt_atTop c),fun h => tendsto_atTop.mpr fun c =>
      (eventually_atTop.mpr (h c)).mono fun _ => le_of_lt⟩,
   fun h c => eventually_atTop.mp (h.eventually_lt_atBot c),fun h => tendsto_atBot.mpr fun c =>
      (eventually_atTop.mpr (h c)).mono fun _ => le_of_lt⟩

theorem bottomLimit : Tendsto x atTop atBot ↔ eHigh x = ⊥ := by
  rw [← EReal.tendsto_coe_nhds_bot_iff]
  exact ⟨fun h => h.limsup_eq,fun h =>
    tendsto_of_liminf_eq_limsup (le_bot_iff.mp (le_of_le_of_eq liminf_le_limsup h)) h⟩

theorem extendedExtraction (x : Sequence) :
    (∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (liftSeq x ∘ φ) atTop (𝓝 (eHigh x))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (liftSeq x ∘ ψ) atTop (𝓝 (eLow x))) :=
  ⟨MapClusterPt.tendsto_subseq .limsup,MapClusterPt.tendsto_subseq .liminf⟩

theorem finiteUpper (h : eHigh x < ⊤) : BddAbove (range x) := by
  obtain ⟨c,p,_⟩ := EReal.lt_iff_exists_real_btwn.mp h
  exact IsBoundedUnder.bddAbove_range ⟨c,eventually_map.mpr
    ((eventually_lt_of_limsup_lt p).mono fun n k => (EReal.coe_lt_coe_iff.mp k).le)⟩

theorem monotoneExtended (m : monoSeq x) : ∃ a : EReal, Tendsto (liftSeq x) atTop (𝓝 a) :=
  m.elim (fun h => ⟨_,tendsto_atTop_iSup fun _ _ k => EReal.coe_le_coe_iff.mpr (h k)⟩)
    fun h => ⟨_,tendsto_atTop_iInf fun _ _ k => EReal.coe_le_coe_iff.mpr (h k)⟩

theorem monotoneEscape (h : ¬bounded x) :
    (Monotone x → Tendsto x atTop atTop) ∧ (Antitone x → Tendsto x atTop atBot) := by
  constructor <;> intro m
  · refine tendsto_atTop_atTop_of_monotone m fun b => ?_
    by_contra! k
    exact h (boundedSides.mpr ⟨⟨b,forall_mem_range.2 fun n => (k n).le⟩,
      ⟨x 0,forall_mem_range.2 fun n => m n.zero_le⟩⟩)
  · refine tendsto_atTop_atBot_of_antitone m fun b => ?_
    by_contra! k
    exact h (boundedSides.mpr ⟨⟨x 0,forall_mem_range.2 fun n => m n.zero_le⟩,
      ⟨b,forall_mem_range.2 fun n => (k n).le⟩⟩)

theorem envelopeLimits (x : Sequence) :
    Antitone (eUpper x) ∧ Monotone (eLower x) ∧
    Tendsto (eUpper x) atTop (𝓝 (eHigh x)) ∧ Tendsto (eLower x) atTop (𝓝 (eLow x)) := by
  have p : Antitone (eUpper x) := fun _ _ k => biSup_mono fun _ h => k.trans h
  have q : Monotone (eLower x) := fun _ _ k => biInf_mono fun _ h => k.trans h
  refine ⟨p,q,?_,?_⟩
  · simpa only [eHigh,limsup_eq_iInf_iSup_of_nat] using tendsto_atTop_iInf p
  · simpa only [eLow,liminf_eq_iSup_iInf_of_nat] using tendsto_atTop_iSup q

/-! ### Ordered sums -/

abbrev prefixSum (x : Sequence) (k : ℕ) := ∑ i ∈ Finset.range k, x i
def OrderedSum (x : Sequence) (a : ℝ) := Lim (prefixSum x) a
def seriesConv (x : Sequence) := ∃ a, OrderedSum x a
def absolute (x : Sequence) := seriesConv (fun i => |x i|)
def Conditional (x : Sequence) := seriesConv x ∧ ¬absolute x
def CauchySeries (x : Sequence) := CauchySeq (prefixSum x)
abbrev pTerm (p : ℝ) (i : ℕ) := 1 / idx i ^ p
def alternating (x : Sequence) : Sequence := fun i => swing i*x i
def pairs (x : Sequence) : Sequence := fun i => x (2*i) + x (2*i+1)
def Rearrange (x : Sequence) (σ : Equiv.Perm ℕ) := x ∘ σ
def roots (x : Sequence) : Sequence := fun i => |x i| ^ reciprocal i

theorem prefixSucc (x : Sequence) (k : ℕ) : prefixSum x (k+1) = prefixSum x k + x k :=
  Finset.sum_range_succ ..

theorem shiftedPrefix : OrderedSum x a ↔ Lim (fun i => prefixSum x (i+1)) a :=
  (tendsto_add_atTop_iff_nat 1).symm

theorem tailOrdered (m : ℕ) : OrderedSum (Tail x m) a ↔ OrderedSum x (prefixSum x m + a) := by
  have e : (fun n => prefixSum x (n+m)) = fun n => prefixSum x m + prefixSum (Tail x m) n := by
    funext n
    rw [add_comm n m,prefixSum,Finset.sum_range_add]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => congrArg x (add_comm m i))
  unfold OrderedSum Lim
  rw [← tendsto_add_atTop_iff_nat (f := prefixSum x) m,e]
  exact ⟨fun h => h.const_add _,fun h => by simpa using h.const_add (-prefixSum x m)⟩

theorem tailConv (m : ℕ) : seriesConv x ↔ seriesConv (Tail x m) :=
  ⟨fun ⟨a,h⟩ => ⟨a-prefixSum x m,(tailOrdered m).mpr (by simpa using h)⟩,
    fun ⟨_,h⟩ => ⟨_,(tailOrdered m).mp h⟩⟩

theorem cauchySeriesConv : CauchySeries x ↔ seriesConv x := cauchyConv

theorem cauchyBlocks : CauchySeries x ↔
    ∀ ε : ℝ, 0 < ε → ∃ M, ∀ n ≥ M, ∀ k > n, |∑ i ∈ Finset.Ico n k, x i| < ε := by
  rw [CauchySeries,cauchyEps]
  refine forall₂_congr fun ε p => exists_congr fun M => ⟨fun h n hn k hk => ?_,fun h i hi j hj => ?_⟩
  · rw [Finset.sum_Ico_eq_sub _ (le_of_lt hk)]
    exact h k (hn.trans (le_of_lt hk)) n hn
  · rcases lt_trichotomy i j with k | rfl | k
    · rw [abs_sub_comm,← Finset.sum_Ico_eq_sub _ k.le]; exact h i hi j k
    · simpa using p
    · rw [← Finset.sum_Ico_eq_sub _ k.le]; exact h j hj i k

theorem termsVanish (h : seriesConv x) : Lim x 0 := h.elim fun _ => Ordered.vanish
theorem nonnegBridge (h : ∀ i, 0 ≤ x i) : seriesConv x ↔ Summable x := Ordered.nonneg h
theorem absoluteBridge : absolute x ↔ Summable x := Ordered.absolute
theorem summableOrdered (h : Summable x) : seriesConv x := ⟨_,h.hasSum.tendsto_sum_nat⟩
theorem absoluteConv (h : absolute x) : seriesConv x := summableOrdered (absoluteBridge.mp h)

theorem unconditional (h : absolute x) (t : OrderedSum x a) : HasSum x a :=
  (absoluteBridge.mp h).hasSum_iff_tendsto_nat.mpr t

theorem rearranged (h : absolute x) (t : OrderedSum x a) (σ : Equiv.Perm ℕ) :
    absolute (Rearrange x σ) ∧ OrderedSum (Rearrange x σ) a :=
  have s := σ.hasSum_iff.mpr (unconditional h t)
  ⟨absoluteBridge.mpr s.summable,s.tendsto_sum_nat⟩

theorem comparison (p : ∀ i, 0 ≤ x i) (h : ∀ i, x i ≤ y i) :
    (seriesConv y → seriesConv x) ∧ (¬seriesConv x → ¬seriesConv y) :=
  have k (q : seriesConv y) : seriesConv x := summableOrdered
    (((nonnegBridge fun i => (p i).trans (h i)).mp q).of_nonneg_of_le p h)
  ⟨k,mt k⟩

theorem pSeries (p : ℝ) : seriesConv (pTerm p) ↔ 1 < p := Ordered.powers p

theorem scaleOrdered (r : ℝ) (h : OrderedSum x a) : OrderedSum (fun i => r*x i) (r*a) :=
  (h.const_mul r).congr fun _ => Finset.mul_sum ..

theorem addOrdered (h : OrderedSum x a) (g : OrderedSum y b) :
    OrderedSum (fun i => x i+y i) (a+b) := (h.add g).congr fun _ => Finset.sum_add_distrib.symm

theorem geometricSum (h : -1 < r) (g : r < 1) : OrderedSum (fun i => r^i) (1/(1-r)) := by
  rw [one_div]; exact (hasSum_geometric_of_abs_lt_one (abs_lt.mpr ⟨h,g⟩)).tendsto_sum_nat

theorem geometricTail (h : |r| < 1) (m : ℕ) : OrderedSum (fun i => r^(m+i)) (r^m/(1-r)) := by
  simpa only [pow_add,div_eq_mul_inv,one_mul] using
    scaleOrdered (r^m) (geometricSum (abs_lt.mp h).1 (abs_lt.mp h).2)

theorem noDecay (h : ∀ᶠ i in atTop, 1 ≤ |u i|) : ¬seriesConv u := fun s => by
  have t := (termsVanish s).abs
  rw [abs_zero] at t
  obtain ⟨i,p,q⟩ := (h.and (t.eventually_lt_const one_pos)).exists
  linarith

theorem geometricDiverges (h : 1 ≤ r ∨ r ≤ -1) : ¬seriesConv (fun i => r^i) :=
  noDecay (.of_forall fun i => by
    rw [abs_pow]
    exact one_le_pow₀ (le_abs.mpr (h.imp_right fun k => by linarith)))

theorem harmonicDiverges : Lim reciprocal 0 ∧ ¬seriesConv reciprocal :=
  ⟨reciprocalZero,Ordered.harmonic⟩

theorem nonnegPrefixes (h : ∀ i, 0 ≤ x i) :
    Monotone (prefixSum x) ∧ (∀ a, OrderedSum x a → IsLUB (range (prefixSum x)) a) ∧
    (¬seriesConv x → Tendsto (prefixSum x) atTop atTop) := by
  have m : Monotone (prefixSum x) := monotone_nat_of_le_succ fun n => by
    rw [prefixSucc]; linarith [h n]
  exact ⟨m,fun _ t => isLUB_of_tendsto_atTop m t,(tendsto_atTop_of_monotone m).resolve_right⟩

theorem boundedProduct (h : bounded x) (g : absolute y) : absolute (fun i => x i * y i) := by
  obtain ⟨B,h⟩ := h
  refine absoluteBridge.mpr (Summable.of_norm_bounded ((absoluteBridge.mp g).abs.mul_left B)
    fun i => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem variationTest (b : bounded (prefixSum x)) (t : Lim y 0)
    (v : absolute (fun i => y (i+1)-y i)) : seriesConv (fun i => y i*x i) := by
  obtain ⟨S,hS⟩ := absoluteConv (boundedProduct (subBound b Nat.succ) v)
  obtain ⟨B,hB⟩ := b
  have z : Lim (fun n => prefixSum x (n+1)*y n) 0 := squeeze_zero_norm (a := fun n => B*|y n|)
    (fun n => (abs_mul ..).trans_le (mul_le_mul_of_nonneg_right (hB _) (abs_nonneg _)))
    (by simpa using t.abs.const_mul B)
  refine ⟨-S,shiftedPrefix.mpr (Tendsto.congr (fun n => ?_)
    (by simpa using (Tendsto.neg hS).add z : Lim _ (-S)))⟩
  rw [show prefixSum (fun i => y i*x i) (n+1) = ∑ i ∈ Finset.range (n+1), x i*y i from
    Finset.sum_congr rfl fun _ _ => mul_comm ..,Ordered.parts,← Finset.sum_neg_distrib]
  exact congrArg (· + _) (Finset.sum_congr rfl fun i _ => by
    change -(prefixSum x (i+1)*(y (i+1)-y i)) = prefixSum x (i+1)*(y i-y (i+1)); ring)

theorem telescoping : OrderedSum (fun i => 1/(idx i*(idx i+1))) 1 := by
  have e (n) : prefixSum (fun i => 1/(idx i*(idx i+1))) n = 1-reciprocal n := by
    induction n with
    | zero => simp [prefixSum,idx]
    | succ n ih => rw [prefixSucc,ih]; simp only [reciprocal,idx]; push_cast; field_simp; ring
  exact Tendsto.congr (fun n => (e n).symm) (by simpa using reciprocalZero.const_sub 1)

theorem alternatingHarmonic : seriesConv (alternating reciprocal) := by
  refine ⟨_,Eq.subst (motive := (OrderedSum · _)) ?_ (scaleOrdered (-1) Ordered.logTwo)⟩
  funext i; simp [alternating,pow_succ,div_eq_mul_inv]

theorem pairSum (x : Sequence) (k : ℕ) : prefixSum (pairs x) k = prefixSum x (2*k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [prefixSucc,ih,show 2*(k+1) = 2*k+1+1 by ring,prefixSucc x (2*k+1),prefixSucc x (2*k),
      pairs,add_assoc]

theorem rootTest :
    (eHigh (roots x) < 1 → absolute x) ∧ (1 < eHigh (roots x) → ¬seriesConv x) := by
  have e (i : ℕ) : roots x i^(i+1) = |x i| := by
    simpa [roots,idx] using Real.rpow_inv_natCast_pow (abs_nonneg (x i)) i.succ_ne_zero
  have p (i : ℕ) : 0 ≤ roots x i := Real.rpow_nonneg (abs_nonneg _) _
  constructor <;> intro h
  · obtain ⟨c,k,l⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have q := eventually_lt_of_limsup_lt k
    have c0 : 0 ≤ c := by
      obtain ⟨i,hi⟩ := q.exists
      exact (p i).trans (EReal.coe_lt_coe_iff.mp hi).le
    refine absoluteBridge.mpr (Summable.of_norm_bounded_eventually_nat (g := fun i => c^(i+1))
      ((summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one c0 (by exact_mod_cast l))) ?_)
    filter_upwards [q] with i hi
    rw [Real.norm_eq_abs,← e]
    exact pow_le_pow_left₀ (p i) (EReal.coe_lt_coe_iff.mp hi).le _
  · intro s
    have t := (termsVanish s).abs
    rw [abs_zero] at t
    obtain ⟨i,q,k⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) h).and_eventually
      (t.eventually_lt_const one_pos)).exists
    have q : 1 < roots x i := by
      change ((1:ℝ):EReal) < _ at q; exact EReal.coe_lt_coe_iff.mp q
    exact (one_le_pow₀ q.le).not_gt (e i ▸ k)

/-! ### Diagonal products -/

def Convolution (x y : Sequence) (n : ℕ) := ∑ k ∈ Finset.range (n+1), x k*y (n-k)
abbrev halfPower (i : ℕ) := (-1:ℝ)^i / Real.sqrt (idx i)

theorem swapConv (x y : Sequence) : Convolution x y = Convolution y x := by
  funext n
  rw [Convolution,← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k h => ?_
  have h := Finset.mem_range.mp h
  rw [show n+1-1-k = n-k by omega,show n-(n-k) = k by omega,mul_comm]

theorem convolutionPrefix (x y : Sequence) (n : ℕ) : prefixSum (Convolution x y) n =
    ∑ i ∈ Finset.range n, x i*prefixSum y (n-i) :=
  (Finset.sum_range_diag_flip n fun i j => x i*y j).trans
    (Finset.sum_congr rfl fun _ _ => (Finset.mul_sum ..).symm)

theorem convolutionAbsolute (u : absolute x) (v : absolute y) : absolute (Convolution x y) :=
  summableOrdered (summable_norm_sum_mul_range_of_summable_norm
    (absoluteBridge.mp u).norm (absoluteBridge.mp v).norm)

theorem mertensLeft (t : OrderedSum x a) (s : OrderedSum y b) (h : absolute x) :
    OrderedSum (Convolution x y) (a*b) := by
  obtain ⟨B,hB⟩ := convBounded ⟨b,s⟩
  have k := absoluteBridge.mp h
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have q := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (k.abs.mul_right B)
    (f := fun n i => if i < n then x i*prefixSum y (n-i) else 0) (g := fun i => x i*b)
    (fun i => ?_) (.of_forall fun n i => ?_)
  · rw [((unconditional h t).mul_right b).tsum_eq] at q
    refine Tendsto.congr (fun n => ?_) q
    rw [convolutionPrefix,tsum_eq_sum (s := Finset.range n) fun i hi =>
      if_neg fun l => hi (Finset.mem_range.mpr l)]
    exact Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  · refine Tendsto.congr' ?_ ((s.comp (tendsto_sub_atTop_nat i)).const_mul (x i))
    filter_upwards [eventually_gt_atTop i] with n hn using (if_pos hn).symm
  · split_ifs
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB _) (norm_nonneg _)
    · rw [norm_zero]; positivity

theorem mertens (t : OrderedSum x a) (s : OrderedSum y b) (h : absolute x ∨ absolute y) :
    OrderedSum (Convolution x y) (a*b) :=
  h.elim (mertensLeft t s) fun k => swapConv y x ▸ mul_comm b a ▸ mertensLeft s t k

theorem inverseRootProduct : Conditional halfPower ∧
    (∀ n, 1 ≤ |Convolution halfPower halfPower n|) ∧
    ¬seriesConv (Convolution halfPower halfPower) := by
  have e : Ordered.alternating (fun n => 1/Ordered.index n^(1/2:ℝ)) = halfPower := by
    funext n; simp only [Ordered.alternating,← Real.sqrt_eq_rpow,mul_one_div]
  have p (n) : 1 ≤ |Convolution halfPower halfPower n| := by
    have q : Convolution halfPower halfPower n =
        (-1)^n*∑ k ∈ Finset.range (n+1), 1/(√(idx k)*√(idx (n-k))) := by
      rw [Convolution,Finset.mul_sum]
      refine Finset.sum_congr rfl fun k h => ?_
      rw [halfPower,halfPower,div_mul_div_comm,← pow_add,
        Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp h)),mul_one_div]
    rw [q,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    refine le_trans ?_ (le_abs_self _)
    calc (1:ℝ) = ∑ _k ∈ Finset.range (n+1), 1/idx n := by simp; field_simp
      _ ≤ _ := Finset.sum_le_sum fun k h => one_div_le_one_div_of_le (by positivity) (by
        rw [← Real.mul_self_sqrt (idxPos n).le]
        have h := Finset.mem_range.mp h
        exact mul_le_mul (Real.sqrt_le_sqrt (idxMono (by omega)))
          (Real.sqrt_le_sqrt (idxMono (by omega))) (by positivity) (by positivity))
  exact ⟨e ▸ (Ordered.alternatingPowers (1/2)).2.2.mpr (by norm_num),p,noDecay (.of_forall p)⟩

/-! ### Power series -/

def Power (u : Sequence) (z : ℝ) : Sequence := fun n => u n*z^n
def Radius (F : ℝ → Sequence) (r : ℝ) :=
  0 ≤ r ∧ (∀ z, |z| < r → absolute (F z)) ∧ ∀ z, r < |z| → ¬seriesConv (F z)
def entire (F : ℝ → Sequence) := ∀ z, absolute (F z)
def inside (u : Sequence) (r : ℝ) := ∀ z : ℝ, |z| < r → absolute (Power u z)
abbrev logPower (z : ℝ) (i : ℕ) := z^(i+1)/idx i
def rootRate (u : Sequence) := eHigh (roots (Tail u 1))

theorem atCenter (u : Sequence) : absolute (Power u 0) ∧ OrderedSum (Power u 0) (u 0) := by
  have s : HasSum (Power u 0) (u 0) := by
    simpa [Power] using hasSum_single (f := Power u 0) 0 fun n h => by simp [Power,h]
  exact ⟨absoluteBridge.mpr s.summable,s.tendsto_sum_nat⟩

theorem geometricRadius : Radius (fun z n => z^n) 1 ∧
    ∀ z : ℝ, |z| < 1 → OrderedSum (fun i => z^i) (1/(1-z)) :=
  ⟨⟨zero_le_one,fun _ h => absoluteBridge.mpr (summable_geometric_of_abs_lt_one h),
    fun _ h => geometricDiverges ((le_abs.mp h.le).imp_right fun k => by linarith)⟩,
    fun _ h => geometricSum (abs_lt.mp h).1 (abs_lt.mp h).2⟩

theorem powerProduct (u v : Sequence) (z : ℝ) :
    Power (Convolution u v) z = Convolution (Power u z) (Power v z) := by
  funext n
  simp only [Power,Convolution,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k h => ?_
  rw [← pow_mul_pow_sub z (Nat.lt_succ_iff.mp (Finset.mem_range.mp h))]
  ring

theorem exponentialSum (z : ℝ) :
    absolute (fun n => z^n/(Nat.factorial n:ℝ)) ∧
    OrderedSum (fun n => z^n/(Nat.factorial n:ℝ)) (Real.exp z) := by
  have s := NormedSpace.expSeries_div_hasSum_exp z
  rw [← Real.exp_eq_exp_ℝ] at s
  exact ⟨absoluteBridge.mpr s.summable,s.tendsto_sum_nat⟩

theorem rootRadii (u : Sequence) :
    (rootRate u = ⊤ → Radius (Power u) 0) ∧ (rootRate u = 0 → entire (Power u)) ∧
    (∀ R : ℝ, 0 < R → rootRate u = R → Radius (Power u) (1/R)) := by
  have e (i : ℕ) : roots (Tail u 1) i^(i+1) = |u (i+1)| := by
    simpa [roots,Tail,idx] using Real.rpow_inv_natCast_pow (abs_nonneg (u (i+1))) i.succ_ne_zero
  have p (i : ℕ) : 0 ≤ roots (Tail u 1) i := Real.rpow_nonneg (abs_nonneg _) _
  have A {c z : ℝ} (h : rootRate u < c) (c0 : 0 ≤ c) (k : c*|z| < 1) : absolute (Power u z) := by
    refine absoluteBridge.mpr ((summable_nat_add_iff 1).mp (Summable.of_norm_bounded_eventually_nat
      (g := fun i => (c*|z|)^(i+1)) ((summable_nat_add_iff 1).mpr
        (summable_geometric_of_lt_one (by positivity) k)) ?_))
    filter_upwards [eventually_lt_of_limsup_lt h] with i hi
    rw [Power,Real.norm_eq_abs,abs_mul,abs_pow,← e,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (p i) (EReal.coe_lt_coe_iff.mp hi).le _) (by positivity)
  have B {c z : ℝ} (h : (c:EReal) < rootRate u) (c0 : 0 ≤ c) (k : 1 ≤ c*|z|) :
      ¬seriesConv (Power u z) := fun s => by
    have t := (termsVanish ((tailConv 1).mp s)).abs
    rw [abs_zero] at t
    obtain ⟨i,q,l⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault) h).and_eventually
      (t.eventually_lt_const one_pos)).exists
    rw [Tail,Power,abs_mul,abs_pow,← e,← mul_pow] at l
    exact (one_le_pow₀ (k.trans (mul_le_mul_of_nonneg_right
      (EReal.coe_lt_coe_iff.mp q).le (abs_nonneg z)))).not_gt l
  refine ⟨fun h => ⟨le_rfl,fun z k => absurd k (abs_nonneg z).not_gt,fun z k => ?_⟩,fun h z => ?_,
    fun R r0 h => ⟨by positivity,fun z k => ?_,fun z k => ?_⟩⟩
  · exact B (c := |z|⁻¹) (h ▸ EReal.coe_lt_top _) (by positivity) (inv_mul_cancel₀ k.ne').ge
  · refine A (c := (|z|+1)⁻¹) (by rw [h]; exact_mod_cast (by positivity : 0 < (|z|+1)⁻¹))
      (by positivity) ?_
    rw [inv_mul_lt_one₀ (by positivity)]; linarith
  · rw [lt_div_iff₀' r0] at k
    obtain ⟨c,l,m⟩ := ((((continuous_mul_const |z|).tendsto R).eventually_lt_const k).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (s := Ioi R))).exists
    exact A (c := c) (h ▸ EReal.coe_lt_coe_iff.mpr m) (r0.trans m).le l
  · have z0 : 0 < |z| := (by positivity : 0 < 1/R).trans k
    obtain ⟨c,l,m⟩ := exists_between ((one_div_lt r0 z0).mp k)
    exact B (c := c) (h ▸ EReal.coe_lt_coe_iff.mpr m) ((by positivity : 0 < 1/|z|).trans l).le
      ((div_lt_iff₀ z0).mp l).le

theorem ratioRadii (h : ∀ᶠ i in atTop, u i ≠ 0) :
    (Tendsto (ratio u) atTop atTop → Radius (Power u) 0) ∧
    (Lim (ratio u) 0 → entire (Power u)) ∧
    (∀ R : ℝ, 0 < R → Lim (ratio u) R → Radius (Power u) (1/R)) := by
  have D := PowerSums.domainRadius u
  have A {z : ℝ} (k : ENNReal.ofReal |z| < PowerSums.PowerRadius u) : absolute (Power u z) :=
    summableOrdered (D.2.2.1 z k)
  have e : ∀ᶠ n in atTop, ENNReal.ofReal (ratio u n) =
      ENNReal.ofReal |u (n+1)|/ENNReal.ofReal |u n| := h.mono fun n k =>
    ENNReal.ofReal_div_of_pos (abs_pos.mpr k)
  refine ⟨fun t => ?_,fun t z => A ?_,fun R p t => ?_⟩
  · have q := PowerSums.ratioRadius u ((ENNReal.tendsto_ofReal_atTop.comp t).congr' e)
    rw [ENNReal.inv_top] at q
    exact ⟨le_rfl,fun z k => absurd k (abs_nonneg z).not_gt,fun z k => D.2.2.2 z (by
      rw [q]; exact ENNReal.ofReal_pos.mpr k)⟩
  · rw [PowerSums.ratioRadius u ((ENNReal.tendsto_ofReal t).congr' e)]; simp
  · have q := PowerSums.ratioRadius u ((ENNReal.tendsto_ofReal t).congr' e)
    rw [← ENNReal.ofReal_inv_of_pos p,← one_div] at q
    have o : 0 < 1/R := by positivity
    exact ⟨o.le,fun z k => A (by rw [q]; exact (ENNReal.ofReal_lt_ofReal_iff o).mpr k),
      fun z k => D.2.2.2 z (by rw [q]; exact (ENNReal.ofReal_lt_ofReal_iff (o.trans k)).mpr k)⟩

theorem linearRadius : Radius (Power (fun n => n)) 1 := by
  have h : ∀ᶠ i : ℕ in atTop, (i:ℝ) ≠ 0 := (eventually_ne_atTop 0).mono fun _ => Nat.cast_ne_zero.mpr
  simpa using (ratioRadii h).2.2 1 one_pos (Tendsto.congr' (f₁ := fun n : ℕ => 1+1/(n:ℝ))
    (h.mono fun n k => by simp only [ratio,Nat.abs_cast]; push_cast; field_simp)
    (by simpa using tendsto_one_div_atTop_nhds_zero_nat.const_add (1:ℝ)))

theorem factorialRadius : Radius (Power (fun n => Nat.factorial n)) 0 :=
  (ratioRadii (.of_forall fun n => by positivity)).1 (idxTop.congr fun n => by
    simp only [ratio,Nat.abs_cast,Nat.factorial_succ]; push_cast; field_simp)

theorem logEndpoints : Radius logPower 1 ∧ Conditional (logPower (-1)) ∧
    ¬seriesConv (logPower 1) := by
  have e (z) : logPower z = fun n => z*Power reciprocal z n := by
    funext n; simp only [Power,reciprocal,logPower]; ring
  have R : Radius (Power reciprocal) 1 := by
    simpa using (ratioRadii (.of_forall fun n => by positivity)).2.2 1 one_pos
      (nextRatio.congr fun n => by
        simp only [ratio,reciprocal,abs_of_pos (one_div_pos.mpr (idxPos _)),idx]
        push_cast; field_simp)
  refine ⟨⟨zero_le_one,fun z h => ?_,fun z h k => ?_⟩,⟨?_,fun k => ?_⟩,?_⟩
  · rw [e]; exact absoluteBridge.mpr ((absoluteBridge.mp (R.2.1 z h)).mul_left z)
  · have z0 : z ≠ 0 := by rintro rfl; norm_num at h
    obtain ⟨s,k⟩ := k
    refine R.2.2 z h ⟨_,Eq.subst (motive := (OrderedSum · _)) ?_ (scaleOrdered z⁻¹ k)⟩
    funext n; rw [e,inv_mul_cancel_left₀ z0]
  · refine Eq.subst (motive := seriesConv) ?_ alternatingHarmonic
    funext n; simp only [alternating,logPower,mul_one_div]
  · refine harmonicDiverges.2 (Eq.subst (motive := seriesConv) ?_ k)
    funext n; rw [logPower,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (idxPos n)]
  · rw [show logPower 1 = reciprocal by funext n; simp [logPower]]; exact harmonicDiverges.2

open PowerSeries in
theorem cancellingProduct : ∃ u v : Sequence, Radius (Power u) 1 ∧ Radius (Power v) 1 ∧
    entire (Power (Convolution u v)) := by
  let U : ℝ⟦X⟧ := (1+X)*mk 1
  let V : ℝ⟦X⟧ := (1-X)*mk fun n => (-1)^n
  have g : (1+X)*(mk fun n => (-1:ℝ)^n) = 1 := by
    ext n; cases n <;> simp [add_mul,coeff_succ_X_mul,pow_succ]
  have UV : U*V = 1 := by
    calc U*V = (mk 1*(1-X))*((1+X)*mk fun n => (-1:ℝ)^n) := by ring
      _ = 1 := by rw [mk_one_mul_one_sub_eq_one,g,one_mul]
  have R {w : Sequence} (h : ∀ n, |w (n+1)| = 2) : Radius (Power w) 1 := by
    have k : ∀ᶠ n in atTop, |w n| = 2 := (eventually_ge_atTop 1).mono fun n hn => by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn; exact h m
    simpa using (ratioRadii (k.mono fun n q z => by simp [z] at q)).2.2 1 one_pos
      (tendsto_const_nhds.congr' (k.mono fun n q => by simp [ratio,h,q]))
  refine ⟨fun n => coeff n U,fun n => coeff n V,R fun n => ?_,R fun n => ?_,fun z => ?_⟩
  · simp [U,add_mul,coeff_succ_X_mul]; norm_num
  · simp only [V,sub_mul,one_mul,map_sub,coeff_succ_X_mul,coeff_mk,pow_succ]
    rw [show (-1:ℝ)^n*(-1)-(-1)^n = -2*(-1)^n by ring,abs_mul,abs_pow]; norm_num
  · have e : Convolution (fun n => coeff n U) (fun n => coeff n V) = fun n => if n = 0 then 1 else 0 := by
      funext n
      rw [← coeff_one,← UV,coeff_mul,Finset.Nat.antidiagonal_eq_map,Finset.sum_map]; rfl
    rw [e]
    exact absoluteBridge.mpr (summable_of_ne_finset_zero (s := {0}) fun n h => by
      simp [Power,Finset.notMem_singleton.mp h])

end

end Trench.IntroductionToRealAnalysis.Chapter04.RealSequences
