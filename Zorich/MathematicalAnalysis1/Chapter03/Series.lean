import Zorich.MathematicalAnalysis1.Chapter03.PartialLimits
import Mathlib.NumberTheory.ZetaValues

namespace Zorich.MathematicalAnalysis1.Chapter03
noncomputable section
open Filter Topology Set
variable {a b : ℕ → ℝ} {s : ℝ}

-- 116:6-11 definition InclusiveBlock | Both endpoints belong to the block.
abbrev p116_l06 (u : ℕ → ℝ) (p q : ℕ) := ∑ i ∈ Finset.Icc p q, u i

-- 116:19-22 definition PrefixSum | A prefix of length n includes exactly n terms; allow the empty prefix.
abbrev definition_3_1_18 (u : ℕ → ℝ) (n : ℕ) := ∑ i ∈ Finset.range n, u i
abbrev part := definition_3_1_18

-- 116:12-44 definition OrderedSeries | The sequence and its uniquely determined prefixes, including the footnote.
def definition_3_1_16 (u : ℕ → ℝ) := (u,part u)

-- 116:17-18 definition SeriesTerm | Term n+1 occupies slot n.
abbrev definition_3_1_17 (u : ℕ → ℝ) (n : ℕ) := u n

-- 116:23-25 definition SeriesConverges | Convergence of ordered prefixes, not unconditional summability.
abbrev definition_3_1_19 (u : ℕ → ℝ) := definition_3_1_3 (part u)
abbrev conv := definition_3_1_19

-- 116:26-35 definition OrderedSum | A finite limit of the prefix sequence.
abbrev definition_3_1_20 (u : ℕ → ℝ) (r : ℝ) := Tendsto (part u) atTop (𝓝 r)
abbrev sums := definition_3_1_20

lemma blockDiff (u : ℕ → ℝ) {n m : ℕ} (h : n ≤ m) :
    p116_l06 u n m = part u (m+1)-part u n := by
  rw [p116_l06,← Finset.Ico_succ_right_eq_Icc]
  change ∑ i ∈ Finset.Ico n (m+1), u i = _
  rw [Finset.sum_Ico_eq_sub _ (by omega : n ≤ m+1)]

-- 116:36-38 theorem SeriesCauchy | Include the singleton case n = m.
theorem theorem_3_1_6 : conv a ↔ ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n > N, ∀ m ≥ n, |p116_l06 a n m| < ε := by
  unfold conv definition_3_1_19
  rw [theorem_3_1_4,definition_3_1_7]
  constructor
  · intro h ε e
    obtain ⟨N,k⟩ := h ε e
    exact ⟨N,fun n hn m hm => by rw [blockDiff _ hm]; exact k _ (by omega) _ hn⟩
  · intro h ε e
    obtain ⟨N,k⟩ := h ε e
    have d (m n : ℕ) (u : N < n) (v : n < m) : |part a m-part a n| < ε := by
      have w := k n u (m-1) (by omega)
      rwa [blockDiff _ (by omega : n ≤ m-1),Nat.sub_add_cancel (by omega : 1 ≤ m)] at w
    refine ⟨N,fun m hm n hn => ?_⟩
    rcases lt_trichotomy m n with t|t|t
    · rw [abs_sub_comm]; exact d n m hm t
    · simpa [t] using e
    · exact d m n hn t

lemma changeTerms (h : a =ᶠ[atTop] b) (c : conv a) : conv b := by
  obtain ⟨K,r⟩ := eventually_atTop.mp h
  apply theorem_3_1_6.mpr
  intro ε e
  obtain ⟨N,t⟩ := theorem_3_1_6.mp c ε e
  refine ⟨max N K,fun n hn m hm => ?_⟩
  have k : p116_l06 a n m = p116_l06 b n m := Finset.sum_congr rfl fun i hi =>
    r i ((le_of_lt (lt_of_le_of_lt (le_max_right _ _) hn)).trans (Finset.mem_Icc.mp hi).1)
  rw [← k]; exact t n (lt_of_le_of_lt (le_max_left _ _) hn) m hm

-- 116:39-117:5 corollary FiniteTermChanges | Tail equality preserves convergence, not necessarily the sum.
theorem corollary_3_1_6 (h : a =ᶠ[atTop] b) : conv a ↔ conv b :=
  ⟨changeTerms h,changeTerms h.symm⟩

-- 117:6-12 corollary TermTest | A term is the difference of successive prefixes.
theorem corollary_3_1_7 (h : conv a) : Tendsto a atTop (𝓝 0) := by
  obtain ⟨s,t⟩ := h
  simpa [Function.comp_def,part,definition_3_1_18,Finset.sum_range_succ] using
    (t.comp (tendsto_add_atTop_nat 1)).sub t

-- 117:13-28 example GeometricSeries | All real ratios, including failure at both endpoints.
theorem example_3_1_20 (q : ℝ) : (conv (fun n => q^n) ↔ |q| < 1) ∧
    (|q| < 1 → sums (fun n => q^n) (1/(1-q))) := by
  have t (h : |q| < 1) : sums (fun n => q^n) (1/(1-q)) := by
    rw [one_div]; exact (hasSum_geometric_of_abs_lt_one h).tendsto_sum_nat
  exact ⟨⟨fun h => tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp (corollary_3_1_7 h),
    fun h => ⟨_,t h⟩⟩,t⟩

-- 117:29-40 example HarmonicSeries | Terms vanish, yet prefixes escape; successive reciprocal ranks are in harmonic progression.
theorem example_3_1_21 : Tendsto (fun n => 1/rank n) atTop (𝓝 0) ∧
    Tendsto H atTop atTop ∧ ¬ conv (fun n => 1/rank n) ∧
    ∀ n, 1/rank (n+1) = 2/(1/(1/rank n)+1/(1/rank (n+2))) := by
  have h : Tendsto H atTop atTop := Real.tendsto_sum_range_one_div_nat_succ_atTop
  refine ⟨example_3_1_1.1,h,fun ⟨_,t⟩ => not_tendsto_atTop_of_tendsto_nhds t h,?_⟩
  intro n
  simp only [one_div,inv_inv,rank,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  field_simp; ring

def spike (s : ℝ) (n : ℕ) := if n = 0 then s else 0
lemma spikeSum (s : ℝ) : sums (spike s) s := by
  apply theorem_3_1_1_a
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [part,definition_3_1_18,spike,hn]

-- 117:41-118:17 example Parentheses | Alternating units diverge; pairing, delaying a pair or shifting the negative units changes the grouped value.
theorem example_3_1_22 : ¬ conv (fun n => (-1:ℝ)^n) ∧
    sums (fun _ => (1:ℝ)-1) 0 ∧ sums (fun n => if n = 0 then 1 else -1+1) 1 ∧
    sums (fun n => if n = 0 then 1+1 else -1+1) 2 := by
  refine ⟨fun h => twoSigns ⟨0,corollary_3_1_7 h⟩,?_,?_,?_⟩
  · simpa [spike] using (show sums (fun n => spike 0 n) 0 from spikeSum 0)
  · simpa [spike] using (show sums (fun n => spike 1 n) 1 from spikeSum 1)
  · simpa [spike,one_add_one_eq_two] using (show sums (fun n => spike 2 n) 2 from spikeSum 2)

lemma positiveBridge (h : ∀ n, 0 ≤ a n) : conv a ↔ Summable a :=
  exists_congr fun s => (hasSum_iff_tendsto_nat_of_nonneg h s).symm

-- 118:19-24 definition AbsoluteConvergence | Exactly Mathlib summability of the absolute values.
theorem definition_3_1_21 : conv (fun n => |a n|) ↔ Summable (fun n => |a n|) :=
  positiveBridge fun _ => abs_nonneg _

-- 118:25-28 claim AbsoluteImpliesOrdered | Absolute convergence provides a sum in every ordering.
theorem p118_l25 (h : conv (fun n => |a n|)) :
    ∃ s, sums a s ∧ ∀ e : ℕ ≃ ℕ, sums (a ∘ e) s := by
  have k : Summable a := (definition_3_1_21.mp h).of_abs
  exact ⟨_,k.hasSum.tendsto_sum_nat,fun e => (e.hasSum_iff.mpr k.hasSum).tendsto_sum_nat⟩

-- 119:7-13 theorem NonnegativeCriterion | Nonnegative increments make the prefixes monotone.
theorem theorem_3_1_7 (h : ∀ n, 0 ≤ a n) : conv a ↔ BddAbove (range (part a)) :=
  (theorem_3_1_5 (x := part a) (monotone_nat_of_le_succ fun n => by
    simp [part,definition_3_1_18,Finset.sum_range_succ,h n])).1

-- 119:16-51 theorem Comparison | Direct implication and contrapositive with eventual domination.
theorem theorem_3_1_8 (ha : ∀ n, 0 ≤ a n) (hb : ∀ n, 0 ≤ b n)
    (h : a ≤ᶠ[atTop] b) : (conv b → conv a) ∧ (¬ conv a → ¬ conv b) := by
  have k : conv b → conv a := by
    intro c
    have e : a =ᶠ[atTop] (fun n => min (a n) (b n)) :=
      h.mono fun n hn => (min_eq_left hn).symm
    apply (corollary_3_1_6 e).mpr
    exact (positiveBridge fun n => le_min (ha n) (hb n)).mpr
      (Summable.of_nonneg_of_le (fun n => le_min (ha n) (hb n))
        (fun n => min_le_right _ _) ((positiveBridge hb).mp c))
  exact ⟨k,mt k⟩

-- 118:29-64 example PairedHarmonics | Write opposite equal terms as successive differences of the indicated prefixes.
def example_3_1_23_prefix (n : ℕ) : ℝ := if Even n then 0 else 1/rank (n/2)
def paired (n : ℕ) := example_3_1_23_prefix (n+1)-example_3_1_23_prefix n

lemma pairedValues (n : ℕ) : paired (2*n) = 1/rank n ∧ paired (2*n+1) = -(1/rank n) := by
  have h : ¬ Even (2*n+1) := by rintro ⟨k,hk⟩; omega
  simp [paired,example_3_1_23_prefix,h,show Even (2*n+1+1) from ⟨n+1,by omega⟩,
    show (2*n+1)/2 = n by omega]

-- 118:29-64 example ConditionalZero | Ordered sum zero but the absolute values contain a harmonic subseries.
theorem example_3_1_23 : sums paired 0 ∧ ¬ conv (fun n => |paired n|) := by
  constructor
  · have u : Tendsto (fun n : ℕ => n/2) atTop atTop :=
      tendsto_atTop.mpr fun b => (eventually_ge_atTop (2*b)).mono fun n hn => by omega
    have t : Tendsto example_3_1_23_prefix atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (example_3_1_1.1.comp u) ?_ ?_
      all_goals intro n; simp only [Function.comp_apply,example_3_1_23_prefix]
                split <;> first | exact le_rfl | exact (p106_l26.1 _).le
    have e : part paired = example_3_1_23_prefix := by
      ext n
      simp only [part,definition_3_1_18,paired,Finset.sum_range_sub,show example_3_1_23_prefix 0 = 0 by
        simp [example_3_1_23_prefix], sub_zero]
    rw [sums,definition_3_1_20,e]; exact t
  · intro h
    have t := (definition_3_1_21.mp h).comp_injective oddInc.injective
    apply example_3_1_21.2.2.1
    apply (positiveBridge (fun n => (p106_l26.1 n).le)).mpr
    exact t.congr fun n => by
      change |paired (2*n)| = _
      rw [(pairedValues n).1,abs_of_pos (p106_l26.1 n)]

-- 118:48-64 counterexample DoubleBlockEquality | The doubled block still attains its bound at one.
theorem p118_l48_obstruction : 2*(H 2-H 1) = 1 := by rw [p108_l47_obstruction]; norm_num

-- 118:48-64 correction DoubleBlockBound | A weak separation of one already contradicts the Cauchy test.
theorem p118_l48_corrected {n : ℕ} (h : 0 < n) : 1 ≤ 2*(H (2*n)-H n) := by
  linarith [p108_l47_corrected h]

-- 119:52-94 example ReciprocalSquares | Telescoping comparison, its finite formula and the Basel sum.
theorem example_3_1_24 :
    (∀ n, part (fun i => 1/(rank i*(rank i+1))) n = 1-1/rank n) ∧
    sums (fun i => 1/(rank i*(rank i+1))) 1 ∧
    sums (fun i => 1/(rank i)^2) (Real.pi^2/6) := by
  have t (n) : part (fun i => 1/(rank i*(rank i+1))) n = 1-1/rank n := by
    induction n with
    | zero => simp [rank,part,definition_3_1_18]
    | succ n ih =>
      rw [part,definition_3_1_18,Finset.sum_range_succ]
      change part _ n + _ = _
      rw [ih,show rank (n+1) = rank n+1 by simp [rank]]
      have := rank_pos n
      field_simp; ring
  refine ⟨t,?_,?_⟩
  · rw [sums,definition_3_1_20,funext t]
    simpa using example_3_1_1.1.const_sub 1
  · have k := hasSum_zeta_two.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def,Finset.sum_range_succ',sums,definition_3_1_20,part,
      definition_3_1_18,rank] using k

-- 119:95-101 example SignedComparisonFailure | Negative ranks are below zero but do not even vanish.
theorem example_3_1_25 : (∀ n, -rank n < 0) ∧ conv (fun _ => 0) ∧ ¬ conv (fun n => -rank n) :=
  ⟨fun n => neg_neg_of_pos (rank_pos n),⟨0,by simpa [spike] using (show sums (fun n => spike 0 n) 0 from spikeSum 0)⟩,
    fun h => not_tendsto_atBot_of_tendsto_nhds (corollary_3_1_7 h) (tendsto_neg_atTop_atBot.comp rankTop)⟩

-- 119:102-120:13 corollary MajorantTest | The majorant may have arbitrary signs on an initial segment.
theorem corollary_3_1_8 (h : ∀ᶠ n in atTop, |a n| ≤ b n) (c : conv b) :
    conv (fun n => |a n|) := by
  have e : b =ᶠ[atTop] fun n => |b n| := h.mono fun i hi =>
    (abs_of_nonneg ((abs_nonneg _).trans hi)).symm
  exact (theorem_3_1_8 (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    (h.mono fun n k => k.trans (le_abs_self _))).1 ((corollary_3_1_6 e).mp c)

-- 120:14-26 example SineSquareMajorant | Absolute convergence follows by comparison with reciprocal squares.
theorem example_3_1_26 : conv (fun n => |Real.sin (rank n)/(rank n)^2|) := by
  refine corollary_3_1_8 (.of_forall fun n => ?_) ⟨_,example_3_1_24.2.2⟩
  rw [abs_div,abs_of_nonneg (sq_nonneg (rank n))]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (sq_nonneg _)

abbrev InclusiveBlock := @p116_l06
abbrev PrefixSum := @definition_3_1_18
abbrev OrderedSeries := @definition_3_1_16
abbrev SeriesTerm := @definition_3_1_17
abbrev SeriesConverges := @definition_3_1_19
abbrev OrderedSum := @definition_3_1_20
abbrev SeriesCauchy := @theorem_3_1_6
abbrev FiniteTermChanges := @corollary_3_1_6
abbrev TermTest := @corollary_3_1_7
abbrev GeometricSeries := @example_3_1_20
abbrev HarmonicSeries := @example_3_1_21
abbrev Parentheses := @example_3_1_22
abbrev AbsoluteConvergence := @definition_3_1_21
abbrev AbsoluteImpliesOrdered := @p118_l25
abbrev NonnegativeCriterion := @theorem_3_1_7
abbrev Comparison := @theorem_3_1_8
abbrev PairedHarmonics := @example_3_1_23_prefix
abbrev ConditionalZero := @example_3_1_23
abbrev DoubleBlockEquality := @p118_l48_obstruction
abbrev DoubleBlockBound := @p118_l48_corrected
abbrev ReciprocalSquares := @example_3_1_24
abbrev SignedComparisonFailure := @example_3_1_25
abbrev MajorantTest := @corollary_3_1_8
abbrev SineSquareMajorant := @example_3_1_26

end
end Zorich.MathematicalAnalysis1.Chapter03
