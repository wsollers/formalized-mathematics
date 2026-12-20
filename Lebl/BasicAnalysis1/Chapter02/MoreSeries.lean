import Lebl.BasicAnalysis1.Chapter02.Rearrangements
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x y : Sequence} {a b p : ℝ}

def roots (x : Sequence) : Sequence := fun i => |x i| ^ reciprocal i
theorem rootsPos (x : Sequence) (i : ℕ) : 0 ≤ roots x i := Real.rpow_nonneg (abs_nonneg _) _
theorem rootPower (x : Sequence) (i : ℕ) : (roots x i)^(i+1) = |x i| := by
  simpa [roots,reciprocal,idx,one_div] using
    Real.rpow_inv_natCast_pow (abs_nonneg (x i)) (Nat.succ_ne_zero i)
theorem rootsHigh (x : Sequence) : 0 ≤ eHigh (roots x) :=
  le_limsup_of_frequently_le (Frequently.of_forall fun i => by
    change (0:EReal) ≤ ↑(roots x i); exact_mod_cast rootsPos x i)
theorem proposition_2_6_1 :
    (eHigh (roots x) < 1 → absolute x) ∧ (1 < eHigh (roots x) → ¬seriesConv x) := by
  constructor
  · intro e
    obtain ⟨r,l,u⟩ := EReal.exists_between_coe_real e
    have p : 0 < r := by exact_mod_cast (rootsHigh x).trans_lt l
    have q : r < 1 := by exact_mod_cast u
    apply absoluteBridge.mpr
    apply Summable.of_norm_bounded_eventually ((summable_nat_add_iff 1).mpr
      (hasSum_geometric_of_lt_one p.le q).summable)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_lt_of_limsup_lt l (by isBoundedDefault)] with i hi
    rw [Real.norm_eq_abs,← rootPower]
    exact pow_le_pow_left₀ (rootsPos x i) (EReal.coe_lt_coe_iff.mp hi).le _
  · intro e c
    apply e.not_ge
    apply limsup_le_of_le (by isBoundedDefault)
    filter_upwards [(proposition_2_5_9 c).abs.eventually
      (gt_mem_nhds (show |(0:ℝ)| < 1 by norm_num))] with i hi
    have l := Real.rpow_le_one (abs_nonneg (x i)) hi.le (one_div_pos.mpr (idxPos i)).le
    change ↑(roots x i) ≤ (1:EReal)
    exact_mod_cast (show roots x i ≤ 1 from l)
abbrev RootTest := @proposition_2_6_1
theorem p100_l96 (h : eHigh (roots x) = ⊤) : ¬bounded (roots x) ∧ ¬bounded x := by
  have u : ¬bounded (roots x) := by
    rintro ⟨B,t⟩
    have e : eHigh (roots x) ≤ ↑B := limsup_le_of_le (by isBoundedDefault)
      (Eventually.of_forall fun i => EReal.coe_le_coe ((le_abs_self _).trans (t i)))
    exact (EReal.coe_lt_top _).not_ge (h ▸ e)
  refine ⟨u,?_⟩
  rintro ⟨B,t⟩
  apply u; refine ⟨max 1 B,fun i => ?_⟩
  rw [abs_of_nonneg (rootsPos x i)]
  by_cases e : roots x i ≤ 1
  · exact e.trans (le_max_left ..)
  · have g := pow_le_pow_right₀ (le_of_not_ge e) (Nat.succ_pos i)
    rw [pow_one,rootPower] at g
    exact (g.trans (t i)).trans (le_max_right ..)
abbrev InfiniteRootUnbounded := @p100_l96

theorem proposition_2_6_2 (m : Antitone x) (p : ∀ i, 0 < x i) (t : Lim x 0) :
    seriesConv (alternating x) := by
  obtain ⟨a,g⟩ := m.tendsto_alternating_series_of_tendsto_zero t
  have e : alternating x = fun i => -1*((-1:ℝ)^i*x i) := by
    ext i; unfold alternating swing; rw [pow_succ',mul_assoc]
  rw [e]; exact ⟨_,scaleOrdered (-1) (x := fun i => (-1)^i*x i) (a := a) g⟩
abbrev AlternatingTest := @proposition_2_6_2
theorem p101_l50 (m : Antitone x) (p : ∀ i, 0 < x i) :
    Antitone (fun k => prefixSum (alternating x) (2*k)) ∧
    ∀ k, prefixSum (alternating x) (2*k) ∈ Icc (-x 0) 0 := by
  let s := prefixSum (alternating x)
  have e (k : ℕ) : s (2*(k+1)) = s (2*k)-x (2*k)+x (2*k+1) := by
    unfold s; rw [Nat.mul_succ,remark_2_5_3,remark_2_5_3]
    simp only [alternating,show swing (2*k) = -1 from swingOdd k,
      show swing (2*k+1) = 1 from swingEven k]; ring
  have u : Antitone (fun k => s (2*k)) := antitone_nat_of_succ_le fun k => by
    rw [e]; linarith [m (Nat.le_succ (2*k))]
  have g (k : ℕ) : -x 0 ≤ s (2*k)-x (2*k) := by
    induction k with
    | zero => simp [s,prefixSum]
    | succ k ih =>
      rw [e]; linarith [m (show 2*k+1 ≤ 2*(k+1) by omega)]
  exact ⟨u,fun k => ⟨by change -x 0 ≤ s (2*k); linarith [g k,p (2*k)],
    (u (Nat.zero_le k)).trans_eq (by simp [s,prefixSum])⟩⟩
abbrev AlternatingEvenBounds := @p101_l50
theorem p102_l03 (t : Lim x 0) :
    ∃ y : Sequence, Conditional y ∧ ∀ i, |x i| ≤ |y i| := by
  let r : Sequence := fun i => |x i| + reciprocal i
  have p (i : ℕ) : 0 < r i :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) (one_div_pos.mpr (idxPos _))
  have z : Lim r 0 := by simpa [r] using t.abs.add example_2_1_4
  have b := proposition_2_1_7 (x := r) ⟨_,z⟩
  have d (i) : r i ≤ upper r i := (tailBounds b (le_refl i)).2
  have v (i) : 0 < upper r i := (p i).trans_le (d i)
  have u : Lim (upper r) 0 := z.limsup_eq ▸ (definition_2_3_1 b).1
  have w (i) : |alternating (upper r) i| = upper r i := by
    rw [alternating,abs_mul,swingAbs,one_mul,abs_of_pos (v i)]
  refine ⟨alternating (upper r),⟨proposition_2_6_2 (falling b) v u,?_⟩,fun i => ?_⟩
  · simp only [absolute,w]
    exact mt (proposition_2_5_16 (fun i => (one_div_pos.mpr (idxPos i)).le)
      (fun i => (le_add_of_nonneg_left (abs_nonneg (x i))).trans (d i))).1 example_2_5_11.2
  · rw [w]; exact (le_add_of_nonneg_right (one_div_pos.mpr (idxPos i)).le).trans (d i)
abbrev ArbitrarilySlowConditionalDecay := @p102_l03
theorem p102_l05 (h : 0 < p) :
    seriesConv (alternating (pTerm p)) ∧ (absolute (alternating (pTerm p)) ↔ 1 < p) := by
  have q (i) : 0 < pTerm p i := one_div_pos.mpr (Real.rpow_pos_of_pos (idxPos i) _)
  have m : Antitone (pTerm p) := fun i j e =>
    one_div_le_one_div_of_le (Real.rpow_pos_of_pos (idxPos i) _)
      (Real.rpow_le_rpow (idxPos i).le (idxMono e) h.le)
  have t : Lim (pTerm p) 0 := by
    unfold pTerm
    simpa [one_div,Function.comp_def,Pi.inv_def] using!
      ((tendsto_rpow_atTop h).comp idxTop).inv_tendsto_atTop
  have g i : |pTerm p i| = pTerm p i := abs_of_pos (q i)
  refine ⟨proposition_2_6_2 m q t,?_⟩
  simp only [absolute,alternating,abs_mul,swingAbs,one_mul,g,proposition_2_5_17]
abbrev AlternatingPowerThreshold := @p102_l05

def p104_l38 (x y : Sequence) (n : ℕ) := ∑ k ∈ Finset.range (n+1), x k*y (n-k)
abbrev Convolution := p104_l38
theorem swapConv (x y : Sequence) : Convolution x y = Convolution y x := by
  ext n; unfold Convolution p104_l38
  rw [← Finset.sum_range_reflect (fun k => y k*x (n-k))]
  apply Finset.sum_congr rfl
  intro i hi; have := Finset.mem_range.mp hi
  simp [Nat.sub_sub_self (show i ≤ n by omega),mul_comm]
theorem p105_l10 (x y : Sequence) (n : ℕ) : prefixSum (Convolution x y) n =
    ∑ i ∈ Finset.range n, x i*prefixSum y (n-i) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [remark_2_5_3,ih,Finset.sum_range_succ (fun i => x i*prefixSum y (n+1-i)),
      Convolution,p104_l38,Finset.sum_range_succ (fun i => x i*y (n-i)),← add_assoc,
      ← Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [show n+1-i = n-i+1 by omega,remark_2_5_3,mul_add]
    · simp [prefixSum]
abbrev ConvolutionPrefix := p105_l10

theorem mertensLeft (t : OrderedSum x a) (s : OrderedSum y b) (h : absolute x) :
    OrderedSum (Convolution x y) (a*b) := by
  obtain ⟨B,g⟩ := proposition_2_1_7 (x := prefixSum y) ⟨_,s⟩
  let f (n i : ℕ) := x i * prefixSum y (n-i)
  have c (i : ℕ) : Lim (fun n => f n i) (x i*b) := by
    have q : Tendsto (fun n : ℕ => n-i) atTop atTop :=
      tendsto_atTop.mpr fun k => eventually_atTop.mpr ⟨k+i,fun _ l => by omega⟩
    exact ((show Lim (prefixSum y) b from s).comp q).const_mul _
  have d (n i : ℕ) : ‖f n i‖ ≤ ‖x i‖*B := by
    unfold f; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by rw [Real.norm_eq_abs]; exact g _) (norm_nonneg _)
  have q := tendsto_tsum_of_dominated_convergence (f := f) (g := fun i => x i*b)
    ((absoluteBridge.mp h).norm.mul_right B) c (Eventually.of_forall d)
  rw [((unconditional h t).mul_right b).tsum_eq] at q
  apply q.congr'
  apply Eventually.of_forall
  intro n
  rw [p105_l10]
  apply tsum_eq_sum
  intro i hi
  have l := le_of_not_gt (mt Finset.mem_range.mpr hi)
  simp [f,Nat.sub_eq_zero_of_le l,prefixSum]
theorem theorem_2_6_5 (t : OrderedSum x a) (s : OrderedSum y b)
    (h : absolute x ∨ absolute y) : OrderedSum (Convolution x y) (a*b) := by
  rcases h with l|r
  · exact mertensLeft t s l
  · rw [swapConv,mul_comm]; exact mertensLeft s t r
abbrev MertensProduct := @theorem_2_6_5
theorem exercise_2_6_2 (u : absolute x) (v : absolute y) : absolute (Convolution x y) :=
  absoluteBridge.mpr (summable_norm_sum_mul_range_of_summable_norm
    (absoluteBridge.mp u).norm (absoluteBridge.mp v).norm).of_norm
abbrev AbsoluteCauchyProduct := @exercise_2_6_2

abbrev halfPower (i : ℕ) := (-1:ℝ)^i / Real.sqrt (idx i)
theorem example_2_6_6 : Conditional halfPower ∧
    (∀ n, 1 ≤ |Convolution halfPower halfPower n|) ∧
    ¬seriesConv (Convolution halfPower halfPower) := by
  have e : halfPower = fun i => (-1)*alternating (pTerm (1/2)) i := by
    ext i; unfold halfPower alternating swing pTerm; rw [Real.sqrt_eq_rpow,pow_succ]; ring
  have d : Conditional halfPower := by
    rw [e]
    obtain ⟨⟨a,t⟩,g⟩ := p102_l05 (p := 1/2) (by norm_num)
    exact ⟨⟨_,scaleOrdered _ t⟩,fun u => (by norm_num : ¬(1:ℝ)<1/2)
      (g.mp (by simpa [absolute] using u))⟩
  have l (n : ℕ) : 1 ≤ |Convolution halfPower halfPower n| := by
    let w (i : ℕ) := 1/(Real.sqrt (idx i)*Real.sqrt (idx (n-i)))
    have c : Convolution halfPower halfPower n =
        (-1:ℝ)^n * ∑ i ∈ Finset.range (n+1), w i := by
      rw [Convolution,p104_l38,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      unfold halfPower w
      rw [div_mul_div_comm,← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
      ring
    rw [c,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    apply le_trans _ (le_abs_self _)
    calc
      _ = ∑ _i ∈ Finset.range (n+1), 1/idx n := by simp [idx]; field_simp
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro i hi
        have := idxPos i; have := idxPos (n-i)
        apply one_div_le_one_div_of_le (by positivity)
        calc
          _ ≤ Real.sqrt (idx n)*Real.sqrt (idx n) :=
            mul_le_mul (Real.sqrt_le_sqrt (idxMono (Nat.le_of_lt_succ (Finset.mem_range.mp hi))))
              (Real.sqrt_le_sqrt (idxMono (Nat.sub_le ..))) (by positivity) (by positivity)
          _ = _ := Real.mul_self_sqrt (idxPos n).le
  refine ⟨d,l,fun s => ?_⟩
  have q := ge_of_tendsto (proposition_2_5_9 s).abs (Eventually.of_forall l)
  norm_num at q
abbrev ConditionalProductDiverges := example_2_6_6

end Lebl.BasicAnalysis1.Chapter02
