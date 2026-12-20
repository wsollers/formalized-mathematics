import Lebl.BasicAnalysis1.Chapter03.Extrema
import Mathlib.Analysis.Polynomial.Basic

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Polynomial
open scoped Topology
variable {p : Polynomial ℝ}

abbrev p134_l55 (p : Polynomial ℝ) := p.Monic
abbrev MonicPolynomial := p134_l55
def unitLead (p : Polynomial ℝ) := p * C p.leadingCoeff⁻¹
theorem p134_l28 (n : p ≠ 0) : (unitLead p).Monic ∧
    (unitLead p).natDegree = p.natDegree ∧ ∀ x, (unitLead p).eval x = p.eval x / p.leadingCoeff := by
  have l := leadingCoeff_ne_zero.mpr n
  refine ⟨?_,natDegree_mul_C (inv_ne_zero l),fun x => by simp [unitLead,div_eq_mul_inv]⟩
  rw [Monic,unitLead,leadingCoeff_mul,leadingCoeff_C,mul_inv_cancel₀ l]
abbrev NormalizeLeadingTerm := @p134_l28

theorem p134_l34 (b : ℕ → ℝ) (d : ℕ) {x : ℝ} (hx : 1 ≤ |x|) :
    |(∑ i ∈ Finset.range d, b i*x^i)/x^d| ≤ (∑ i ∈ Finset.range d, |b i|)/|x| := by
  have v : 0 < |x| := zero_lt_one.trans_le hx
  rw [abs_div,abs_pow,div_le_div_iff₀ (pow_pos v d) v]
  apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) v.le)
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [abs_mul,abs_pow,mul_assoc,← pow_succ]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (Finset.mem_range.mp hi)) (abs_nonneg _)
abbrev LowerTermsEstimate := p134_l34
theorem p135_l03 (b : ℕ → ℝ) (d : ℕ) :
    Tendsto (fun n : ℕ => (∑ i ∈ Finset.range d, b i*(n:ℝ)^i)/(n:ℝ)^d) atTop (𝓝 0) := by
  have t : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range d, |b i|)/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (∑ i ∈ Finset.range d, |b i|)
  refine Metric.tendsto_nhds.mpr fun ε e => ?_
  filter_upwards [eventually_ge_atTop 1,t.eventually (gt_mem_nhds e)] with n k h
  rw [Real.dist_eq,sub_zero]
  have l : 1 ≤ |(n:ℝ)| := by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast k
  apply (p134_l34 b d l).trans_lt
  rwa [abs_of_nonneg (Nat.cast_nonneg _)]
abbrev LowerTermsVanish := p135_l03

theorem p135_l21 (b : ℕ → ℝ) (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧
      -(∑ i ∈ Finset.range d, b i*(n:ℝ)^i) < (n:ℝ)^d ∧
      (∑ i ∈ Finset.range d, b i*(-(n:ℝ))^i) < (n:ℝ)^d := by
  obtain ⟨n,h⟩ := exists_nat_gt (max 1 (∑ i ∈ Finset.range d, |b i|))
  obtain ⟨l,r⟩ := max_lt_iff.mp h
  have p := zero_lt_one.trans l
  have k (x : ℝ) (e : |x| = n) : |∑ i ∈ Finset.range d, b i*x^i| < (n:ℝ)^d := by
    have u := p134_l34 b d (x := x) (by rw [e]; exact l.le)
    rw [abs_div,abs_pow,e] at u
    exact (div_lt_iff₀ (pow_pos p d)).mp (u.trans_lt ((div_lt_one p).mpr r)) |>.trans_eq
      (one_mul _)
  exact ⟨n,by exact_mod_cast p,(neg_le_abs _).trans_lt (k n (abs_of_pos p)),
    (le_abs_self _).trans_lt (k (-(n:ℝ)) (by rw [abs_neg,abs_of_pos p]))⟩
abbrev DominantIntegerPower := p135_l21

theorem p135_l28 {d : ℕ} (h : Odd d) (x : ℝ) : (-x)^d = -(x^d) := h.neg_pow x
abbrev NegateOddPower := @p135_l28
abbrev p136_l29 := @p135_l28
abbrev OddPowerSignHint := @p136_l29

theorem monicRight (h : p.Monic) (d : 0 < p.natDegree) : Tendsto p.eval atTop atTop :=
  p.tendsto_atTop_of_leadingCoeff_nonneg (natDegree_pos_iff_degree_pos.mp d)
    (by rw [h.leadingCoeff]; exact zero_le_one)
theorem p135_l09 (h : p.Monic) (d : 0 < p.natDegree) :
    ∃ M : ℕ, 0 < M ∧ 0 < p.eval (M:ℝ) :=
  ((eventually_gt_atTop 0).and
    ((monicRight h d).comp tendsto_natCast_atTop_atTop |>.eventually (eventually_gt_atTop 0))).exists
abbrev PositiveIntegerSample := @p135_l09
theorem p135_l25 (h : p.Monic) (d : Odd p.natDegree) : Tendsto p.eval atBot atBot := by
  have k : 0 < (p.comp (-X)).natDegree := by simpa [natDegree_comp] using d.pos
  have l : (p.comp (-X)).leadingCoeff ≤ 0 := by
    rw [comp_neg_X_leadingCoeff_eq,d.neg_one_pow,h.leadingCoeff]; norm_num
  have t := (p.comp (-X)).tendsto_atBot_of_leadingCoeff_nonpos
    (natDegree_pos_iff_degree_pos.mp k) l
  simpa [Function.comp_def] using t.comp (tendsto_neg_atBot_atTop (G := ℝ))
abbrev OddMonicNegativeTail := @p135_l25
theorem exercise_3_3_5 (h : p.Monic) (d : Odd p.natDegree) :
    ∃ K : ℕ, 0 < K ∧ p.eval (-(K:ℝ)) < 0 := by
  have t := (p135_l25 h d).comp (tendsto_neg_atTop_atBot.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact ((eventually_gt_atTop 0).and (t.eventually (eventually_lt_atBot 0))).exists
abbrev OddNegativeIntegerSample := @exercise_3_3_5
theorem proposition_3_3_10 (d : Odd p.natDegree) : ∃ x : ℝ, p.eval x = 0 := by
  have n : p ≠ 0 := by intro e; simp [e] at d
  obtain ⟨h,r,v⟩ := p134_l28 n
  have k : Odd (unitLead p).natDegree := r.symm ▸ d
  obtain ⟨K,l,u⟩ := exercise_3_3_5 h k
  obtain ⟨M,m,w⟩ := p135_l09 h k.pos
  obtain ⟨x,_,z⟩ := lemma_3_3_7 (show -(K:ℝ) < M by
    exact (neg_lt_zero.mpr (by exact_mod_cast l)).trans (by exact_mod_cast m))
    (unitLead p).continuous.continuousOn u w
  rw [v,div_eq_zero_iff] at z
  exact ⟨x,z.resolve_right (leadingCoeff_ne_zero.mpr n)⟩
abbrev OddDegreeRoot := @proposition_3_3_10
theorem example_3_3_11 (k : ℕ) (d : 0 < k) {y : ℝ} (e : 0 < y) :
    ∃ x : ℝ, 0 < x ∧ x^k = y := by
  obtain ⟨b,l,r⟩ := ((eventually_gt_atTop (0:ℝ)).and
    ((tendsto_pow_atTop d.ne').eventually (eventually_gt_atTop y))).exists
  obtain ⟨x,m,t⟩ := intermediate_value_Ioo l.le (continuous_id.pow k).continuousOn
    (show y ∈ Ioo ((0:ℝ)^k) (b^k) from ⟨by simpa [zero_pow d.ne'] using e,r⟩)
  exact ⟨x,m.1,t⟩
abbrev PositiveRootByIntermediateValue := example_3_3_11

theorem monicEvenLeft (h : p.Monic) (e : Even p.natDegree) (d : 0 < p.natDegree) :
    Tendsto p.eval atBot atTop := by
  have k : (p.comp (-X)).Monic := by
    rw [Monic,comp_neg_X_leadingCoeff_eq,e.neg_one_pow,h.leadingCoeff,one_mul]
  have t := monicRight k (by simpa [natDegree_comp] using d)
  simpa [Function.comp_def] using t.comp (tendsto_neg_atBot_atTop (G := ℝ))
theorem exercise_3_3_6 (h : p.Monic) (e : Even p.natDegree) (d : 0 < p.natDegree)
    (z : p.eval 0 < 0) : ∃ x y : ℝ, x < 0 ∧ 0 < y ∧ x ≠ y ∧ p.eval x = 0 ∧ p.eval y = 0 := by
  obtain ⟨a,l,u⟩ := ((eventually_lt_atBot 0).and
    ((monicEvenLeft h e d).eventually (eventually_gt_atTop 0))).exists
  obtain ⟨b,r,v⟩ := ((eventually_gt_atTop 0).and
    ((monicRight h d).eventually (eventually_gt_atTop 0))).exists
  obtain ⟨x,m,s⟩ := intermediate_value_Ioo' l.le p.continuous.continuousOn ⟨z,u⟩
  obtain ⟨y,n,t⟩ := lemma_3_3_7 r p.continuous.continuousOn z v
  exact ⟨x,y,m.2,n.1,(m.2.trans n.1).ne,s,t⟩
abbrev TwoRootsAroundOrigin := @exercise_3_3_6
theorem exercise_3_3_9 (h : BoundedOn p.eval univ) : ∃ k, p = C k := by
  obtain ⟨M,b⟩ := h
  refine ⟨_,eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_not_pos ?_)⟩
  intro d
  obtain ⟨x,hx⟩ := ((p.abs_tendsto_atTop (natDegree_pos_iff_degree_pos.mp d)).eventually
    (eventually_gt_atTop M)).exists
  exact hx.not_ge (b x trivial)
abbrev BoundedPolynomialConstant := @exercise_3_3_9
theorem exercise_3_3_16 (h : p.Monic) (e : Even p.natDegree) :
    ∃ x : ℝ, ∀ y, p.eval x ≤ p.eval y := by
  rcases Nat.eq_zero_or_pos p.natDegree with k|d
  · rw [eq_C_of_natDegree_eq_zero k]; exact ⟨0,fun _ => by simp⟩
  apply p.continuous.exists_forall_le
  rw [cocompact_eq_atBot_atTop,tendsto_sup]
  exact ⟨monicEvenLeft h e d,monicRight h d⟩
abbrev EvenMonicMinimum := @exercise_3_3_16
theorem exercise_3_3_17 (h : range p.eval = univ) : Odd p.natDegree := by
  have s : Function.Surjective p.eval := range_eq_univ.mp h
  have n : p ≠ 0 := by
    obtain ⟨x,k⟩ := s 1
    rintro rfl; simp at k
  obtain ⟨u,q,v⟩ := p134_l28 n
  rcases Nat.even_or_odd p.natDegree with e|e
  · obtain ⟨x,t⟩ := exercise_3_3_16 u (by rwa [q])
    obtain ⟨y,r⟩ := s (((unitLead p).eval x-1)*p.leadingCoeff)
    have k := t y
    dsimp only at r
    rw [v y,r,mul_div_cancel_right₀ _ (leadingCoeff_ne_zero.mpr n)] at k
    linarith
  exact e
abbrev OntoPolynomialHasOddDegree := @exercise_3_3_17

end Lebl.BasicAnalysis1.Chapter03
