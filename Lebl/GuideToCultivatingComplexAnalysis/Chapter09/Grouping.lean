import Lebl.GuideToCultivatingComplexAnalysis.Chapter09.MittagLeffler
import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Cotangent
import Mathlib.Analysis.PSeries

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter09
open Set Metric Filter Complex Chapter03 Chapter05 Chapter08
open scoped Real
open scoped Topology

theorem exercise_9_4_1 :
    (∀ z ∈ integerComplement, ¬ Summable (fun p : ℤ => 1 / (z-p))) ∧
    CompactLimit (fun n z => ∑ i ∈ Finset.range n, fraction i z)
      (fun z => π*cot (π*z)-1/z) integerComplement := by
  constructor
  · intro z hz t
    have h := (summable_norm_iff.mpr t).comp_injective
      (show Function.Injective (fun n : ℕ => (n:ℤ)) from Nat.cast_injective)
    obtain ⟨N,b⟩ := exists_nat_gt ‖z‖
    apply Real.not_summable_one_div_natCast
    apply Summable.of_norm_bounded_eventually_nat (h.mul_left 2)
    filter_upwards [eventually_ge_atTop N] with i hi
    have l := b.trans_le (show (N:ℝ) ≤ i by exact_mod_cast hi)
    have v := (norm_nonneg _).trans_lt l
    have w : z ≠ (i:ℂ) := fun e => l.ne (by rw [e,norm_natCast])
    simp only [Function.comp_apply,Int.cast_natCast,norm_div,norm_one,
      Real.norm_of_nonneg v.le]
    rw [← mul_div_assoc,div_le_div_iff₀ v (norm_pos_iff.mpr (sub_ne_zero.mpr w))]
    have j := norm_sub_le z (i:ℂ)
    rw [norm_natCast] at j
    linarith
  intro K s k
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (exercise_8_2_6_c.1 K s k) ε e] with n j
  intro z hz
  simpa [cotPrefix,dist_eq_norm,sub_add_eq_sub_sub] using j z hz
abbrev IntegerUnorderedVersusPaired := exercise_9_4_1

theorem example_9_4_2 :
    (∀ z ∈ integerComplement, ∀ i : ℕ,
      1/(z+(i+1:ℂ)) + 1/(z-(i+1:ℂ)) = fraction i z) ∧
    CompactLimit cotPrefix (fun z => π*cot (π*z)) integerComplement ∧
    Chapter02.Holomorphic (fun z => π*cot (π*z)) integerComplement ∧
    ∀ i : ℤ, SimplePole (fun z => π*cot (π*z)) i ∧ Res (fun z => π*cot (π*z)) i = 1 := by
  refine ⟨fun z hz i => by rw [fractionsEq hz,cotTerm,add_comm],exercise_8_2_6_c.1,
    fun z hz => ?_,fun i => ?_⟩
  · simp only [cot]
    fun_prop (disch := exact sin_pi_mul_ne_zero hz)
  have a := (p203_l05 i).2 ((p203_l05 i).1.mpr ⟨i,rfl⟩)
  let F := fun z : ℂ => (π:ℂ)*cos (π*z)
  have b : AnalyticAt ℂ F i := by unfold F; fun_prop
  have c : F i ≠ 0 := by simpa only [(sineD _).deriv] using simpleDeriv a
  rw [show (fun z => π*cot (π*z)) = F/sine by ext z; simp [F,cot,sine,mul_div_assoc]]
  exact ⟨ratioPole b c a,by rw [proposition_5_3_5 b a,(sineD _).deriv]; exact div_self c⟩
abbrev SymmetricCotangentPoles := example_9_4_2

theorem p219_l23 (n : ℕ) (p : ℤ) :
    ((p:ℂ) ∈ closedBall 0 (n+1:ℝ) \ closedBall 0 (n:ℝ)) ↔ p.natAbs = n+1 := by
  simp only [Set.mem_sdiff,mem_closedBall,dist_zero_right,norm_intCast,← Int.cast_abs,
    ← Nat.cast_natAbs,not_le]
  norm_cast
  omega
abbrev IntegerDiscShells := p219_l23

theorem p219_l24 : (1:ℂ) ∈ closedBall 0 1 ∧ ¬ ‖fraction 1 1‖ < budget 1 := by
  constructor
  · simp
  rw [show fraction 1 1 = -(2:ℂ)/3 by norm_num [fraction],norm_div,norm_neg]
  norm_num [budget]
abbrev PairingMissesGeometricBudget := p219_l24

def weighted (n : ℕ) (z : ℂ) := -(n:ℂ)/(z-n)

theorem p219_l37 (z : ℂ) : Tendsto (fun n => weighted n z) atTop (𝓝 1) := by
  have t := (tendsto_const_sub_cobounded z).comp tendsto_natCast_atTop_cobounded
  have b := tendsto_inv₀_cobounded.comp t
  have e : ∀ᶠ n : ℕ in atTop, z-(n:ℂ) ≠ 0 :=
    (tendsto_norm_cobounded_atTop.comp t).eventually (eventually_gt_atTop 0) |>.mono
      fun _ j => norm_pos_iff.mp j
  have u : Tendsto (fun n : ℕ => 1-z*(z-(n:ℂ))⁻¹) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (tendsto_const_nhds (x := (1:ℂ))).sub (b.const_mul z)
  apply u.congr'
  filter_upwards [e] with n hn
  unfold weighted; field_simp; ring
abbrev WeightedTermsApproachOne := p219_l37

theorem p219_l38 (x : ℝ) (h : 0 < x) (n : ℕ) (l : x < n) : 1 < (weighted n x).re := by
  rw [show weighted n x = (((n:ℝ)/(n-x) : ℝ):ℂ) by
    unfold weighted; push_cast; rw [← neg_div_neg_eq,neg_neg,neg_sub],ofReal_re]
  exact (one_lt_div (by linarith : 0 < (n:ℝ)-x)).mpr (by linarith)
abbrev WeightedTermLowerBound := p219_l38

theorem example_9_4_3 (x : ℝ) (h : 0 < x) (T : ℕ → Finset ℕ)
    (m : ∀ i, (T i).Nonempty) (d : Pairwise (fun i j => Disjoint (T i) (T j))) :
    ¬ ∃ c : ℂ, Tendsto (fun N => ∑ i ∈ Finset.range N, ∑ n ∈ T i, weighted n x)
      atTop (𝓝 c) := by
  obtain ⟨M,l⟩ := exists_nat_gt x
  have v : ∀ᶠ i in atTop, ∀ n ∈ Finset.range M, n ∉ T i := by
    apply (eventually_all_finset _).mpr
    intro n _
    by_cases a : ∃ i, n ∈ T i
    · obtain ⟨i,b⟩ := a
      exact (eventually_gt_atTop i).mono fun j w => Finset.disjoint_left.mp (d w.ne) b
    exact Eventually.of_forall fun i t => a ⟨i,t⟩
  rintro ⟨c,t⟩
  have j := continuous_re.continuousAt.tendsto.comp ((t.comp (tendsto_add_atTop_nat 1)).sub t)
  simp only [Function.comp_apply,Finset.sum_range_succ,add_sub_cancel_left,sub_self,zero_re] at j
  obtain ⟨i,u,w⟩ := (v.and (j.eventually (gt_mem_nhds one_pos))).exists
  have r (n) (b : n ∈ T i) : 1 < (weighted n x).re :=
    p219_l38 x h n (l.trans_le (by exact_mod_cast
      (le_of_not_gt fun t => u n (Finset.mem_range.mpr t) b : M ≤ n)))
  simp only [Function.comp_apply,re_sum] at w
  obtain ⟨n,b⟩ := m i
  exact w.not_ge ((r n b).le.trans (Finset.single_le_sum
    (fun k y => zero_le_one.trans (r k y).le) b))
abbrev NoFiniteGroupingWorks := example_9_4_3

def correction (n : ℕ) (z : ℂ) := ∑ i ∈ Finset.range (n*(2*n)), (z/n)^i

lemma bernoulli (n : ℕ) (v : 0 < (n:ℝ)) {r : ℝ} (h : 0 ≤ r)
    (u : r ≤ ((n:ℝ)-1)/n) : r^n ≤ 1/2 := by
  have a : 2 ≤ (1+1/(n:ℝ))^n := by
    have b := one_add_mul_le_pow (by linarith [one_div_pos.mpr v] : -2 ≤ 1/(n:ℝ)) n
    rwa [mul_one_div_cancel v.ne',one_add_one_eq_two] at b
  have b : r * (1+1/(n:ℝ)) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ 1+1/(n:ℝ))).trans
    field_simp; nlinarith
  have w := pow_le_pow_left₀ (by positivity) b n
  rw [mul_pow,one_pow] at w
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    ((mul_le_mul_of_nonneg_left a (by positivity)).trans w)

theorem exercise_9_4_2 (n : ℕ) (h : 0 < n) :
    Rat {OnePoint.infty} (correction n) ∧
    ∀ z ∈ closedBall (0:ℂ) ((n:ℝ)-1), ‖weighted n z - correction n z‖ < (1/2:ℝ)^n := by
  constructor
  · apply linearSum (ratLinear _) _ (fun i z => (z/(n:ℂ))^i)
    intro i hi
    clear hi
    simp only [div_eq_mul_inv]
    have a : Rat {OnePoint.infty} (fun z => z*(n:ℂ)⁻¹) := .mul (.coord rfl) (.const _)
    induction i with
    | zero => simp only [pow_zero]; exact .const _
    | succ i ih => simp only [pow_succ]; exact .mul ih a
  intro z hz
  have v : 0 < (n:ℝ) := by exact_mod_cast h
  have l := mem_closedBall_zero_iff.mp hz
  let w := z/(n:ℂ)
  have b : ‖w‖ ≤ ((n:ℝ)-1)/n := by
    unfold w; rw [norm_div,norm_natCast]
    exact div_le_div_of_nonneg_right l v.le
  have j : ‖w‖ < 1 := b.trans_lt ((div_lt_one v).mpr (by linarith))
  have q : w ≠ 1 := fun e => j.ne (by rw [e,norm_one])
  have m : weighted n z - correction n z = w^(n*(2*n))/(1-w) := by
    have t : weighted n z = 1/(1-w) := by
      unfold weighted w
      rw [one_sub_div (by exact_mod_cast h.ne' : (n:ℂ) ≠ 0),div_div_eq_mul_div]
      rw [one_mul,← neg_div_neg_eq,neg_neg,neg_sub]
    rw [t,correction,geom_sum_eq q,← neg_div_neg_eq (w^_ - 1) (w-1),neg_sub,neg_sub]
    ring
  rw [m,norm_div,norm_pow,pow_mul]
  have c : 1/(n:ℝ) ≤ ‖1-w‖ := by
    have t := norm_sub_norm_le (1:ℂ) w
    rw [norm_one] at t
    linarith [show ((n:ℝ)-1)/n = 1-1/n by field_simp]
  have a := pow_le_pow_left₀ (by positivity) (bernoulli n v (norm_nonneg _) b) (2*n)
  have y : (n:ℝ) < 2^n := by
    have j' := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1) n
    norm_num at j'; linarith
  refine (div_le_div₀ (by positivity) a (by positivity) c).trans_lt ?_
  rw [two_mul,pow_add,div_div_eq_mul_div,div_one,one_div,inv_pow]
  field_simp; exact y
abbrev ExplicitGeometricCorrections := exercise_9_4_2

end Lebl.GuideToCultivatingComplexAnalysis.Chapter09
