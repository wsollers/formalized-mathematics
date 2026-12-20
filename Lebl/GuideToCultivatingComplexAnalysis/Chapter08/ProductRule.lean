import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Tails
import Mathlib.Analysis.Normed.Group.Tannery

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Set Filter Metric Complex Chapter02 Chapter03
open scoped Topology
variable {U K : Set ℂ} {F : ℕ → ℂ → ℂ}

lemma derivedTails (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) (s : K ⊆ U) (k : IsCompact K) :
    UniformAbsolute (fun i => deriv (F i)) K := by
  obtain ⟨r,p,b,_,t⟩ := p084_l60 o k s
  apply tailsIff.mpr
  intro ε e
  obtain ⟨N,q⟩ := tailsIff.mp (normSeriesOn o d h t b) (ε/2*r) (by positivity)
  refine ⟨N,fun m n a l z hz => ?_⟩
  let J := Finset.Ico m n
  choose c v w using fun i => Complex.exists_norm_eq_mul_self (deriv (F i) z)
  let H := fun x => ∑ i ∈ J, c i * (F i x - 1)
  have D x (hx : x ∈ U) : HasDerivAt H (∑ i ∈ J, c i * deriv (F i) x) x := by
    simpa only [H] using (HasDerivAt.fun_sum (u := J) fun i _ =>
      (((d i x hx).hasDerivAt.sub_const 1).const_mul (c i)))
  have j : closedBall z r ⊆ ⋃ y ∈ K, closedBall y r :=
    fun _ hx => mem_iUnion₂.mpr ⟨z,hz,hx⟩
  have u : DifferentiableOn ℂ H (closedBall z r) := fun x hx =>
    (D x (t (j hx))).differentiableAt.differentiableWithinAt
  have A : ‖deriv H z‖ ≤ (ε/2*r)/r := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le p
      ⟨u.mono ball_subset_closedBall,u.continuousOn.mono closure_ball_subset_closedBall⟩
    intro x hx
    exact (norm_sum_le _ _).trans (by
      simpa [norm_mul,v,J,delta] using (q m n a l x (j (sphere_subset_closedBall hx))).le)
  have B : deriv H z = ((∑ i ∈ J, ‖deriv (F i) z‖ : ℝ) : ℂ) := by
    rw [(D z (s hz)).deriv,Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (w i).symm
  rw [B,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    mul_div_cancel_right₀ _ p.ne'] at A
  exact A.trans_lt (half_lt_self e)

def omitted (F : ℕ → ℂ → ℂ) (i : ℕ) := prodValue (mask F {i})
def productTerm (F : ℕ → ℂ → ℂ) (i : ℕ) (z : ℂ) := deriv (F i) z * omitted F i z

lemma omittedBounds (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) (s : K ⊆ U) (k : IsCompact K) :
    ∃ B : ℝ, 0 < B ∧ ∀ i z, z ∈ K → ‖omitted F i z‖ ≤ B ∧
      ∀ N, ‖prodSeq (mask F {i}) N z‖ ≤ B := by
  have t := normSeriesOn o d h s k
  obtain ⟨M,b⟩ := (p198_l49 k (fun i =>
    (((p027_l15 o).mp (d i)).continuousOn.mono s).sub continuousOn_const) t).2
  refine ⟨Real.exp M,Real.exp_pos M,fun i z hz => ?_⟩
  have u (N) : ‖prodSeq (mask F {i}) N z‖ ≤ Real.exp M := by
    refine le_trans ?_ (exercise_8_1_1_b t.1 b N z hz)
    unfold major prodSeq prefixProd
    rw [norm_prod]
    apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    intro j _
    by_cases l : j = i
    · simp [mask,l]
    simpa [mask,l,delta,add_comm] using norm_add_le (F j z - 1) 1
  exact ⟨le_of_tendsto (prodExists (maskNormal o d h {i}) (s hz)).hasProd.tendsto_prod_nat.norm
    (Eventually.of_forall u),u⟩

lemma derivPrefixLimit (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) :
    CompactLimit (fun n => deriv (prodSeq F n)) (deriv (prodValue F)) U := by
  simpa using (theorem_3_4_5 o (prodLimit h) (seqDiff d)).2 1

theorem exercise_8_1_5 (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) :
    (∀ K ⊆ U, IsCompact K → UniformAbsolute (productTerm F) K) ∧
    ∀ z ∈ U, HasSum (fun i => productTerm F i z) (deriv (prodValue F) z) := by
  have T (K) (s : K ⊆ U) (k : IsCompact K) : UniformAbsolute (productTerm F) K := by
    obtain ⟨B,p,b⟩ := omittedBounds o d h s k
    refine tailCompare (derivedTails o d h s k) p (Eventually.of_forall fun i z hz => ?_)
    rw [productTerm,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (b i z hz).1 (norm_nonneg _)
  refine ⟨T,fun z hz => ?_⟩
  have s := singleton_subset_iff.mpr hz
  obtain ⟨B,p,b⟩ := omittedBounds o d h s isCompact_singleton
  let A := fun N i => if i < N then deriv (F i) z * prodSeq (mask F {i}) N z else 0
  have w (i) : Tendsto (fun N => A N i) atTop (𝓝 (productTerm F i z)) := by
    apply ((prodExists (maskNormal o d h {i}) hz).hasProd.tendsto_prod_nat.const_mul
      (deriv (F i) z)).congr'
    filter_upwards [eventually_gt_atTop i] with N hn
    simp [A,hn,prodSeq,prefixProd]
  have l := tendsto_tsum_of_dominated_convergence (f := A)
    (((derivedTails o d h s isCompact_singleton).1 z rfl).mul_right B) w
    (Eventually.of_forall fun N i => by
      by_cases l : i < N
      · simp only [A,l,if_true,norm_mul]
        exact mul_le_mul_of_nonneg_left ((b i z rfl).2 N) (norm_nonneg _)
      simp only [A,if_neg l,norm_zero]; positivity)
  have E (N) : (∑' i, A N i) = deriv (prodSeq F N) z := by
    rw [tsum_eq_sum (s := Finset.range N) (fun i hi => if_neg (mt Finset.mem_range.mpr hi))]
    unfold prodSeq prefixProd
    rw [deriv_fun_finsetProd (f := F) (fun i _ => d i z hz)]
    apply Finset.sum_congr rfl
    intro i hi
    have e : prodSeq (mask F {i}) N z = ∏ j ∈ (Finset.range N).erase i, F j z := by
      unfold prodSeq prefixProd
      rw [← Finset.mul_prod_erase _ _ hi,show mask F {i} i z = 1 by simp [mask],one_mul]
      exact Finset.prod_congr rfl fun j hj => by simp [mask,(Finset.mem_erase.mp hj).1]
    rw [if_pos (Finset.mem_range.mp hi),smul_eq_mul,mul_comm]; exact congrArg (· * deriv (F i) z) e
  have eq := tendsto_nhds_unique (l.congr E)
    ((derivPrefixLimit o d h _ s isCompact_singleton).tendsto_at (mem_singleton z))
  rw [← eq]
  exact ((T _ s isCompact_singleton).1 z rfl).of_norm.hasSum
abbrev InfiniteProductRule := @exercise_8_1_5

theorem exercise_8_2_9 (o : IsOpen U) (d : ∀ i, Holomorphic (F i) U)
    (h : normalProduct F U) (v : ∀ i z, z ∈ U → F i z ≠ 0) :
    CompactLimit (fun n z => ∑ i ∈ Finset.range n, deriv (F i) z / F i z)
      (fun z => deriv (prodValue F) z / prodValue F z) U := by
  have V z (hz : z ∈ U) : prodValue F z ≠ 0 := fun e => by
    obtain ⟨i,q⟩ := (corollary_8_1_9 o d h).2 z hz |>.mp e
    exact v i z hz q
  have E i z (hz : z ∈ U) : productTerm F i z / prodValue F z = deriv (F i) z / F i z := by
    have q : prodValue F z = F i z * omitted F i z := by simpa [omitted] using maskSplit o d h {i} hz
    rw [div_eq_div_iff (V z hz) (v i z hz),q,productTerm]; ring
  intro K s k
  rcases K.eq_empty_or_nonempty with rfl|j
  · exact Metric.tendstoUniformlyOn_iff.mpr fun ε _ => Eventually.of_forall fun _ _ hz => hz.elim
  have C := ((p027_l15 o).mp (corollary_8_1_9 o d h).1).continuousOn.mono s
  obtain ⟨w,hw,b⟩ := k.exists_isMinOn j C.norm
  have m := norm_pos_iff.mpr (V w (s hw))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε e
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (p044_l47 ((exercise_8_1_5 o d h).1 K s k)) (ε*‖prodValue F w‖) (by positivity)] with N t
  intro z hz
  simp_rw [← E _ z (s hz),← Finset.sum_div]
  rw [dist_eq_norm,← sub_div,norm_div,div_lt_iff₀ (norm_pos_iff.mpr (V z (s hz))),
    ← ((exercise_8_1_5 o d h).2 z (s hz)).tsum_eq,← dist_eq_norm]
  exact (t z hz).trans_le (mul_le_mul_of_nonneg_left (b hz) e.le)
abbrev CompactLogDerivative := @exercise_8_2_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
