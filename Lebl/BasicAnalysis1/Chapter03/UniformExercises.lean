import Lebl.BasicAnalysis1.Chapter03.Uniform
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Set Filter Real Polynomial
open scoped Topology NNReal
variable {S : Set ℝ} {a b c K : ℝ} {f g : ℝ → ℝ}

theorem exercise_3_4_6 (p : Polynomial ℝ) (d : 2 ≤ p.natDegree) : ¬Lip p.eval univ := by
  have n : p ≠ 0 := by intro e; simp [e] at d
  have e : (X : Polynomial ℝ).degree < p.degree := by
    rw [degree_X,degree_eq_natDegree n]; exact_mod_cast (show 1 < p.natDegree from d)
  have t := p.abs_div_tendsto_atTop_atTop_of_degree_gt X e X_ne_zero
  rintro ⟨k,h⟩
  obtain ⟨x,l,r⟩ := ((eventually_gt_atTop 1).and
    (t.eventually (eventually_gt_atTop (k+|p.eval 0|)))).exists
  have u : 0 < x := zero_lt_one.trans l
  rw [eval_X,abs_div,abs_of_pos u,lt_div_iff₀ u] at r
  have w := h x trivial 0 trivial
  rw [sub_zero,abs_of_pos u] at w
  nlinarith [abs_sub_abs_le_abs_sub (p.eval x) (p.eval 0),abs_nonneg (p.eval 0)]
abbrev HigherPolynomialNotLipschitz := exercise_3_4_6

theorem exercise_3_4_7 (h : ContinuousOn f (Ioo 0 1)) (w : BoundedOn f (Ioo 0 1)) :
    UniformContinuousOn (fun x => x*(1-x)*f x) (Ioo 0 1) := by
  obtain ⟨M,k⟩ := w
  let g := fun x => x*(1-x)*f x
  have u : ContinuousOn g (Ioo 0 1) :=
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).mul h
  have z (x) (t : Limit (Ioo 0 1) (fun y => y*(1-y)) x 0) : Limit (Ioo 0 1) g x 0 := by
    refine Metric.tendsto_nhds.mpr fun ε e => ?_
    have l : Tendsto (fun y => |y*(1-y)| * M) (punct (Ioo 0 1) x) (𝓝 0) := by
      simpa using t.abs.mul_const M
    filter_upwards [l.eventually (gt_mem_nhds e),self_mem_nhdsWithin] with y hy m
    unfold g
    rw [Real.dist_eq,sub_zero,abs_mul]
    exact (mul_le_mul_of_nonneg_left (k y m.1) (abs_nonneg _)).trans_lt hy
  let G := fun x => if x ∈ Ioo (0:ℝ) 1 then g x else 0
  have eq : EqOn G g (Ioo 0 1) := fun _ hx => if_pos hx
  have l : Limit (Ioo 0 1) g 0 (G 0) := by simpa [G] using z 0 p136_l17.2.1
  have r : Limit (Ioo 0 1) g 1 (G 1) := by simpa [G] using z 1 p136_l17.2.2.1
  exact (proposition_3_4_6 zero_lt_one).mpr ⟨G,eq,l,r,extendInterval zero_lt_one (u.congr eq)
    ((p114_l15 (eq.mono diff_subset)).mpr l) ((p114_l15 (eq.mono diff_subset)).mpr r)⟩
abbrev VanishingWeightsRegularize := @exercise_3_4_7
theorem exercise_3_4_8 : ¬UniformContinuousOn wave (Ioi 0) := by
  intro h
  have m : Cluster (Ioi 0) 0 := clusterMono (fun _ h => h.1) (p113_l20.mpr ⟨le_rfl,zero_le_one⟩)
  obtain ⟨L,t⟩ := boundaryLimit h m
  have z (a : ℝ) (ha : 0 < a) : sin a = L := by
    have w := (lemma_3_1_7 m).mp t (sample a) (fun n => by
      have v : 0 < sample a n := by unfold sample; positivity
      exact ⟨v,v.ne'⟩) (sampleZero a)
    exact tendsto_nhds_unique (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (phase a n).symm)) w
  have := (z π pi_pos).trans (z (π/2) (half_pos pi_pos)).symm
  simp at this
abbrev NoUniformSineTrace := exercise_3_4_8
theorem exercise_3_4_9 (f : ℚ → ℝ) (h : UniformContinuous f) :
    ∃ F : ℝ → ℝ, UniformContinuous F ∧ ∀ q : ℚ, f q = F q := by
  have u := Rat.isUniformEmbedding_coe_real.isUniformInducing
  have d : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
  exact ⟨_,uniformContinuous_uniformly_extend u d h,fun q => (uniformly_extend_of_ind u d h q).symm⟩
abbrev ExtendRationalDomain := exercise_3_4_9
theorem exercise_3_4_10_a : ContinuousOn invFun (Ioo 0 1) ∧ ∃ u : ℕ → ℝ,
    (∀ n, u n ∈ Ioo 0 1) ∧ CauchySeq u ∧ ¬CauchySeq (invFun ∘ u) := by
  let u := fun n => Chapter02.reciprocal (n+1)
  refine ⟨example_3_3_5.1,u,fun n => ⟨one_div_pos.mpr (Chapter02.idxPos _),
    (div_lt_iff₀ (Chapter02.idxPos _)).mpr (by simp [Chapter02.idx]; linarith)⟩,
    (Chapter02.example_2_1_4.comp (tendsto_add_atTop_nat 1)).cauchySeq,?_⟩
  intro h
  obtain ⟨L,t⟩ := cauchySeq_tendsto_of_complete h
  obtain ⟨B,b⟩ := Chapter02.proposition_2_1_7 ⟨L,t⟩
  obtain ⟨n,k⟩ := exists_nat_gt B
  have r := (le_abs_self _).trans (b n)
  simp [u,invFun,Chapter02.reciprocal,Chapter02.idx] at r; linarith
abbrev ContinuousDestroysCauchy := exercise_3_4_10_a
theorem exercise_3_4_10_b (h : Continuous f) {u : ℕ → ℝ} (k : CauchySeq u) :
    CauchySeq (f ∘ u) := by
  obtain ⟨L,t⟩ := cauchySeq_tendsto_of_complete k
  exact (h.continuousAt.tendsto.comp t).cauchySeq
abbrev ContinuousPreservesRealCauchy := @exercise_3_4_10_b
theorem exercise_3_4_11_a (u : UniformContinuousOn f S) (v : UniformContinuousOn g S) :
    UniformContinuousOn (fun x => f x+g x) S := by
  rw [uniformContinuousOn_iff_restrict] at *
  exact u.add v
abbrev UniformSum := @exercise_3_4_11_a
theorem exercise_3_4_11_b (u : UniformContinuousOn f S) (a : ℝ) :
    UniformContinuousOn (fun x => a*f x) S := Real.uniformContinuous_const_mul.comp_uniformContinuousOn u
abbrev UniformScaling := @exercise_3_4_11_b
theorem exercise_3_4_12_a (u : Lip f S) (v : Lip g S) : Lip (fun x => f x+g x) S := by
  obtain ⟨K,h⟩ := u
  obtain ⟨L,k⟩ := v
  refine ⟨K+L,fun x m y n => ?_⟩
  rw [add_sub_add_comm,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h x m y n) (k x m y n))
abbrev LipschitzSum := @exercise_3_4_12_a
theorem exercise_3_4_12_b (u : Lip f S) (a : ℝ) : Lip (fun x => a*f x) S := by
  obtain ⟨K,h⟩ := u
  refine ⟨|a| * K,fun x m y n => ?_⟩
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x m y n) (abs_nonneg _)
abbrev LipschitzScaling := @exercise_3_4_12_b

theorem p144_l05 (x y : ℝ) (m : ℕ) :
    (∑ i ∈ Finset.range m, x^i*y^(m-1-i))*(x-y) = x^m-y^m := geom_sum₂_mul x y m
abbrev PowerFactorization := p144_l05
theorem exercise_3_4_13_a (m : ℕ) :
    IsLeast {K | SlopeBound (fun x => x^m) (Icc 0 1) K} (m:ℝ) := by
  constructor
  · intro x hx y hy
    rw [← p144_l05,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _i ∈ Finset.range m, (1:ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul,abs_pow,abs_pow,abs_of_nonneg hx.1,abs_of_nonneg hy.1]
        exact mul_le_one₀ (pow_le_one₀ hx.1 hx.2) (pow_nonneg hy.1 _) (pow_le_one₀ hy.1 hy.2)
      _ = _ := by simp
  · intro K k
    let s := fun x : ℝ => ∑ i ∈ Finset.range m, x^i * (1:ℝ)^(m-1-i)
    have u : Continuous s := by
      unfold s; exact continuous_finsetSum _ fun i _ => (continuous_id.pow i).mul continuous_const
    have v : s 1 ≤ K := by
      haveI : (punct (Ioo 0 1) 1).NeBot :=
        accPt_principal_iff_nhdsWithin.mp (p113_l20.mpr ⟨zero_le_one,le_rfl⟩)
      apply le_of_tendsto (show Limit (Ioo 0 1) s 1 (s 1) from u.continuousWithinAt)
      filter_upwards [self_mem_nhdsWithin] with x hx
      have t := (p141_l41.mp k) x (Ioo_subset_Icc_self hx.1) 1 ⟨zero_le_one,le_rfl⟩ hx.2
      rw [← p144_l05,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hx.2)] at t
      exact (le_abs_self _).trans t
    simpa [s] using v
abbrev SharpMonomialConstant := exercise_3_4_13_a
theorem exercise_3_4_13_b (p : Polynomial ℝ) : Lip p.eval (Icc 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q u v =>
    simpa [show (p+q).eval = (fun x => p.eval x + q.eval x) by funext x; simp]
      using exercise_3_4_12_a u v
  | monomial n a =>
    have h : Lip (fun x => x^n) (Icc 0 1) := ⟨_,(exercise_3_4_13_a n).1⟩
    rw [← C_mul_X_pow_eq_monomial]
    convert exercise_3_4_12_b h a using 1
    funext x; simp
abbrev PolynomialUnitSlope := exercise_3_4_13_b

theorem exercise_3_4_14 (h : SlopeBound f (Icc 0 1) K) (l : f 0 = 0) (r : f 1 = 0) :
    (∀ x ∈ Icc (0:ℝ) 1, |f x| ≤ K/2) ∧ ∃ g, ContinuousOn g (Icc 0 1) ∧
      SlopeBound g (Icc 0 1) K ∧ g 0 = 0 ∧ g 1 = 0 ∧ |g (1/2)| = K/2 := by
  have z : 0 ≤ K := by simpa [l,r] using h 1 (by norm_num) 0 (by norm_num)
  constructor
  · intro x m
    have u := h x m 0 (by norm_num)
    have v := h x m 1 (by norm_num)
    rw [l,sub_zero,sub_zero,abs_of_nonneg m.1] at u
    rw [r,sub_zero,abs_of_nonpos (sub_nonpos.mpr m.2)] at v
    linarith
  · let g := fun x : ℝ => K*(1/2-|x-1/2|)
    have b : SlopeBound g (Icc 0 1) K := by
      intro x _ y _
      unfold g
      rw [← mul_sub,abs_mul,abs_of_nonneg z,sub_sub_sub_cancel_left,abs_sub_comm |y-1/2|]
      exact mul_le_mul_of_nonneg_left (by simpa using abs_abs_sub_abs_le_abs_sub (x-1/2) (y-1/2)) z
    exact ⟨g,(proposition_3_4_8 ⟨K,b⟩).continuousOn,b,by norm_num [g],by norm_num [g],
      by simp [g,abs_mul,abs_of_nonneg z]; ring⟩
abbrev SharpTentHeight := @exercise_3_4_14
theorem exercise_3_4_15 (u : Continuous f) (p : 0 < a) (h : Function.Periodic f a) :
    UniformContinuous f := by
  refine Metric.uniformContinuous_iff.mpr fun ε e => ?_
  obtain ⟨δ,d,k⟩ := Metric.uniformContinuousOn_iff.mp (theorem_3_4_4
    (a := -1) (b := a+1) u.continuousOn) ε e
  refine ⟨min 1 δ,lt_min zero_lt_one d,fun x y v => ?_⟩
  obtain ⟨n,⟨l,r⟩,_⟩ := existsUnique_zsmul_near_of_pos' p x
  obtain ⟨b,c⟩ := lt_min_iff.mp v
  rw [Real.dist_eq,abs_lt] at b
  rw [← h.sub_zsmul_eq (x := x) n,← h.sub_zsmul_eq (x := y) n]
  exact k _ ⟨by linarith,by linarith⟩ _ ⟨by linarith [b.1,b.2],by linarith [b.1,b.2]⟩
    (by simpa [Real.dist_eq] using c)
abbrev UniformPeriodic := @exercise_3_4_15
theorem exercise_3_4_16 (v : ContinuousWithinAt g (Ici 0) 0) (z : g 0 = 0)
    (_ : MapsTo g (Ici 0) (Ici 0)) (h : ∀ x ∈ S, ∀ y ∈ S, |f x-f y| ≤ g |x-y|) :
    UniformContinuousOn f S := by
  refine definition_3_4_1.mpr fun ε e => ?_
  obtain ⟨δ,d,k⟩ := (definition_3_2_1 (show (0:ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)).mp v ε e
  refine ⟨δ,d,fun x hx y hy r => (h x hx y hy).trans_lt ?_⟩
  have b := k (show |x-y| ∈ Ici 0 from mem_Ici.mpr (abs_nonneg _)) (by simpa using r)
  rw [z,sub_zero] at b
  exact (le_abs_self _).trans_lt b
abbrev UniformModulusAtZero := @exercise_3_4_16

def p144_l41 (f : ℝ → ℝ) (S : Set ℝ) := ∀ c ∈ S, ∃ K : ℝ, 0 < K ∧
  ∃ ε : ℝ, 0 < ε ∧ SlopeBound f (Ioo (c-ε) (c+ε) ∩ S) K
abbrev LocalSlopeBounds := p144_l41
theorem exercise_3_4_17_a (h : LocalSlopeBounds f (Icc a b)) :
    ∃ K, 0 < K ∧ SlopeBound f (Icc a b) K := by
  have k : LocallyLipschitzOn (Icc a b) f := by
    intro c m
    obtain ⟨K,u,ε,e,v⟩ := h c m
    exact ⟨⟨K,u.le⟩,_,inter_mem (mem_nhdsWithin_of_mem_nhds
      (Ioo_mem_nhds (sub_lt_self c e) (lt_add_of_pos_right c e))) self_mem_nhdsWithin,
      (slopeNN ⟨K,u.le⟩).mp v⟩
  obtain ⟨K,l⟩ := k.exists_lipschitzOnWith_of_compact isCompact_Icc
  exact p141_l24_corrected ⟨K,(slopeNN K).mpr l⟩
abbrev LocalToGlobalSlope := @exercise_3_4_17_a
theorem exercise_3_4_17_b : LocalSlopeBounds invFun (Ioo 0 1) ∧ ¬Lip invFun (Ioo 0 1) := by
  refine ⟨?_,fun h => example_3_4_3 (proposition_3_4_8 h)⟩
  intro c m
  have p := half_pos m.1
  refine ⟨1/(c/2*(c/2)),by positivity,c/2,p,fun x u y v =>
    exercise_3_4_3 p x ?_ y ?_⟩
  · exact show c/2 < x by linarith [u.1.1]
  · exact show c/2 < y by linarith [v.1.1]
abbrev OpenLocalOnly := exercise_3_4_17_b

end Lebl.BasicAnalysis1.Chapter03
