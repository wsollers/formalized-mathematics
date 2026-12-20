import Lebl.GuideToCultivatingComplexAnalysis.Chapter08.Products
import Lebl.GuideToCultivatingComplexAnalysis.Chapter03.Convergence

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter08
open Complex Filter Set Metric Chapter02 Chapter03
open scoped Topology
variable {X : Type*} {K : Set X} {g : ℕ → X → ℂ}

def major (g : ℕ → X → ℂ) (n : ℕ) (x : X) := prefixProd (fun i => 1+‖g i x‖) n
def sums (g : ℕ → X → ℂ) (n : ℕ) (x : X) := ∑ i ∈ Finset.range n, ‖g i x‖
def series (g : ℕ → X → ℂ) (x : X) := ∑' i, ‖g i x‖
def prodSeq (f : ℕ → X → ℂ) (n : ℕ) (x : X) := prefixProd (fun i => f i x) n
def prodValue (f : ℕ → X → ℂ) (x : X) := ∏' i, f i x

def definition_8_1_6 (g : ℕ → X → ℂ) (K : Set X) :=
  ∃ b, TendstoUniformlyOn (major g) b atTop K
abbrev UniformProduct := @definition_8_1_6 X

lemma cauchyCompare {A B : Type*} [MetricSpace A] [MetricSpace B]
    {u : ℕ → X → A} {v : ℕ → X → B} {C : ℝ} (p : 0 < C)
    (d : ∀ m n, m ≤ n → ∀ x ∈ K, dist (u n x) (u m x) ≤ C * dist (v n x) (v m x))
    (h : UniformCauchySeqOn v atTop K) : UniformCauchySeqOn u atTop K := by
  apply Metric.uniformCauchySeqOn_iff.mpr
  intro ε he
  obtain ⟨N,t⟩ := Metric.uniformCauchySeqOn_iff.mp h (ε/C) (by positivity)
  refine ⟨N,fun m hm n hn x hx => ?_⟩
  have b i hi j hj := (lt_div_iff₀' p).mp (t i hi j hj x hx)
  rcases le_total m n with l|l
  · rw [dist_comm]; exact (d m n l x hx).trans_lt (b n hn m hm)
  exact (d n m l x hx).trans_lt (b m hm n hn)

lemma sumsMono (g : ℕ → X → ℂ) (x : X) : Monotone fun n => sums g n x :=
  monotone_nat_of_le_succ fun n => by simp [sums,Finset.sum_range_succ]

theorem exercise_8_1_1_a (h : UniformProduct g K) : UniformAbsolute g K := by
  obtain ⟨b,t⟩ := h
  have q x hx := (proposition_8_1_2 (a := fun i => g i x)).mp ⟨b x,t.tendsto_at hx⟩
  refine ⟨q,UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto (F := sums g)
    (cauchyCompare one_pos ?_ t.uniformCauchySeqOn) (fun x hx => (q x hx).hasSum.tendsto_sum_nat)⟩
  intro m n l x _
  rw [one_mul,Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (sumsMono g x l))]
  exact (majInc (fun i => g i x) l).trans (le_abs_self _)
abbrev UniformProductToSeries := @exercise_8_1_1_a

theorem exercise_8_1_1_b (h : ∀ x ∈ K, Summable fun i => ‖g i x‖)
    {B : ℝ} (b : ∀ x ∈ K, series g x ≤ B) :
    ∀ n x, x ∈ K → major g n x ≤ Real.exp B := by
  intro n x hx
  exact ((p196_l27 (fun i => g i x)).2 n).trans (Real.exp_le_exp.mpr
    (((h x hx).sum_le_tsum _ (fun _ _ => norm_nonneg _)).trans (b x hx)))
abbrev UniformMajorantBound := @exercise_8_1_1_b

theorem p198_l66 {R : Type*} [CommRing R] (f : ℕ → R) (m n : ℕ) :
    prefixProd f (m+n) - prefixProd f m =
      prefixProd f m * (prefixProd (fun j => f (m+j)) n - 1) := by
  unfold prefixProd
  rw [Finset.prod_range_add,mul_sub,mul_one]
abbrev PrefixDifferenceFactorization := @p198_l66

theorem exercise_8_1_1_c (h : UniformAbsolute g K) {B : ℝ}
    (b : ∀ x ∈ K, series g x ≤ B) : UniformProduct g K := by
  have a := exercise_8_1_1_b h.1 b
  refine ⟨fun x => ∏' i, (1+‖g i x‖),UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
    (cauchyCompare (Real.exp_pos B) ?_ h.2.uniformCauchySeqOn)
    (fun x hx => (Real.multipliable_one_add_of_summable (h.1 x hx)).hasProd.tendsto_prod_nat)⟩
  intro m n l x hx
  change dist (major g n x) (major g m x) ≤ Real.exp B * dist (sums g n x) (sums g m x)
  rw [Real.dist_eq,Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (show major g m x ≤ major g n x from (p196_l27 (fun i => g i x)).1 l)),
    abs_of_nonneg (sub_nonneg.mpr (sumsMono g x l))]
  induction n, l using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have d : major g (j+1) x - major g j x = major g j x * ‖g j x‖ := by
      simpa [major,prefixProd] using p198_l66 (fun i => 1+‖g i x‖) j 1
    dsimp only
    rw [show sums g (j+1) x = sums g j x + ‖g j x‖ from Finset.sum_range_succ _ _]
    nlinarith [mul_le_mul_of_nonneg_right (a j x hx) (norm_nonneg (g j x))]
abbrev BoundedUniformSeriesToProduct := @exercise_8_1_1_c

theorem proposition_8_1_7 (g : ℕ → X → ℂ) (K : Set X) :
    (UniformProduct g K → UniformAbsolute g K) ∧
    (UniformAbsolute g K → (∃ B, ∀ x ∈ K, series g x ≤ B) → UniformProduct g K) :=
  ⟨exercise_8_1_1_a,fun h ⟨_,b⟩ => exercise_8_1_1_c h b⟩
abbrev UniformComparison := @proposition_8_1_7

theorem p198_l49 [TopologicalSpace X] (k : IsCompact K) (d : ∀ i, ContinuousOn (g i) K)
    (h : UniformAbsolute g K) : ContinuousOn (series g) K ∧ ∃ B, ∀ x ∈ K, series g x ≤ B := by
  have c : ContinuousOn (series g) K := h.2.continuousOn
    (Eventually.of_forall fun n => continuousOn_finsetSum _ fun i _ => (d i).norm).frequently
  exact ⟨c,by
    obtain ⟨B,b⟩ := (k.image_of_continuousOn c).bddAbove
    exact ⟨B,fun x hx => b (mem_image_of_mem _ hx)⟩⟩
abbrev CompactContinuousMajorant := @p198_l49

lemma normPrefix (a : ℕ → ℂ) (n : ℕ) :
    ‖prefixProd (fun i => 1 + a i) n‖ ≤ prefixProd (fun i => 1+‖a i‖) n := by
  unfold prefixProd
  rw [norm_prod]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => by
    simpa using norm_add_le (1 : ℂ) (a i)

lemma diffPrefix (a : ℕ → ℂ) {m n} (l : m ≤ n) :
    dist (prefixProd (fun i => 1+a i) n) (prefixProd (fun i => 1+a i) m) ≤
    prefixProd (fun i => 1+‖a i‖) n - prefixProd (fun i => 1+‖a i‖) m := by
  induction n, l using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    refine (dist_triangle _ (prefixProd (fun i => 1+a i) j) _).trans ?_
    have q := mul_le_mul_of_nonneg_right (normPrefix a j) (norm_nonneg (a j))
    unfold prefixProd at *
    rw [dist_eq_norm,Finset.prod_range_succ,Finset.prod_range_succ,mul_add,mul_one,
      add_sub_cancel_left,norm_mul]
    linarith

theorem exercise_8_1_2 (h : UniformProduct g K) :
    TendstoUniformlyOn (prodSeq fun i x => 1+g i x)
      (prodValue fun i x => 1+g i x) atTop K := by
  have a := exercise_8_1_1_a h
  obtain ⟨b,t⟩ := h
  refine UniformCauchySeqOn.tendstoUniformlyOn_of_tendsto
    (cauchyCompare one_pos ?_ t.uniformCauchySeqOn)
    (fun x hx => (Complex.multipliable_one_add_of_summable
      (a.1 x hx).of_norm).hasProd.tendsto_prod_nat)
  intro m n l x hx
  rw [one_mul,Real.dist_eq]
  exact (diffPrefix (fun i => g i x) l).trans (le_abs_self _)
abbrev MajorizedProductCauchy := @exercise_8_1_2

abbrev proposition_8_1_8 := @exercise_8_1_2
abbrev UniformAbsoluteProductConverges := @proposition_8_1_8

def delta (f : ℕ → X → ℂ) (n : ℕ) (x : X) := f n x - 1
def p199_l03 (f : ℕ → X → ℂ) (K : Set X) := UniformProduct (delta f) K
abbrev AbsoluteFactors := @p199_l03 X

theorem p199_l13 [TopologicalSpace X] (k : IsCompact K) {f : ℕ → X → ℂ}
    (d : ∀ i, ContinuousOn (f i) K) : AbsoluteFactors f K ↔ UniformAbsolute (delta f) K := by
  refine ⟨exercise_8_1_1_a,fun h => ?_⟩
  obtain ⟨B,b⟩ := (p198_l49 k (fun i => (d i).sub continuousOn_const) h).2
  exact exercise_8_1_1_c h b
abbrev CompactProductCriterion := @p199_l13

variable {U : Set ℂ} {f : ℕ → ℂ → ℂ}

def normalProduct (f : ℕ → ℂ → ℂ) (U : Set ℂ) :=
  ∀ K ⊆ U, IsCompact K → AbsoluteFactors f K

lemma prodLimit (h : normalProduct f U) : CompactLimit (prodSeq f) (prodValue f) U := by
  intro K s k
  simpa only [delta,add_sub_cancel] using exercise_8_1_2 (g := delta f) (h K s k)

lemma prodAbsAt (h : normalProduct f U) {z} (hz : z ∈ U) :
    Summable (fun i => ‖f i z - 1‖) :=
  (exercise_8_1_1_a (h {z} (singleton_subset_iff.mpr hz) isCompact_singleton)).1 z rfl

lemma prodExists (h : normalProduct f U) {z} (hz : z ∈ U) : Multipliable fun i => f i z := by
  simpa only [add_sub_cancel] using Complex.multipliable_one_add_of_summable (prodAbsAt h hz).of_norm

lemma seqDiff (d : ∀ n, Holomorphic (f n) U) (n : ℕ) :
    DifferentiableOn ℂ (prodSeq f n) U := by
  intro z hz
  unfold prodSeq prefixProd
  exact (DifferentiableAt.fun_finsetProd fun i _ => d i z hz).differentiableWithinAt

theorem corollary_8_1_9 (o : IsOpen U) (d : ∀ i, Holomorphic (f i) U)
    (h : normalProduct f U) :
    Holomorphic (prodValue f) U ∧ ∀ z ∈ U, prodValue f z = 0 ↔ ∃ i, f i z = 0 := by
  refine ⟨(p027_l15 o).mpr (theorem_3_4_5 o (prodLimit h) (seqDiff d)).1,
    fun z hz => ⟨fun v => ?_,fun e => tprod_of_exists_eq_zero e⟩⟩
  have t : AbsoluteProductTo (fun i => f i z - 1) 0 := by
    refine ⟨proposition_8_1_2.mpr (prodAbsAt h hz),?_⟩
    rw [← v]
    simpa only [orderedProd,prefixProd,prodValue,add_sub_cancel] using!
      (prodExists h hz).hasProd.tendsto_prod_nat
  obtain ⟨i,b⟩ := proposition_8_1_4 t
  exact ⟨i,by linear_combination b⟩
abbrev HolomorphicProductZeros := @corollary_8_1_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter08
