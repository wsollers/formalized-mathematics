import Abbott.UnderstandingAnalysis.Chapter04.Discontinuities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Module.Cardinality

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

open scoped Classical
open Chapter03
noncomputable def weight (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)
noncomputable def pulse (S : ℕ → Set ℝ) (x : ℝ) (n : ℕ) := if x ∈ S n then weight n else 0
noncomputable def series (S : ℕ → Set ℝ) (x : ℝ) := ∑' n, pulse S x n
theorem weightPositive (n : ℕ) : 0 < weight n := by unfold weight; positivity
theorem weightSummable : Summable weight := by
  unfold weight
  simpa only [pow_succ] using (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right (1/2)
theorem pulseBounds (S : ℕ → Set ℝ) (x : ℝ) (n : ℕ) :
    0 ≤ pulse S x n ∧ pulse S x n ≤ weight n := by
  unfold pulse; split <;> simp [(weightPositive n).le]
theorem pulseSummable (S : ℕ → Set ℝ) (x : ℝ) : Summable (pulse S x) :=
  Summable.of_nonneg_of_le (fun n => (pulseBounds S x n).1)
    (fun n => (pulseBounds S x n).2) weightSummable
theorem seriesContinuous {S : ℕ → Set ℝ} {x : ℝ}
    (h : ∀ n, ContinuousAt (fun y => pulse S y n) x) : ContinuousAt (series S) x := by
  refine tendsto_tsum_of_dominated_convergence (f := pulse S) (g := pulse S x) weightSummable
    (fun n => (h n).tendsto) (Eventually.of_forall fun y n => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (pulseBounds _ _ _).1]
  exact (pulseBounds _ _ _).2
theorem densePart (A : Set ℝ) : ∃ S ⊆ A, S.Countable ∧ A ⊆ closure S := by
  obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense A
  refine ⟨(Subtype.val : A → ℝ) '' D,image_subset_iff.mpr (fun y _ => y.property),hD.image _,?_⟩
  intro x hx
  exact mem_closure_image continuous_subtype_val.continuousAt (hd (⟨x,hx⟩ : A))

theorem theorem_P155L024 {A : Set ℝ} (h : FSigma A) : ∃ f, discontinuities f = A := by
  obtain ⟨F,hF,rfl⟩ := definition_4_6_4.mp h
  choose S hs hc hd using fun n => densePart (F n)
  have hz : Dense (⋃ n, S n)ᶜ := (countable_iUnion hc).dense_compl ℝ
  refine ⟨series S,?_⟩
  ext x
  constructor
  · intro hx
    by_contra hn
    apply hx
    apply seriesContinuous
    intro n
    have ho : (F n)ᶜ ∈ 𝓝 x := (hF n).isOpen_compl.mem_nhds
      (show x ∉ F n from fun k => hn (mem_iUnion.mpr ⟨n,k⟩))
    have he : ∀ y ∈ (F n)ᶜ, pulse S y n = 0 := fun y hy => if_neg (fun k => hy (hs n k))
    rw [ContinuousAt,he x (mem_of_mem_nhds ho)]
    exact tendsto_const_nhds.congr' (Eventually.mono ho fun y hy => (he y hy).symm)
  · intro hx hcont
    obtain ⟨n,hn⟩ := mem_iUnion.mp hx
    have hzero : series S x ∈ ({0} : Set ℝ) := by
      refine closure_minimal ?_ isClosed_singleton (mem_closure_image hcont (hz x))
      rintro _ ⟨y,hy,rfl⟩
      have e : pulse S y = fun _ => 0 := funext fun i =>
        if_neg (show y ∉ S i from fun k => hy (mem_iUnion.mpr ⟨i,k⟩))
      simp [series,e]
    have hpos : series S x ∈ Ici (weight n) := by
      refine closure_minimal ?_ isClosed_Ici (mem_closure_image hcont (hd n hn))
      rintro _ ⟨y,hy,rfl⟩
      have ht := (pulseSummable S y).le_tsum n (fun i _ => (pulseBounds S y i).1)
      rwa [show pulse S y n = weight n from if_pos hy] at ht
    exact (weightPositive n).not_ge ((show weight n ≤ series S x from hpos).trans_eq hzero)
abbrev YoungConverse := @theorem_P155L024

theorem exercise_4_3_14_a {F : Set ℝ} (h : IsClosed F) : ∃ f, discontinuities f = F :=
  theorem_P155L024 h.isOpen_compl.isGδ
abbrev ClosedDiscontinuities := @exercise_4_3_14_a

theorem exercise_4_6_1_a : ∃ f, discontinuities f = (range ((↑) : ℤ → ℝ))ᶜ :=
  exercise_4_3_14_b Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl
abbrev NonintegerDiscontinuities := @exercise_4_6_1_a

theorem exercise_4_6_1_b : ∃ f, discontinuities f = Ioc 0 1 := theorem_P155L024 (Chapter03.exercise_3_2_15_b _ _).2
abbrev HalfOpenDiscontinuities := @exercise_4_6_1_b

theorem exercise_4_6_7_b : FSigma (range ((↑) : ℤ → ℝ))ᶜ ∧ FSigma (Ioc 0 1) := by
  obtain ⟨f,hf⟩ := exercise_4_6_1_a
  obtain ⟨g,hg⟩ := exercise_4_6_1_b
  rw [← hf,← hg]
  exact ⟨theorem_4_6_6 _,theorem_4_6_6 _⟩
abbrev TwoMoreFSigmaSets := @exercise_4_6_7_b

theorem exercise_4_6_2 (u : ℕ → ℝ) (f : ℝ → ℝ) (h : ∀ n, f (u n) = 1/((n:ℝ)+1))
    (hz : ∀ x ∉ range u, f x = 0) : discontinuities f = range u := by
  have lim (c : ℝ) : Tendsto f (𝓝[≠] c) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    obtain ⟨N,hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds he))
    have aux : ∀ᶠ x in 𝓝[≠] c, ∀ n ∈ Iic N, x ≠ u n := by
      refine (eventually_all_finite (finite_Iic N)).mpr fun n _ => ?_
      by_cases e : c = u n
      · rw [← e]; exact self_mem_nhdsWithin
      exact mem_nhdsWithin_of_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds e)
    filter_upwards [aux] with x hx
    by_cases h' : x ∈ range u
    · obtain ⟨n,rfl⟩ := h'
      rw [h,Real.dist_eq,sub_zero,abs_of_pos (by positivity)]
      exact hN n (le_of_not_ge fun k => hx n k rfl)
    · simpa [hz x h']
  ext x
  constructor
  · intro hx
    by_contra hn
    exact hx (continuousAt_iff_punctured_nhds.mpr (by rw [hz x hn]; exact lim x))
  · rintro ⟨n,rfl⟩ hc
    have e := tendsto_nhds_unique (continuousAt_iff_punctured_nhds.mp hc) (lim (u n))
    rw [h] at e
    exact (show 0 < 1/((n:ℝ)+1) by positivity).ne' e
abbrev CountableSpikes := @exercise_4_6_2

end Abbott.UnderstandingAnalysis.Chapter04
