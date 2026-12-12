import Abbott.UnderstandingAnalysis.Chapter03.OpenClosed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace Abbott.UnderstandingAnalysis.Chapter04
open Set Filter Metric
open scoped Topology

variable {f g h : ℝ → ℝ} {A : Set ℝ} {c L M : ℝ} {F : Filter ℝ}

theorem definition_4_2_1 : Tendsto f (𝓝[A \ {c}] c) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ A \ {c} → |x-c| < δ → |f x-L| < ε := by
  simp only [← Real.dist_eq]; exact tendsto_nhdsWithin_nhds
abbrev FunctionalLimit := @definition_4_2_1

theorem definition_4_2_1_B : Tendsto f (𝓝[A \ {c}] c) (𝓝 L) ↔
    ∀ ε > 0, ∃ δ > 0, MapsTo f ((A \ {c}) ∩ ball c δ) (ball L ε) := by
  rw [tendsto_nhdsWithin_nhds]
  simp only [MapsTo, mem_inter_iff, mem_ball, and_imp]
abbrev BallLimit := @definition_4_2_1_B

theorem example_4_2_2_i {ε x : ℝ} (hx : |x-2| < ε/3) : |3*x+1-7| < ε := by
  rw [show 3*x+1-7 = 3*(x-2) by ring, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<3)]
  linarith
abbrev LinearDelta := @example_4_2_2_i

theorem example_4_2_2_ii {ε x : ℝ} (hx : |x-2| < min 1 (ε/5)) : |x^2-4| < ε := by
  obtain ⟨a,b⟩ := lt_min_iff.mp hx
  rw [show x^2-4 = (x-2)*(x+2) by ring, abs_mul]
  have d : |x+2| ≤ 5 := by rw [abs_le]; rw [abs_lt] at a; constructor <;> linarith
  nlinarith [mul_le_mul_of_nonneg_left d (abs_nonneg (x-2))]
abbrev SquareDelta := @example_4_2_2_ii

theorem theorem_4_2_3 [F.IsCountablyGenerated] : Tendsto f F (𝓝 L) ↔
    ∀ u : ℕ → ℝ, Tendsto u atTop F → Tendsto (f ∘ u) atTop (𝓝 L) := tendsto_iff_seq_tendsto
abbrev SequentialCriterion := @theorem_4_2_3

theorem corollary_4_2_4_i (a : ℝ) (hf : Tendsto f F (𝓝 L)) : Tendsto (fun x => a*f x) F (𝓝 (a*L)) :=
  tendsto_const_nhds.mul hf
abbrev ScalarLimit := @corollary_4_2_4_i

theorem corollary_4_2_4_ii (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F (𝓝 M)) :
    Tendsto (fun x => f x+g x) F (𝓝 (L+M)) := hf.add hg
abbrev SumLimit := @corollary_4_2_4_ii

theorem corollary_4_2_4_iii (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F (𝓝 M)) :
    Tendsto (fun x => f x*g x) F (𝓝 (L*M)) := hf.mul hg
abbrev ProductLimit := @corollary_4_2_4_iii

theorem corollary_4_2_4_iv (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F (𝓝 M)) (hm : M ≠ 0) :
    Tendsto (fun x => f x/g x) F (𝓝 (L/M)) := hf.div hg hm
abbrev QuotientLimit := @corollary_4_2_4_iv

theorem corollary_4_2_5 {u v : ℕ → ℝ} (hu : Tendsto u atTop F) (hv : Tendsto v atTop F)
    (a : Tendsto (f ∘ u) atTop (𝓝 L)) (b : Tendsto (f ∘ v) atTop (𝓝 M))
    (hne : L ≠ M) : ¬ ∃ y, Tendsto f F (𝓝 y) := by
  rintro ⟨y,hy⟩
  exact hne ((tendsto_nhds_unique a (hy.comp hu)).trans (tendsto_nhds_unique (hy.comp hv) b))
abbrev DivergenceCriterion := @corollary_4_2_5

theorem exercise_4_2_1_a [F.IsCountablyGenerated] (hf : Tendsto f F (𝓝 L)) (hg : Tendsto g F (𝓝 M)) :
    Tendsto (fun x => f x+g x) F (𝓝 (L+M)) :=
  theorem_4_2_3.mpr fun _ hu => (hf.comp hu).add (hg.comp hu)
abbrev SequentialSum := @exercise_4_2_1_a

theorem exercise_4_2_1_b (hf : Tendsto f (𝓝[A] c) (𝓝 L)) (hg : Tendsto g (𝓝[A] c) (𝓝 M)) :
    Tendsto (fun x => f x+g x) (𝓝[A] c) (𝓝 (L+M)) := by
  refine tendsto_nhdsWithin_nhds.mpr fun ε he => ?_
  obtain ⟨d,hd,u⟩ := tendsto_nhdsWithin_nhds.mp hf (ε/2) (by positivity)
  obtain ⟨e,he',v⟩ := tendsto_nhdsWithin_nhds.mp hg (ε/2) (by positivity)
  refine ⟨_,lt_min hd he',fun x hx h => ?_⟩
  exact (dist_add_add_le _ _ _ _).trans_lt (by
    linarith [u hx (lt_min_iff.mp h).1,v hx (lt_min_iff.mp h).2])
abbrev EpsilonSum := @exercise_4_2_1_b

theorem exercise_4_2_1_c (hf : Tendsto f (𝓝[A] c) (𝓝 L)) (hg : Tendsto g (𝓝[A] c) (𝓝 M)) :
    (∀ u : ℕ → ℝ, Tendsto u atTop (𝓝[A] c) →
      Tendsto (fun n => f (u n)*g (u n)) atTop (𝓝 (L*M))) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ ⦃x⦄, x ∈ A → dist x c < δ → dist (f x*g x) (L*M) < ε :=
  ⟨fun _ hu => (hf.comp hu).mul (hg.comp hu),tendsto_nhdsWithin_nhds.mp (hf.mul hg)⟩
abbrev BothProductCriteria := @exercise_4_2_1_c

theorem exercise_4_2_6_a {δ d ε : ℝ} (hδ : ∀ x ∈ A, dist x c < δ → dist (f x) L < ε) (hd : d ≤ δ) :
    ∀ x ∈ A, dist x c < d → dist (f x) L < ε := fun x hx h => hδ x hx (h.trans_le hd)
abbrev SmallerDelta := @exercise_4_2_6_a

noncomputable def spike (c x : ℝ) : ℝ := if x = c then 1 else 0

theorem exercise_4_2_6_b (c : ℝ) : Tendsto (spike c) (𝓝[≠] c) (𝓝 0) ∧ spike c c ≠ 0 := by
  refine ⟨tendsto_const_nhds.congr' ?_,by simp [spike]⟩
  filter_upwards [self_mem_nhdsWithin] with x hx using (if_neg (show x ≠ c from hx)).symm
abbrev ValueIndependent := @exercise_4_2_6_b

theorem exercise_4_2_6_c (hf : Tendsto f F (𝓝 L)) :
    Tendsto (fun x => 3*(f x-2)^2) F (𝓝 (3*(L-2)^2)) :=
  tendsto_const_nhds.mul ((hf.sub tendsto_const_nhds).pow 2)
abbrev ShiftedSquare := @exercise_4_2_6_c

theorem exercise_4_2_6_d : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) ∧
    ¬ Tendsto (fun x : ℝ => x*x⁻¹) (𝓝[≠] 0) (𝓝 0) := by
  refine ⟨nhdsWithin_le_nhds,fun h => one_ne_zero (α := ℝ) (tendsto_nhds_unique ?_ h)⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using (mul_inv_cancel₀ (show x ≠ 0 from hx)).symm
abbrev UnboundedFactor := @exercise_4_2_6_d

theorem exercise_4_2_7 (hf : Tendsto f F (𝓝 0)) (hg : ∀ᶠ x in F, |g x| ≤ M) :
    Tendsto (fun x => f x*g x) F (𝓝 0) := by
  apply squeeze_zero_norm' (a := fun x => |f x| *M)
  · filter_upwards [hg] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  · simpa using hf.abs.mul (tendsto_const_nhds (x := M))
abbrev BoundedFactor := @exercise_4_2_7

theorem exercise_4_2_11 (hf : Tendsto f F (𝓝 L)) (hh : Tendsto h F (𝓝 L))
    (a : f ≤ᶠ[F] g) (b : g ≤ᶠ[F] h) : Tendsto g F (𝓝 L) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hf hh a b
abbrev FunctionSqueeze := @exercise_4_2_11

end Abbott.UnderstandingAnalysis.Chapter04
