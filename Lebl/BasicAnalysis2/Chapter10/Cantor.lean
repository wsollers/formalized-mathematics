import Lebl.BasicAnalysis2.Chapter10.Outer
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open Set MeasureTheory Metric Filter Cardinal
open scoped Topology ENNReal Classical

abbrev p113_l13 := cantorSet_eq_zero_two_ofDigits
abbrev CantorDigits := p113_l13 -- 113:13-24 Membership is existential over all ternary expansions, including ambiguous endpoints.
abbrev p113_l24 := preCantorSet
abbrev CantorStage := p113_l24 -- 113:24-33 Geometric stages start with the closed unit interval and retain the two outer thirds.
theorem p113_l34 : cantorSet = ⋂ k, CantorStage k := rfl
abbrev CantorIntersection := p113_l34 -- 113:34-41 The nested stages have the Cantor set as intersection.

theorem exercise_10_3_10_a (k : ℕ) :
    (∃ P : Finset (ℝ × ℝ), CantorStage k = ⋃ p ∈ P, Icc p.1 p.2) ∧
      IsClosed (CantorStage k) ∧ IsClosed cantorSet := by
  refine ⟨?_,isClosed_preCantorSet k,isClosed_cantorSet⟩
  induction k with
  | zero => exact ⟨{(0,1)},by simp [CantorStage]⟩
  | succ k ih =>
    obtain ⟨P,h⟩ := ih
    let L := fun p : ℝ × ℝ => (p.1/3,p.2/3)
    let R := fun p : ℝ × ℝ => ((2+p.1)/3,(2+p.2)/3)
    refine ⟨P.image L ∪ P.image R,?_⟩
    rw [show CantorStage (k+1) = (· / 3) '' CantorStage k ∪
      (fun x => (2+x)/3) '' CantorStage k from rfl,h]
    ext x
    simp only [mem_union,mem_image,mem_iUnion,exists_prop,Finset.mem_union,Finset.mem_image,mem_Icc]
    constructor
    · rintro (⟨y,⟨p,u,l,r⟩,rfl⟩|⟨y,⟨p,u,l,r⟩,rfl⟩)
      · exact ⟨L p,Or.inl ⟨p,u,rfl⟩,by dsimp [L]; linarith,by dsimp [L]; linarith⟩
      exact ⟨R p,Or.inr ⟨p,u,rfl⟩,by dsimp [R]; linarith,by dsimp [R]; linarith⟩
    rintro ⟨_,(⟨p,u,rfl⟩|⟨p,u,rfl⟩),l,r⟩
    · dsimp [L] at l r; exact Or.inl ⟨3*x,⟨p,u,by linarith,by linarith⟩,by ring⟩
    dsimp [R] at l r; exact Or.inr ⟨3*x-2,⟨p,u,by linarith,by linarith⟩,by ring⟩
abbrev FiniteCantorIntervals := exercise_10_3_10_a -- 115:56-58 Each step maps a finite interval family to two finite families. Stages and limit are closed.

lemma third (s : Set ℝ) (a : ℝ) :
    volume ((fun x => (a+x)/3) '' s) = ENNReal.ofReal (1/3) * volume s := by
  have e : (fun x => (a+x)/3) '' s = (3 * ·) ⁻¹' ((-a + ·) ⁻¹' s) := by
    ext y; constructor
    · rintro ⟨x,h,rfl⟩
      change -a + 3*((a+x)/3) ∈ s
      rwa [show -a + 3*((a+x)/3) = x by ring]
    intro h; exact ⟨-a+3*y,h,by ring⟩
  rw [e,Real.volume_preimage_mul_left (by norm_num),measure_preimage_add]
  norm_num

theorem exercise_10_3_10_b (k : ℕ) : volume (CantorStage k) = ENNReal.ofReal ((2/3:ℝ)^k) := by
  induction k with
  | zero => simp [CantorStage,Real.volume_Icc]
  | succ k ih =>
    let a := fun y : ℝ => y / 3
    let b := fun y : ℝ => (2+y)/3
    have h : Disjoint (a '' CantorStage k) (b '' CantorStage k) := by
      rw [disjoint_left]
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      dsimp [a,b] at e
      linarith [(preCantorSet_subset_unitInterval hx).2,(preCantorSet_subset_unitInterval hy).1]
    have c : IsCompact (CantorStage k) :=
      isCompact_Icc.of_isClosed_subset (isClosed_preCantorSet k) preCantorSet_subset_unitInterval
    have l : volume (a '' CantorStage k) = ENNReal.ofReal (1/3) * volume (CantorStage k) := by
      simpa [a] using third (CantorStage k) 0
    change volume (a '' CantorStage k ∪ b '' CantorStage k) = _
    rw [measure_union h (c.image (show Continuous b by unfold b; fun_prop)).measurableSet,
      l,show volume (b '' CantorStage k) = _ from third (CantorStage k) 2,ih,
      ← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
abbrev CantorStageVolume := exercise_10_3_10_b -- 115:59-61 Two disjoint scaled copies multiply the total length by two thirds.

theorem exercise_10_3_10_c : volume cantorSet = 0 := by
  have t := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
  rw [ENNReal.ofReal_zero] at t
  exact nonpos_iff_eq_zero.mp (ge_of_tendsto t (Eventually.of_forall fun n =>
    (measure_mono (iInter_subset preCantorSet n)).trans_eq (exercise_10_3_10_b n)))
abbrev CantorNull := exercise_10_3_10_c -- 115:62-62 The geometric upper bounds converge to zero.

theorem exercise_10_3_10_d : Nonempty (cantorSet ≃ Icc (0:ℝ) 1) := by
  apply Cardinal.eq.mp
  rw [cantorSetEquivNatToBool.cardinal_eq,← power_def,mk_bool,mk_nat,two_power_aleph0,
    mk_Icc_real zero_lt_one]
abbrev CantorContinuum := exercise_10_3_10_d -- 115:63-63 Boolean sequences give a bijection by cardinal equality.

theorem exercise_10_3_11 {a b : ℝ} (h : a < b) : ∃ x ∈ Ioo a b, x ∉ cantorSet := by
  by_contra! k
  exact ((Measure.measure_Ioo_pos volume).mpr h).ne' (measure_mono_null k exercise_10_3_10_c)
abbrev CantorNoIntervals := @exercise_10_3_11 -- 116:3-5 A nontrivial open interval has positive length and cannot lie in the null set.
theorem example_10_3_8 :
    IsCompact cantorSet ∧ volume cantorSet = 0 ∧ Nonempty (cantorSet ≃ Icc (0:ℝ) 1) ∧
      ∀ a b : ℝ, a < b → ∃ x ∈ Ioo a b, x ∉ cantorSet :=
  ⟨isCompact_cantorSet,exercise_10_3_10_c,exercise_10_3_10_d,fun _ _ => exercise_10_3_11⟩
abbrev CantorExample := example_10_3_8 -- 113:3-50 A compact null set of continuum cardinality containing no interval.

def p116_l12 (a : ℕ → Fin 3) (i : ℕ) : ℝ :=
  if ∃ j < i, a j = 1 then 0 else if a i = 1 then 1 else (a i).val / (2:ℝ)
abbrev StairDigit := p116_l12 -- 116:10-15 Read ternary digits up to the first middle digit, output one there and then zeros.
def p116_l16 (a : ℕ → Fin 3) := ∑' i, StairDigit a i / 2^(i+1)
abbrev StairValue := p116_l16 -- 116:16-20 Binary value of the resulting digit stream; descent to real inputs is a separate question.

theorem exercise_10_3_7 {ι : Type} [Fintype ι] {u : Set (X ι)} {f : X ι → ℝ}
    (o : IsOpen u) (c : ContinuousOn f u) :
    volume {p : X ι × ℝ | p.1 ∈ u ∧ p.2 = f p.1} = 0 := by
  let g := u.piecewise f (fun _ => 0)
  have m : Measurable g := c.measurable_piecewise continuousOn_const o.measurableSet
  rw [Measure.volume_eq_prod]
  apply measure_mono_null (t := {p : X ι × ℝ | p.2 = g p.1})
  · intro p h; change p.2 = g p.1; simpa [g,h.1] using h.2
  apply Measure.measure_prod_null_of_ae_null (measurableSet_graph m)
  exact Eventually.of_forall fun x => measure_singleton (g x)
abbrev NullGraph := @exercise_10_3_7 -- 115:41-46 Each measurable graph has singleton vertical fibers, so in particular the C¹ graph is null.

section Balls
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E} {f : E → E} {M r : ℝ}
theorem lemma_10_3_9_corrected (h : 0 < M) (d : 0 < r)
    (k : ∀ y ∈ ball x r, DifferentiableAt ℝ f y)
    (b : ∀ y ∈ ball x r, ‖fderiv ℝ f y‖ ≤ M) :
    f '' ball x r ⊆ ball (f x) (M*r) := by
  rintro _ ⟨y,hy,rfl⟩
  rw [mem_ball,dist_eq_norm] at hy ⊢
  exact ((convex_ball x r).norm_image_sub_le_of_norm_fderiv_le k b (mem_ball_self d)
    (show y ∈ ball x r by rwa [mem_ball,dist_eq_norm])).trans_lt (mul_lt_mul_of_pos_left hy h)
abbrev OpenBallImage := @lemma_10_3_9_corrected -- 114:7-31 A strictly positive derivative bound is required for an open target ball.
theorem lemma_10_3_9_counterexample :
    let g : ℝ → ℝ := fun _ => 0
    ContDiff ℝ 1 g ∧ (∀ x ∈ ball (0:ℝ) 1, ‖fderiv ℝ g x‖ ≤ 0) ∧
      ¬∃ y : ℝ, ∃ r ≤ (0:ℝ)*1, g '' ball 0 1 ⊆ ball y r := by
  intro g
  refine ⟨contDiff_const,fun x _ => by simp [g],?_⟩
  rintro ⟨y,r,h,k⟩
  have v := k (mem_image_of_mem _ (mem_ball_self (x := (0:ℝ)) zero_lt_one))
  change dist (0:ℝ) y < r at v
  linarith [dist_nonneg (x := (0:ℝ)) (y := y)]
abbrev NoOpenBallAtZero := lemma_10_3_9_counterexample -- 114:7-15 A constant map with derivative zero has nonempty image but every allowed open ball is empty.
theorem p114_l31 (d : 0 ≤ r) (k : ∀ y ∈ closedBall x r, DifferentiableAt ℝ f y)
    (b : ∀ y ∈ closedBall x r, ‖fderiv ℝ f y‖ ≤ M) : f '' closedBall x r ⊆ closedBall (f x) (M*r) := by
  rintro _ ⟨y,hy,rfl⟩
  have l := (convex_closedBall x r).norm_image_sub_le_of_norm_fderiv_le k b (mem_closedBall_self d) hy
  have m := (norm_nonneg _).trans (b y hy)
  rw [mem_closedBall,dist_eq_norm] at hy ⊢
  exact l.trans (mul_le_mul_of_nonneg_left hy m)
abbrev ClosedBallImage := @p114_l31 -- 114:31-36 For a closed target ball even a zero derivative bound suffices.
end Balls

end Lebl.BasicAnalysis2.Chapter10
