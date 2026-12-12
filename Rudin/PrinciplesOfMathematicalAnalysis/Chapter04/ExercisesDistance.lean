import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesRational
import Mathlib.Topology.MetricSpace.HausdorffDistance

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open Metric

theorem exercise_4_20 {E : Set X} (he : E.Nonempty) :
    (∀ x, IsGLB ((dist x ·) '' E) (infDist x E)) ∧
    (∀ x, infDist x E = 0 ↔ x ∈ closure E) ∧
    (∀ x y, |infDist x E - infDist y E| ≤ dist x y) ∧ UniformContinuous (infDist · E) := by
  refine ⟨fun _ => isGLB_infDist he, fun _ => (mem_closure_iff_infDist_zero he).symm,
    fun x y => ?_, uniformContinuous_infDist_pt E⟩
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    (lipschitz_infDist_pt (s := E)).dist_le_mul x y
abbrev DistanceToSet := @exercise_4_20

theorem exercise_4_21 {K F : Set X} (hk : IsCompact K) (hf : IsClosed F) (hd : Disjoint K F) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ F, δ < dist x y := by
  obtain ⟨r, hr, h⟩ := exists_pos_forall_lt_edist hk hf hd
  refine ⟨r, by exact_mod_cast hr, fun x hx y hy => ?_⟩
  have e := h x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at e
  exact e
abbrev PositiveSeparation := @exercise_4_21

theorem exercise_4_21_failure :
    ∃ A B : Set (ℝ × ℝ), IsClosed A ∧ IsClosed B ∧ Disjoint A B ∧ ¬IsCompact A ∧
      ¬IsCompact B ∧ ∀ δ > 0, ∃ x ∈ A, ∃ y ∈ B, dist x y < δ := by
  let A : Set (ℝ × ℝ) := {p | p.2 = 0}
  let B : Set (ℝ × ℝ) := {p | p.1*p.2 = 1}
  have ha : IsClosed A := isClosed_eq continuous_snd continuous_const
  have hb : IsClosed B := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have hd : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro p (hp : p.2 = 0) (hq : p.1*p.2 = 1)
    simp [hp] at hq
  have H : ∀ δ > 0, ∃ x ∈ A, ∃ y ∈ B, dist x y < δ := by
    intro δ hδ
    refine ⟨((δ/2)⁻¹, 0), rfl, ((δ/2)⁻¹, δ/2), inv_mul_cancel₀ (by positivity), ?_⟩
    simp only [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg,
      abs_of_pos (half_pos hδ), max_lt_iff]
    exact ⟨hδ, half_lt_self hδ⟩
  refine ⟨A,B,ha,hb,hd,fun h => ?_,fun h => ?_,H⟩
  · obtain ⟨δ,hδ,k⟩ := exercise_4_21 h hb hd
    obtain ⟨x,hx,y,hy,e⟩ := H δ hδ
    exact (k x hx y hy).not_ge e.le
  obtain ⟨δ,hδ,k⟩ := exercise_4_21 h ha hd.symm
  obtain ⟨x,hx,y,hy,e⟩ := H δ hδ
  rw [dist_comm] at e
  exact (k y hy x hx).not_ge e.le
abbrev AxisAndHyperbolaHaveZeroSeparation := @exercise_4_21_failure

noncomputable def exercise_4_22_ratio (A B : Set X) (x : X) : ℝ :=
  infDist x A / (infDist x A + infDist x B)
noncomputable abbrev NormalizedSeparatingDistance := @exercise_4_22_ratio

theorem exercise_4_22 {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (na : A.Nonempty) (nb : B.Nonempty) (hd : Disjoint A B) :
    let f := exercise_4_22_ratio A B
    Continuous f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 ∧ (f x = 0 ↔ x ∈ A) ∧ (f x = 1 ↔ x ∈ B) := by
  have hp : ∀ x, 0 < infDist x A + infDist x B := by
    intro x
    by_cases h : x ∈ A
    · exact add_pos_of_nonneg_of_pos infDist_nonneg
        ((hb.notMem_iff_infDist_pos nb).mp (Set.disjoint_left.mp hd h))
    exact add_pos_of_pos_of_nonneg ((ha.notMem_iff_infDist_pos na).mp h) infDist_nonneg
  refine ⟨(continuous_infDist_pt A).div ((continuous_infDist_pt A).add (continuous_infDist_pt B))
    (fun x => (hp x).ne'), fun x => ?_⟩
  simp only [exercise_4_22_ratio, div_eq_zero_iff, (hp x).ne', or_false,
    div_eq_one_iff_eq (hp x).ne', ha.mem_iff_infDist_zero na, hb.mem_iff_infDist_zero nb]
  exact ⟨⟨div_nonneg infDist_nonneg (hp x).le,
    (div_le_one (hp x)).mpr (le_add_of_nonneg_right infDist_nonneg)⟩, trivial, by simp⟩
abbrev MetricSeparationByUnitIntervalFunction := @exercise_4_22

theorem exercise_4_22_zero {A : Set X} (ha : IsClosed A) :
    ∃ f : X → ℝ, Continuous f ∧ A = {x | f x = 0} := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact ⟨fun _ => 1, continuous_const, by simp [h]⟩
  exact ⟨_, continuous_infDist_pt (s := A), Set.ext fun _ => ha.mem_iff_infDist_zero h⟩
abbrev EveryClosedSetIsAZeroSet := @exercise_4_22_zero

theorem exercise_4_22_normal {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (hd : Disjoint A B) : ∃ V W : Set X, IsOpen V ∧ IsOpen W ∧ A ⊆ V ∧ B ⊆ W ∧ Disjoint V W := by
  rcases A.eq_empty_or_nonempty with rfl | na
  · exact ⟨∅,univ,isOpen_empty,isOpen_univ,Subset.rfl,subset_univ _,by simp⟩
  rcases B.eq_empty_or_nonempty with rfl | nb
  · exact ⟨univ,∅,isOpen_univ,isOpen_empty,subset_univ _,Subset.rfl,by simp⟩
  obtain ⟨hc,h⟩ := exercise_4_22 ha hb na nb hd
  let f := exercise_4_22_ratio A B
  refine ⟨f ⁻¹' Iio (1/2), f ⁻¹' Ioi (1/2), isOpen_Iio.preimage hc,
    isOpen_Ioi.preimage hc, fun x hx => ?_, fun x hx => ?_, Set.disjoint_left.mpr ?_⟩
  · change exercise_4_22_ratio A B x < 1/2
    rw [(h x).2.1.mpr hx]
    norm_num
  · change 1/2 < exercise_4_22_ratio A B x
    rw [(h x).2.2.mpr hx]
    norm_num
  exact fun _ hx hy => lt_asymm (show f _ < 1/2 from hx) hy
abbrev DisjointOpenNeighborhoodsOfClosedSets := @exercise_4_22_normal

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
