import Mathlib.Data.Finset.Max
import Mathlib.Geometry.Euclidean.Congruence
import Mathlib.Geometry.Euclidean.Similarity
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace Kinsey.TopologyOfSurfaces.Chapter01

open EuclideanGeometry Real
open scoped Congruent Similar MeasureTheory Pointwise NNReal

variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem p007_l25 :
    Equivalence (Congruent (ι := ι) (P₁ := E) (P₂ := E)) :=
  ⟨Congruent.refl, fun h => h.symm, fun h k => h.trans k⟩

abbrev CongruenceEquivalence := @p007_l25

theorem p007_l27 (v : ι → E) {f : E → E} (hf : Isometry f) : f ∘ v ≅ v :=
  (Congruent.refl v).comp_left hf

abbrev RigidMotionsPreserveShape := @p007_l27

theorem p007_l30 {a b c x y z : E} (hab : dist a b = dist x y)
    (h : ∠ a b c = ∠ x y z) (hbc : dist b c = dist y z) :
    ![a, b, c] ≅ ![x, y, z] :=
  side_angle_side h hab hbc

abbrev TwoSidesAndAngle := @p007_l30

theorem p007_l31 (a b c : E) (hne : b ≠ a) :
    ∠ a b c + ∠ b c a + ∠ c a b = π :=
  angle_add_angle_add_angle_eq_pi c hne

abbrev TriangleAngleSum := @p007_l31

theorem p007_l32 (a b c : E) (h : ∠ a b c = π / 2) :
    dist a c ^ 2 = dist a b ^ 2 + dist c b ^ 2 := by
  simpa only [pow_two] using
    (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two a b c).mpr h

abbrev RightTriangleSquares := @p007_l32

def triangleArea (a b c : E) := dist a b * dist c b * sin (∠ a b c) / 2
def perimeter (a b c : E) := dist a b + dist b c + dist c a
def menger (a b c : E) := 4 * triangleArea a b c / (dist a b * dist b c * dist c a)

theorem p009_l07 [MeasurableSpace E] [BorelSpace E] {u v : ι → E} (h : u ≅ v) :
    (∀ d : ℝ, 0 ≤ d → μH[d] (Set.range u) = μH[d] (Set.range v)) ∧
    (∀ i j k, ∠ (u i) (u j) (u k) = ∠ (v i) (v j) (v k)) ∧
    ∀ i j k, menger (u i) (u j) (u k) = menger (v i) (v j) (v k) := by
  refine ⟨?_, angle_eq_of_congruent h, fun i j k => ?_⟩
  · intro d hd
    let idx (x : Set.range u) := Classical.choose x.property
    have he (x : Set.range u) : u (idx x) = x.val := Classical.choose_spec x.property
    let f (x : Set.range u) := v (idx x)
    have hf : Isometry f := by
      apply isometry_iff_dist_eq.mpr
      intro x y
      change dist (v (idx x)) (v (idx y)) = dist x.val y.val
      rw [← h.dist_eq, he, he]
    have hr : Set.range f = Set.range v := by
      ext z
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨idx x, rfl⟩
      · rintro ⟨i, rfl⟩
        let x : Set.range u := ⟨u i, i, rfl⟩
        refine ⟨x, dist_eq_zero.mp ?_⟩
        change dist (v (idx x)) (v i) = 0
        rw [← h.dist_eq, he]
        exact dist_self _
    have hu := (isometry_subtype_coe (s := Set.range u)).hausdorffMeasure_image
      (Or.inl hd) Set.univ
    have hv := hf.hausdorffMeasure_image (Or.inl hd) Set.univ
    rw [Set.image_univ, Subtype.range_coe] at hu
    rw [Set.image_univ, hr] at hv
    exact hu.trans hv.symm
  · simp only [menger, triangleArea, h.dist_eq, angle_eq_of_congruent h]

abbrev RigidMeasureAndCurvature := @p009_l07

theorem p009_l16 {a b c x y z : E} (h : ![a, b, c] ≅ ![x, y, z]) :
    (∀ i j, dist (![a, b, c] i) (![a, b, c] j) = dist (![x, y, z] i) (![x, y, z] j)) ∧
    (∀ i j k, ∠ (![a, b, c] i) (![a, b, c] j) (![a, b, c] k) =
      ∠ (![x, y, z] i) (![x, y, z] j) (![x, y, z] k)) ∧
    triangleArea a b c = triangleArea x y z ∧ perimeter a b c = perimeter x y z := by
  have hab : dist a b = dist x y := h.dist_eq 0 1
  have hbc : dist b c = dist y z := h.dist_eq 1 2
  have hcb : dist c b = dist z y := h.dist_eq 2 1
  have hca : dist c a = dist z x := h.dist_eq 2 0
  have ha : ∠ a b c = ∠ x y z := angle_eq_of_congruent h 0 1 2
  exact ⟨h.dist_eq, angle_eq_of_congruent h,
    by rw [triangleArea, triangleArea, hab, hcb, ha], by rw [perimeter, perimeter, hab, hbc, hca]⟩

abbrev CongruentTriangleData := @p009_l16

theorem figure_1_3 (a b c d : E) (hd : d ≠ 0) :
    (![a + d, b + d, c + d] ≅ ![a, b, c]) ∧
    Set.range ![a + d, b + d, c + d] ≠ Set.range ![a, b, c] := by
  have shift (x y : E) : dist (x + d) (y + d) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]
  refine ⟨side_side_side (shift a b) (shift b c) (shift c a), ?_⟩
  intro h
  obtain ⟨i, -, hmax⟩ := (Finset.univ : Finset (Fin 3)).exists_max_image
    (fun i => inner ℝ d (![a, b, c] i)) Finset.univ_nonempty
  have hm : ![a, b, c] i + d ∈ Set.range ![a + d, b + d, c + d] := by
    refine ⟨i, ?_⟩
    fin_cases i <;> rfl
  rw [h] at hm
  obtain ⟨j, hj⟩ := hm
  have hle : inner ℝ d (![a, b, c] j) ≤ inner ℝ d (![a, b, c] i) :=
    hmax j (Finset.mem_univ j)
  rw [hj, inner_add_right] at hle
  exact (lt_add_of_pos_right _ (real_inner_self_pos.mpr hd)).not_ge hle

abbrev TranslatedTriangle := @figure_1_3

theorem p010_l02 : Equivalence (Similar (ι := ι) (P₁ := E) (P₂ := E)) :=
  ⟨Similar.refl, fun h => h.symm, fun h k => h.trans k⟩

abbrev SimilarityEquivalence := @p010_l02

theorem p010_l03 {a b c x y z : E} (h : ![a, b, c] ∼ ![x, y, z]) :
    (∠ a b c = ∠ x y z ∧ ∠ b c a = ∠ y z x ∧ ∠ c a b = ∠ z x y) ∧
    ∃ r : ℝ, 0 < r ∧
      (∀ i j, dist (![a, b, c] i) (![a, b, c] j) =
        r * dist (![x, y, z] i) (![x, y, z] j)) ∧
      triangleArea a b c = r ^ 2 * triangleArea x y z := by
  obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.mp h
  have hab : dist a b = r * dist x y := hd 0 1
  have hcb : dist c b = r * dist z y := hd 2 1
  refine ⟨h.angle_eq_all, r, hr, hd, ?_⟩
  rw [triangleArea, triangleArea, hab, hcb, h.angle_eq]
  ring

abbrev SimilarTriangleData := @p010_l03

theorem p010_l03_area [MeasurableSpace E] [BorelSpace E] {u v : ι → E} (h : u ∼ v) :
    ∃ r : ℝ, 0 < r ∧ (∀ i j, dist (u i) (u j) = r * dist (v i) (v j)) ∧
      μH[2] (Set.range u) = ‖r‖₊ ^ (2 : ℝ) • μH[2] (Set.range v) := by
  obtain ⟨r, hr, hd⟩ := similar_iff_exists_pos_dist_eq.mp h
  refine ⟨r, hr, hd, ?_⟩
  have hc : u ≅ (fun i => r • v i) := by
    apply congruent_iff_dist_eq.mpr
    intro i j
    rw [dist_smul₀, Real.norm_of_nonneg hr.le, hd]
  rw [(p009_l07 hc).1 2 (by norm_num), Set.range_smul]
  exact MeasureTheory.Measure.hausdorffMeasure_smul₀ (by norm_num) hr.ne' _

abbrev AreaUnderSimilarity := @p010_l03_area

theorem p010_l04_counterexample (a b c d : E) (hd : d ≠ 0) (hab : a ≠ b) :
    ∃ t : Fin 3 → E, (t ∼ ![a, b, c]) ∧ Set.range t ≠ Set.range ![a, b, c] ∧
      0 < dist (t 0) (t 1) ∧ dist (t 0) (t 1) = dist a b := by
  obtain ⟨h, hn⟩ := figure_1_3 a b c d hd
  refine ⟨_, h.similar, hn, ?_, h.dist_eq 0 1⟩
  rw [h.dist_eq]
  exact dist_pos.mpr hab

abbrev UnitRatioCounterexample := @p010_l04_counterexample

-- Scale factor not 1: added because of Errata Kinsey-030.
theorem p010_l04_corrected (r d : ℝ) (hd : 0 < d) : r * d = d ↔ r = 1 := by
  calc
    r * d = d ↔ r * d = 1 * d := by rw [one_mul]
    _ ↔ r = 1 := mul_right_cancel_iff_of_pos hd

abbrev EqualSideForcesUnitScale := p010_l04_corrected

end Kinsey.TopologyOfSurfaces.Chapter01
