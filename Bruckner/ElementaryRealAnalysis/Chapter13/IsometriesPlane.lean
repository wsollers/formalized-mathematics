import Bruckner.ElementaryRealAnalysis.Chapter13.Isometries
import Bruckner.ElementaryRealAnalysis.Chapter13.Metric
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! Planar copies and obstructions, §13.6.3. The ordinary product has
the maximum metric; `WithLp 1` has the sum metric; `Rn 2` is Euclidean. -/

noncomputable section
namespace Bruckner.ElementaryRealAnalysis.Chapter13

open Set Chapter11

abbrev SumMetricPlane := WithLp 1 (ℝ × ℝ)

def halfSumDifference (x : ℝ × ℝ) : SumMetricPlane :=
  WithLp.toLp 1 ((x.1 + x.2) / 2, (x.1 - x.2) / 2)

private theorem halfSumNorm (x y : ℝ) :
    |(x + y) / 2| + |(x - y) / 2| = max |x| |y| := by
  rcases le_total 0 (x + y) with hp | hp <;> rcases le_total 0 (x - y) with hm | hm
  · rw [abs_of_nonneg (by linarith : 0 ≤ (x + y) / 2),
      abs_of_nonneg (by linarith : 0 ≤ (x - y) / 2), abs_of_nonneg (by linarith : 0 ≤ x),
      max_eq_left (show |y| ≤ x from abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonneg (by linarith : 0 ≤ (x + y) / 2),
      abs_of_nonpos (by linarith : (x - y) / 2 ≤ 0), abs_of_nonneg (by linarith : 0 ≤ y),
      max_eq_right (show |x| ≤ y from abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos (by linarith : (x + y) / 2 ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ (x - y) / 2), abs_of_nonpos (by linarith : y ≤ 0),
      max_eq_right (show |x| ≤ -y from abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring
  · rw [abs_of_nonpos (by linarith : (x + y) / 2 ≤ 0),
      abs_of_nonpos (by linarith : (x - y) / 2 ≤ 0), abs_of_nonpos (by linarith : x ≤ 0),
      max_eq_left (show |y| ≤ -x from abs_le.mpr ⟨by linarith, by linarith⟩)]
    ring

def exercise_13_6_50 : (ℝ × ℝ) ≃ᵢ SumMetricPlane := by
  refine IsometryEquiv.mk' halfSumDifference (fun y => (y.fst + y.snd, y.fst - y.snd)) ?_ ?_
  · intro y
    apply WithLp.ofLp_injective 1
    apply Prod.ext
    · change (y.fst + y.snd + (y.fst - y.snd)) / 2 = y.fst
      ring
    · change (y.fst + y.snd - (y.fst - y.snd)) / 2 = y.snd
      ring
  · apply isometry_iff_dist_eq.mpr
    intro x y
    rw [WithLp.prod_dist_eq_of_L1, Prod.dist_eq]
    change dist ((x.1 + x.2) / 2) ((y.1 + y.2) / 2) +
      dist ((x.1 - x.2) / 2) ((y.1 - y.2) / 2) = max (dist x.1 y.1) (dist x.2 y.2)
    simp only [Real.dist_eq]
    rw [show (x.1 + x.2) / 2 - (y.1 + y.2) / 2 = (x.1 - y.1 + (x.2 - y.2)) / 2 by ring,
      show (x.1 - x.2) / 2 - (y.1 - y.2) / 2 = (x.1 - y.1 - (x.2 - y.2)) / 2 by ring]
    exact halfSumNorm _ _

abbrev HalfSumAndDifferenceIsometry := exercise_13_6_50

theorem example_13_43 :
    (∃ e : (ℝ × ℝ) ≃ᵢ SumMetricPlane, ⇑e = halfSumDifference) ∧
    ¬ Isometry (WithLp.toLp 1 : ℝ × ℝ → SumMetricPlane) := by
  refine ⟨⟨exercise_13_6_50, rfl⟩, fun h => ?_⟩
  have hd := h.dist_eq (1, 1) (0, 0)
  rw [WithLp.prod_dist_eq_of_L1, Prod.dist_eq] at hd
  change dist (1 : ℝ) 0 + dist (1 : ℝ) 0 = max (dist (1 : ℝ) 0) (dist (1 : ℝ) 0) at hd
  norm_num [Real.dist_eq] at hd

abbrev MaximumAndSumMetricsAreIsometricButNotByTheIdentity := example_13_43

theorem planeDistanceSquared (x y : Rn 2) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  simp only [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

def planePoint (x y : ℝ) : Rn 2 := !₂[x, y]

@[simp] theorem planePoint_zero (x y : ℝ) : planePoint x y 0 = x := by rfl
@[simp] theorem planePoint_one (x y : ℝ) : planePoint x y 1 = y := by rfl

private def discreteFinMetric (n : ℕ) : MetricSpace (Fin n) := by
  apply metricOfLaws (d := fun i j : Fin n => if i = j then 0 else 1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    dsimp only
    split <;> norm_num
  · intro i j
    by_cases h : i = j <;> simp [h]
  · intro i j
    simp [eq_comm]
  · intro i j k
    by_cases h : i = k
    · subst k
      simp
    by_cases h' : k = j
    · subst k
      simp
    dsimp only
    rw [if_neg h, if_neg h']
    split <;> norm_num

private def gramEntry (x y : Rn 2) := x 0 * y 0 + x 1 * y 1

private theorem gramFromDistances (a x y : Rn 2) :
    2 * gramEntry (x - a) (y - a) =
      dist x a ^ 2 + dist y a ^ 2 - dist x y ^ 2 := by
  simp only [planeDistanceSquared, gramEntry, PiLp.sub_apply]
  ring

-- Three planar vectors have singular Gram matrix.
private theorem planarGram (u v w : Rn 2) :
    gramEntry u u * gramEntry v v * gramEntry w w +
      2 * gramEntry u v * gramEntry u w * gramEntry v w =
    gramEntry u u * gramEntry v w ^ 2 + gramEntry v v * gramEntry u w ^ 2 +
      gramEntry w w * gramEntry u v ^ 2 := by
  unfold gramEntry
  ring

private theorem noFourEquidistant (a b c d : Rn 2)
    (hba : dist b a = 1) (hca : dist c a = 1) (hda : dist d a = 1)
    (hbc : dist b c = 1) (hbd : dist b d = 1) (hcd : dist c d = 1) : False := by
  have diag (x : Rn 2) (h : dist x a = 1) : gramEntry (x - a) (x - a) = 1 := by
    have hg := gramFromDistances a x x
    rw [h, dist_self] at hg
    linarith
  have off (x y : Rn 2) (hx : dist x a = 1) (hy : dist y a = 1) (h : dist x y = 1) :
      gramEntry (x - a) (y - a) = 1 / 2 := by
    have hg := gramFromDistances a x y
    rw [hx, hy, h] at hg
    linarith
  have hg := planarGram (b - a) (c - a) (d - a)
  rw [diag b hba, diag c hca, diag d hda, off b c hba hca hbc,
    off b d hba hda hbd, off c d hca hda hcd] at hg
  norm_num at hg

theorem exercise_13_6_49 :
    letI := discreteFinMetric 3
    letI := discreteFinMetric 4
    (∃ f : Fin 3 → Rn 2, Isometry f) ∧ ¬ ∃ g : Fin 4 → Rn 2, Isometry g := by
  letI := discreteFinMetric 3
  letI := discreteFinMetric 4
  let f : Fin 3 → Rn 2 := ![planePoint 0 0, planePoint 1 0, planePoint (1 / 2) (Real.sqrt 3 / 2)]
  refine ⟨⟨f, isometry_iff_dist_eq.mpr ?_⟩, ?_⟩
  · intro i j
    by_cases h : i = j
    · subst j
      rw [dist_self, dist_self]
    change dist (f i) (f j) = if i = j then 0 else 1
    rw [if_neg h, ← sq_eq_sq₀ dist_nonneg zero_le_one, planeDistanceSquared]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [f] <;> nlinarith
  · rintro ⟨g, hg⟩
    have he (i j : Fin 4) (h : i ≠ j) : dist (g i) (g j) = 1 :=
      (hg.dist_eq i j).trans (if_neg h)
    exact noFourEquidistant (g 0) (g 1) (g 2) (g 3) (he _ _ (by decide))
      (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide))
      (he _ _ (by decide)) (he _ _ (by decide))

abbrev ThreeButNotFourDiscretePointsEmbedInTheEuclideanPlane := exercise_13_6_49

def halfSquare : Fin 4 → ℝ × ℝ :=
  ![(1 / 2, 1 / 2), (1 / 2, -1 / 2), (-1 / 2, 1 / 2), (-1 / 2, -1 / 2)]

theorem p866_l25 (i j : Fin 4) (h : i ≠ j) : dist (halfSquare i) (halfSquare j) = 1 := by
  fin_cases i <;> fin_cases j <;> first | contradiction | norm_num [halfSquare, Prod.dist_eq, Real.dist_eq, max_def]

abbrev MaximumMetricUnitSquareHasSixUnitDistances := p866_l25

theorem example_13_44 : ¬ Nonempty (Rn 2 ≃ᵢ (ℝ × ℝ)) := by
  rintro ⟨e⟩
  let f := e.symm ∘ halfSquare
  have he (i j : Fin 4) (h : i ≠ j) : dist (f i) (f j) = 1 :=
    (e.symm.dist_eq _ _).trans (p866_l25 i j h)
  exact noFourEquidistant (f 0) (f 1) (f 2) (f 3) (he _ _ (by decide))
    (he _ _ (by decide)) (he _ _ (by decide)) (he _ _ (by decide))
    (he _ _ (by decide)) (he _ _ (by decide))

abbrev EuclideanAndMaximumPlanesAreNotIsometric := example_13_44

theorem p866_l37 : Isometry (fun x : ℝ => planePoint x 0) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  simp [planeDistanceSquared, Real.dist_eq, sq_abs]

abbrev HorizontalEmbeddingOfTheRealLine := p866_l37

def example_13_45 : ℝ ≃ᵢ {x : Rn 2 | x 1 = 0} :=
  IsometryEquiv.mk' (fun x => ⟨planePoint x 0, rfl⟩) (fun y => y.val 0)
    (by
      intro y
      apply Subtype.ext
      ext i
      fin_cases i
      · rfl
      · exact (show y.val 1 = 0 from y.property).symm)
    (fun x y => p866_l37 x y)

abbrev RealLineIsometricToTheHorizontalAxis := example_13_45

private theorem lineIdentity {A : Type*} [MetricSpace A] {f : A → ℝ} (hf : Isometry f)
    (x y z : A) :
    (dist x y ^ 2 + dist x z ^ 2 - dist y z ^ 2) ^ 2 =
    4 * dist x y ^ 2 * dist x z ^ 2 := by
  rw [← hf.dist_eq x y, ← hf.dist_eq x z, ← hf.dist_eq y z]
  simp only [Real.dist_eq, sq_abs]
  ring

private theorem changeMetrics {A B : Type*} [m : MetricSpace B] (e : A ≃ B) :
    ∃ m₁ : MetricSpace A, ∃ m₂ : MetricSpace B,
      letI := m₁
      letI := m₂
      Nonempty (A ≃ᵢ B) := by
  letI := MetricSpace.induced e e.injective m
  exact ⟨inferInstance, m, ⟨{ toEquiv := e, isometry_toFun := fun _ _ => rfl }⟩⟩

theorem exercise_13_6_51 :
    ¬ Nonempty (ℝ ≃ᵢ Rn 2) ∧
    ∃ m₁ : MetricSpace ℝ, ∃ m₂ : MetricSpace (Rn 2),
      Nonempty (@IsometryEquiv ℝ (Rn 2) m₁.toPseudoEMetricSpace m₂.toPseudoEMetricSpace) := by
  constructor
  · rintro ⟨e⟩
    have h := lineIdentity e.symm.isometry (planePoint 0 0) (planePoint 1 0) (planePoint 0 1)
    norm_num [planeDistanceSquared] at h
  · have hc : Cardinal.mk ℝ = Cardinal.mk (ℝ × ℝ) := by
      rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_real, Cardinal.continuum_mul_self]
    obtain ⟨e⟩ := Cardinal.eq.mp hc
    exact changeMetrics ((e.trans (finTwoArrowEquiv ℝ).symm).trans
      (EuclideanSpace.equiv (Fin 2) ℝ).symm.toEquiv)

abbrev LineAndPlaneIsometricOnlyAfterChangingMetrics := exercise_13_6_51

abbrev positiveHyperbola : Set (Rn 2) := {x | x 1 = 1 / x 0 ∧ 0 < x 0}

theorem note_331 {Y : Type*} [MetricSpace Y] (h : Ioi (0 : ℝ) → Y) (hh : Isometry h) :
    Metric.diam (h '' {x : Ioi (0 : ℝ) | x.val < 1}) = 1 := by
  have hi : (Subtype.val : Ioi (0 : ℝ) → ℝ) '' {x | x.val < 1} = Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  rw [hh.diam_image, ← (isometry_subtype_coe (s := Ioi (0 : ℝ))).diam_image, hi,
    Real.diam_Ioo zero_le_one, sub_zero]

abbrev UnitOpenSegmentRetainsDiameterOneUnderAnyEmbedding := @note_331

theorem exercise_13_6_52 : ¬ Nonempty (Ioi (0 : ℝ) ≃ᵢ positiveHyperbola) := by
  rintro ⟨e⟩
  let a : positiveHyperbola := ⟨planePoint 1 1, by norm_num [positiveHyperbola]⟩
  let b : positiveHyperbola := ⟨planePoint 2 (1 / 2), by norm_num [positiveHyperbola]⟩
  let c : positiveHyperbola := ⟨planePoint (1 / 2) 2, by norm_num [positiveHyperbola]⟩
  have h := lineIdentity ((isometry_subtype_coe (s := Ioi (0 : ℝ))).comp e.symm.isometry) a b c
  have hd (x y : positiveHyperbola) : dist x y ^ 2 =
      (x.val 0 - y.val 0) ^ 2 + (x.val 1 - y.val 1) ^ 2 := planeDistanceSquared _ _
  rw [hd a b, hd a c, hd b c] at h
  norm_num [a, b, c] at h

abbrev PositiveHyperbolaIsNotIsometricToThePositiveRay := exercise_13_6_52

end Bruckner.ElementaryRealAnalysis.Chapter13
