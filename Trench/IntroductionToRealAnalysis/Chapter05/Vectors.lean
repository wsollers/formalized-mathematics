import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter05
open Set Real
open scoped RealInnerProductSpace

abbrev p291_l19 (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev E := p291_l19
variable {n : ℕ} (x y z : E n) (a b : ℝ)

theorem definition_5_1_1 (i : Fin n) : (x+y) i = x i+y i ∧ (a • x) i = a*x i :=
  ⟨rfl,rfl⟩

theorem example_5_1_1 :
    let u : E 4 := !₂[1,-2,6,5]
    u + !₂[3,-5,4,1/2] = !₂[4,-7,10,11/2] ∧ (6:ℝ) • u = !₂[6,-12,36,30] := by
  constructor <;> ext i <;> fin_cases i <;> norm_num

theorem theorem_5_1_2 :
    x+y = y+x ∧ (x+y)+z = x+(y+z) ∧ (∃! o : E n, ∀ w, w+o = w) ∧
    (∃! w, x+w = 0) ∧ a • b • x = (a*b) • x ∧ (a+b) • x = a • x+b • x ∧
    a • (x+y) = a • x+a • y ∧ (1:ℝ) • x = x :=
  ⟨add_comm ..,add_assoc ..,⟨0,add_zero,fun o h => by simpa using h 0⟩,
    ⟨-x,add_neg_cancel x,fun w h => add_left_cancel (h.trans (add_neg_cancel x).symm)⟩,
    (mul_smul ..).symm,add_smul ..,smul_add ..,one_smul ..⟩

theorem p293_l21 (i : Fin n) :
    (0 : E n) i = 0 ∧ (-x) i = -x i ∧ x-y = x+(-y) :=
  ⟨rfl,rfl,sub_eq_add_neg ..⟩

theorem definition_5_1_3 :
    ‖x‖ = √(∑ i, x i ^ 2) ∧ dist x y = ‖x-y‖ ∧ dist x 0 = ‖x‖ ∧
    (x ∈ Metric.sphere 0 1 ↔ ‖x‖ = 1) := by
  rw [← EuclideanSpace.real_norm_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  simp [dist_eq_norm,Metric.mem_sphere]

theorem p293_l38 (a b : ℝ) : dist (WithLp.toLp 2 ![a] : E 1) (WithLp.toLp 2 ![b]) = |a-b| := by
  rw [dist_eq_norm,(definition_5_1_3 _ 0).1]; simp [Real.sqrt_sq_eq_abs]

theorem lengthOfSquare {x : E n} {r : ℝ} (hr : 0 ≤ r) (h : ∑ i, x i ^ 2 = r^2) :
    ‖x‖ = r := by rw [(definition_5_1_3 _ 0).1,h,Real.sqrt_sq hr]

theorem example_5_1_2 :
    let u : E 4 := !₂[1,-2,6,5]
    let v : E 4 := !₂[3,-5,4,1/2]
    ‖u‖ = √66 ∧ ‖v‖ = √201/2 ∧ ‖u-v‖ = √149/2 := by
  refine ⟨lengthOfSquare (by positivity) ?_, lengthOfSquare (by positivity) ?_,
    lengthOfSquare (by positivity) ?_⟩ <;>
    norm_num [Fin.sum_univ_succ,div_pow,Real.sq_sqrt]

theorem definition_5_1_4 : ⟪x,y⟫ = ∑ i, x i*y i := by
  simp [PiLp.inner_apply,Real.inner_apply,mul_comm]

theorem lemma_5_1_5 : |⟪x,y⟫| ≤ ‖x‖*‖y‖ ∧
    (|⟪x,y⟫| = ‖x‖*‖y‖ ↔ (∃ t : ℝ, x=t • y) ∨ (∃ t : ℝ, y=t • x)) := by
  refine ⟨abs_real_inner_le_norm .., ?_⟩
  constructor
  · intro h
    by_cases hx : x = 0
    · exact Or.inl ⟨0,by simp [hx]⟩
    by_cases hy : y = 0
    · exact Or.inr ⟨0,by simp [hy]⟩
    obtain ⟨r,_,hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℝ) hx hy).mp h
    exact Or.inr ⟨r,hr⟩
  · rintro (⟨t,rfl⟩|⟨t,rfl⟩) <;>
      simp [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
        norm_smul,abs_mul,abs_of_nonneg (sq_nonneg (_ : ℝ))] <;> ring

theorem p294_l28 : ‖x-a • y‖^2 = ‖x‖^2 - 2*⟪x,y⟫*a+a^2*‖y‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]; ring

theorem theorem_5_1_6 : ‖x+y‖ ≤ ‖x‖+‖y‖ ∧ (‖x+y‖ = ‖x‖+‖y‖ ↔
    (∃ t : ℝ, 0 ≤ t ∧ x=t • y) ∨ (∃ t : ℝ, 0 ≤ t ∧ y=t • x)) := by
  refine ⟨norm_add_le ..,?_⟩
  rw [norm_add_eq_iff_real]
  constructor
  · intro e
    by_cases h : y = 0
    · exact Or.inr ⟨0,le_rfl,by simp [h]⟩
    refine Or.inl ⟨‖x‖/‖y‖,by positivity,?_⟩
    rw [div_eq_inv_mul,mul_smul,← e,inv_smul_smul₀ (norm_ne_zero_iff.mpr h)]
  · rintro (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩) <;>
      simp [norm_smul,abs_of_nonneg ht,smul_smul,mul_comm]

theorem corollary_5_1_7 : ‖x-z‖ ≤ ‖x-y‖+‖y-z‖ := by
  simpa [dist_eq_norm] using dist_triangle x y z

abbrev corollary_5_1_8 := @abs_norm_sub_norm_le

theorem example_5_1_3 :
    ⟪x,y⟫ = Real.cos (InnerProductGeometry.angle x y)*(‖x‖*‖y‖) ∧
    ‖x-y‖^2 = ‖x‖^2+‖y‖^2-2*⟪x,y⟫ :=
  ⟨(InnerProductGeometry.cos_angle_mul_norm_mul_norm x y).symm,by rw [norm_sub_sq_real]; ring⟩

theorem example_5_1_4 : dist (x+y) x = ‖y‖ ∧ dist (x+y) y = ‖x‖ ∧
    ‖x+y‖ ≤ ‖x‖+‖y‖ := by simp [dist_eq_norm,norm_add_le]

theorem theorem_5_1_9 :
    ‖a • x‖ = |a| * ‖x‖ ∧ (0 ≤ ‖x‖ ∧ (‖x‖ = 0 ↔ x = 0)) ∧
    (0 ≤ ‖x-y‖ ∧ (‖x-y‖ = 0 ↔ x = y)) ∧ ⟪x,y⟫ = ⟪y,x⟫ ∧
    ⟪x,y+z⟫ = ⟪x,y⟫+⟪x,z⟫ ∧ ⟪a • x,y⟫ = a*⟪x,y⟫ ∧ ⟪x,a • y⟫ = a*⟪x,y⟫ :=
  ⟨norm_smul ..,⟨norm_nonneg _,norm_eq_zero⟩,⟨norm_nonneg _,by simp [sub_eq_zero]⟩,
    real_inner_comm ..,inner_add_right ..,real_inner_smul_left ..,real_inner_smul_right ..⟩

def definition_5_1_10 (x u : E n) (I : Set ℝ) := (fun t : ℝ => x+t • u) '' I
abbrev line (x u : E n) := definition_5_1_10 x u univ

theorem p298_l22 : segment ℝ x y = definition_5_1_10 x (y-x) (Icc 0 1) := by
  rw [segment_eq_image]; unfold definition_5_1_10
  congr 1; funext t; module

theorem exercise_5_1_8 {u v : E n} (hu : u ≠ 0) (hv : v ≠ 0) :
    line x u = line y v ↔ (∃ a : ℝ, u = a • v) ∧ ∃ b : ℝ, y-x = b • v := by
  constructor
  · intro e
    have h : ∀ t : ℝ, ∃ s : ℝ, y+s • v = x+t • u := by
      intro t
      have k : x+t • u ∈ line y v := e ▸ (show x+t • u ∈ line x u from ⟨t,trivial,rfl⟩)
      obtain ⟨s,_,hs⟩ := k; exact ⟨s,hs⟩
    obtain ⟨b,hb⟩ := h 0; obtain ⟨a,ha⟩ := h 1
    simp only [zero_smul,add_zero] at hb
    simp only [one_smul] at ha
    refine ⟨⟨a-b,?_⟩,⟨-b,?_⟩⟩
    · rw [sub_smul]; apply add_left_cancel (a := x); rw [← ha,← hb]; abel
    · rw [neg_smul,← hb]; abel
  · rintro ⟨⟨a,rfl⟩,b,hb⟩
    have ha : a ≠ 0 := fun h => hu (by simp [h])
    have ey : y = x+b • v := by rw [← hb]; abel
    rw [ey]
    apply Subset.antisymm
    · rintro _ ⟨t,_,rfl⟩; exact ⟨t*a-b,trivial,by module⟩
    · rintro _ ⟨t,_,rfl⟩
      exact ⟨(b+t)/a,trivial,by dsimp only; rw [smul_smul,div_mul_cancel₀ _ ha]; module⟩

theorem p298_l04 {u v : E n} (hu : u ≠ 0) (hv : v ≠ 0) :
    (line x v = line x u ↔ ∃ c : ℝ, c ≠ 0 ∧ v=c • u) ∧
    (0 < a → StrictMono (fun t : ℝ => t*a)) ∧
    (a < 0 → StrictAnti (fun t : ℝ => t*a)) := by
  rw [exercise_5_1_8 x x hv hu]
  refine ⟨⟨?_,?_⟩,fun h _ _ ht => mul_lt_mul_of_pos_right ht h,
    fun h _ _ ht => mul_lt_mul_of_neg_right ht h⟩
  · rintro ⟨⟨c,e⟩,_⟩; exact ⟨c,fun h => hv (by simp [e,h]),e⟩
  · rintro ⟨c,_,e⟩; exact ⟨⟨c,e⟩,0,by simp⟩

theorem example_5_1_5 :
    let p : E 3 := !₂[-1,3,-1]
    let v : E 3 := !₂[2,-4,0]
    (1/2:ℝ) • v = !₂[1,-2,0] ∧ (-2:ℝ) • v = !₂[-4,8,0] ∧
    segment ℝ p !₂[1,-1,-1] = definition_5_1_10 p v (Icc 0 1) := by
  dsimp; rw [p298_l22]
  have h : (!₂[1,-1,-1] : E 3) - !₂[-1,3,-1] = !₂[2,-4,0] := by
    ext i; fin_cases i <;> norm_num
  rw [h]; exact ⟨by ext i; fin_cases i <;> norm_num,by ext i; fin_cases i <;> norm_num,rfl⟩

abbrev RealCoordinateSpace := @p291_l19 -- 291:19-29
abbrev CoordinateOperations := @definition_5_1_1 -- 292:13-22
abbrev FourCoordinateArithmetic := @example_5_1_1 -- 292:29-43
abbrev VectorSpaceLaws := @theorem_5_1_2 -- 293:3-20
abbrev CoordinateNegativesAndSubtraction := @p293_l21 -- 293:21-29
abbrev EuclideanLengthAndDistance := @definition_5_1_3 -- 293:31-37
abbrev SingleCoordinateLength := @p293_l38 -- 293:38-41
abbrev FourCoordinateMetric := @example_5_1_2 -- 293:42-294:16
abbrev EuclideanDotProduct := @definition_5_1_4 -- 294:17-19
abbrev SchwarzIncludingZeroCases := @lemma_5_1_5 -- 294:20-69
abbrev QuadraticSchwarzEstimate := @p294_l28 -- 294:28-48
abbrev TriangleIncludingEquality := @theorem_5_1_6 -- 295:9-44
abbrev MetricTriangle := @corollary_5_1_7 -- 295:45-50
abbrev ReverseTriangle := @corollary_5_1_8 -- 296:3-14
abbrev CosineAndDotProduct := @example_5_1_3 -- 296:15-297:5
abbrev DiagonalBound := @example_5_1_4 -- 297:6-23
abbrev LengthAndBilinearIdentities := @theorem_5_1_9 -- 297:26-38
abbrev ParametricPiece := @definition_5_1_10 -- 299:10-20
abbrev EndpointParametrization := @p298_l22 -- 298:22-26
abbrev CoincidenceOfLines := @exercise_5_1_8 -- 309:101-108
abbrev RescalingLineParameters := @p298_l04 -- 298:4-21
abbrev OrientedLineExample := @example_5_1_5 -- 298:27-299:9

end Trench.IntroductionToRealAnalysis.Chapter05
