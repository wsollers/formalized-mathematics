import Tao.Analysis2.Chapter06.HemisphereCharts
import Tao.Analysis2.Chapter06.Equator

/-! Remark 6.6.5 (PDF 147). Supplied proof. In the absence of
fixed or antipodal points, projection onto the tangent plane
gives a nonzero vector at every point. The ratio of its two
chart descriptions then extends the square map of the equator
to a nonvanishing continuous map on the plane. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open scoped ComplexConjugate

theorem equatorialTransition {z : ℂ} (hz : ‖z‖ = 1) (v : RowVector 3)
    (ht : tangentAt !₂[z.re,z.im,0] v) :
    -tangentNumber 1 z v = z^2 * conj (tangentNumber (-1) z v) := by
  simp [tangentAt] at ht
  have hr : z * conj (tangentNumber (-1) z v) = -(conj z * tangentNumber 1 z v) := by
    apply Complex.ext
    · simp [tangentNumber]
      linear_combination 2 * ht
    · simp [tangentNumber]
      ring
  rw [sq,mul_assoc,hr,mul_neg,← mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
  simp

theorem tangentFieldHasZero {T : ↥unitTwoSphere → RowVector 3} (hc : Continuous T)
    (ht : ∀ x, tangentAt x.val (T x)) : ∃ x, T x = 0 := by
  by_contra! hn
  let U := chartField T 1 (by norm_num)
  let V := chartField T (-1) (by norm_num)
  have hu : Continuous U := chartFieldContinuous hc _ _
  have hv : Continuous V := chartFieldContinuous hc _ _
  have ha (z : ℂ) : U z ≠ 0 := tangentNumberNonzero _ _ z _ (ht _) (hn _)
  have hb (z : ℂ) : conj (V z) ≠ 0 := by
    exact (map_ne_zero _).mpr (tangentNumberNonzero _ _ z _ (ht _) (hn _) : V z ≠ 0)
  apply noSquareExtension (g := fun z => -U z / conj (V z))
    (hu.neg.div (by fun_prop) hb) (fun z => div_ne_zero (neg_ne_zero.mpr (ha z)) (hb z))
  intro z hz
  rw [div_eq_iff (hb z)]
  have he := poleChartEquator hz
  have heq := Subtype.ext (he.2.trans he.1.symm)
  unfold V U chartField
  rw [heq]
  apply equatorialTransition hz
  rw [← he.1]
  exact ht _

def projectedField (f : ↥unitTwoSphere → ↥unitTwoSphere) (x : ↥unitTwoSphere) : RowVector 3 :=
  (f x).val - rowDot x.val (f x).val • x.val

theorem projectedFieldContinuous {f : ↥unitTwoSphere → ↥unitTwoSphere} (hc : Continuous f) :
    Continuous (projectedField f) := by
  unfold projectedField rowDot
  simp only [Fin.sum_univ_three]
  fun_prop

theorem projectedFieldTangent (f : ↥unitTwoSphere → ↥unitTwoSphere) (x : ↥unitTwoSphere) :
    tangentAt x.val (projectedField f x) := by
  have hx := x.property
  unfold unitTwoSphere at hx
  simp only [Set.mem_setOf_eq] at hx
  unfold projectedField tangentAt
  simp only [PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul]
  have he : rowDot x.val (f x).val =
      x.val 0 * (f x).val 0 + x.val 1 * (f x).val 1 + x.val 2 * (f x).val 2 :=
    Fin.sum_univ_three _
  linear_combination -(rowDot x.val (f x).val) * hx - he

theorem remark_6_6_5 {f : ↥unitTwoSphere → ↥unitTwoSphere} (hc : Continuous f) :
    ∃ x, f x = x ∨ (f x).val = -x.val := by
  obtain ⟨x,hx⟩ := tangentFieldHasZero (projectedFieldContinuous hc) (projectedFieldTangent f)
  let c := rowDot x.val (f x).val
  have he : (f x).val = c • x.val := sub_eq_zero.mp hx
  have hu := x.property
  have hv := (f x).property
  simp only [unitTwoSphere,Set.mem_setOf_eq] at hu hv
  rw [he] at hv
  simp only [PiLp.smul_apply,smul_eq_mul] at hv
  have hs : c^2 = 1 := by linear_combination hv - c^2 * hu
  refine ⟨x,?_⟩
  rcases sq_eq_one_iff.mp hs with h|h
  · exact .inl (Subtype.ext (by rw [he,h,one_smul]))
  · exact .inr (by rw [he,h,neg_one_smul])

abbrev HairyBallFixedOrAntipodal := @remark_6_6_5

end

end Tao.Analysis2.Chapter06
