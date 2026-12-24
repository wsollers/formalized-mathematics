import Tao.Analysis2.Chapter06.BoundaryDerivatives
import Tao.Analysis2.Chapter06.CoordinateSquares

/-! Definition 6.3.1 through Lemma 6.3.5, PDF 135–136.
At interior points the domain condition is automatic eventually.
Approach along positive multiples of a direction, including the
zero direction. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Filter Topology Set

variable {m n : ℕ} [NeZero m] [NeZero n]
variable {E : Set (RowVector n)} {f L : RowVector n → RowVector m}
variable {x v : RowVector n} {a : RowVector m}

def definition_6_3_1 (E : Set (RowVector n)) (f : RowVector n → RowVector m)
    (x v : RowVector n) (a : RowVector m) :=
  x ∈ interior E ∧ Tendsto (rayQuotient f x v) (𝓝[>] 0) (𝓝 a)

abbrev HasDirectional := @definition_6_3_1

theorem rayStaysInside (hx : x ∈ interior E) (v : RowVector n) :
    {t : ℝ | x+t • v ∈ E} ∈ 𝓝 (0:ℝ) := by
  have hc : Continuous (fun t : ℝ => x + t • v) := by fun_prop
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝 0) (𝓝 x) := by simpa using hc.tendsto 0
  exact ht (mem_interior_iff_mem_nhds.mp hx)

theorem p135_l24 (hx : x ∈ interior E) :
    HasDirectional E f x v a ↔
      Tendsto (rayQuotient f x v) (𝓝[{t : ℝ | 0 < t ∧ x+t • v ∈ E}] 0) (𝓝 a) := by
  change _ ↔ Tendsto _ (𝓝[Ioi (0:ℝ) ∩ {t | x+t • v ∈ E}] 0) _
  rw [nhdsWithin_inter,nhdsWithin_eq_nhds.mpr (rayStaysInside hx v),
    inf_eq_left.mpr nhdsWithin_le_nhds]
  exact ⟨And.right,fun h => ⟨hx,h⟩⟩

abbrev DirectionalDomainCondition := @p135_l24

theorem remark_6_3_2 :
    (0:ℝ) ∈ frontier (Ici (0:ℝ)) ∧
    Tendsto (fun t : ℝ => ((0+t)^2-(0:ℝ)^2)/t)
      (𝓝[{t : ℝ | 0 < t ∧ 0+t ∈ Ici (0:ℝ)}] 0) (𝓝 0) := by
  constructor
  · simp
  · have he : {t : ℝ | 0 < t ∧ 0+t ∈ Ici (0:ℝ)} = Ioi 0 := by
      ext t
      simp
      exact fun h => h.le
    rw [he]
    apply (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [id_eq,zero_add,zero_pow (by decide),sub_zero,sq,mul_div_cancel_right₀ _ (ne_of_gt ht)]

abbrev InwardDerivativeOnHalfLine := remark_6_3_2

theorem negativeRight : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_neg_of_pos (show 0 < t from ht)

theorem negativeLeft : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (continuous_neg.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s := Iio 0))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact neg_pos.mpr (show t < 0 from ht)

theorem example_6_3_3 (f : ℝ → ℝ) (x b : ℝ) :
    (Tendsto (fun t => (f (x+t*1)-f x)/t) (𝓝[>] 0) (𝓝 b) ↔
      Tendsto (fun t => (f (x+t)-f x)/t) (𝓝[>] 0) (𝓝 b)) ∧
    (Tendsto (fun t => (f (x+t*(-1))-f x)/t) (𝓝[>] 0) (𝓝 (-b)) ↔
      Tendsto (fun t => (f (x+t)-f x)/t) (𝓝[<] 0) (𝓝 b)) := by
  refine ⟨by simp,?_⟩
  constructor
  · intro h
    simpa [Function.comp_def,div_neg] using (h.comp negativeLeft).neg
  · intro h
    simpa [Function.comp_def,div_neg] using (h.comp negativeRight).neg

abbrev TwoOneSidedDirections := example_6_3_3

def squareDirection : RowVector 2 := !₂[3,4]

theorem p136_l07 {t : ℝ} (ht : 0 < t) :
    rayQuotient coordinateSquares squareBase squareDirection t =
      !₂[6+9*t,16+16*t] := by
  ext i
  fin_cases i <;> simp [rayQuotient,coordinateSquares,squareBase,squareDirection] <;>
    field_simp <;> ring

abbrev SquareDirectionalQuotient := @p136_l07

theorem rowContinuous {X : Type*} [TopologicalSpace X] {g : X → RowVector m}
    (h : ∀ i, Continuous (fun t => g t i)) : Continuous g := by
  have hc : Continuous (fun t => (g t).ofLp) := continuous_pi h
  exact (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).comp hc

theorem example_6_3_4 : HasDirectional univ coordinateSquares squareBase squareDirection !₂[6,16] := by
  have hc : Continuous (fun t : ℝ => (!₂[6+9*t,16+16*t] : RowVector 2)) := by
    apply rowContinuous
    intro i
    fin_cases i <;> simp <;> fun_prop
  have he : Tendsto (fun t : ℝ => (!₂[6+9*t,16+16*t] : RowVector 2))
      (𝓝[>] 0) (𝓝 !₂[6,16]) := by
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine ⟨by simp,he.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (p136_l07 ht).symm

abbrev CoordinateSquareDirectionalDerivative := example_6_3_4

theorem lemma_6_3_5 (hx : x ∈ interior E) (hd : HasTotalDerivative E f x L)
    (v : RowVector n) : HasDirectional E f x v (L v) := by
  refine ⟨hx,?_⟩
  by_cases h : v = 0
  · have he : L 0 = 0 := map_zero (asLinearMap hd.2.2.1)
    subst v
    rw [he]
    unfold rayQuotient
    simp
  · exact rayLimit hx hd h

abbrev TotalImpliesDirectional := @lemma_6_3_5
abbrev exercise_6_3_1 := @lemma_6_3_5
abbrev VerifyTotalImpliesDirectional := @exercise_6_3_1

end

end Tao.Analysis2.Chapter06
