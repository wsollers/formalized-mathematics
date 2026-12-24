import Tao.Analysis2.Chapter06.SecondPartials
import Tao.Analysis2.Chapter04.ExponentialSeries

/-! Theorem 6.5.4, PDF 145. Translate the small rectangle by
the given base point. Work one output component at a time.
The fundamental theorem along two parallel sides writes the
symmetric rectangular difference as a single integral. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set Chapter04 Tao.Analysis1.Chapter11

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m}
variable {D : Fin n → RowVector n → RowVector m}
variable {H : Fin n → Fin n → RowVector n → RowVector m}
variable {x y : RowVector n} {δ : ℝ}

theorem normBasisRow (i : Fin n) : ‖basisRow i‖ = 1 := by
  simp [basisRow,definition_6_1_5,EuclideanSpace.single]

theorem rectangleInside {s t : ℝ} (i j : Fin n) (hs : s ∈ Icc 0 δ) (ht : t ∈ Icc 0 δ) :
    x+s • basisRow i+t • basisRow j ∈ Metric.closedBall x (2*δ) := by
  rw [Metric.mem_closedBall,dist_eq_norm,add_assoc,add_sub_cancel_left]
  apply le_trans (norm_add_le _ _)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs.1,
    abs_of_nonneg ht.1,normBasisRow,normBasisRow,mul_one,mul_one,two_mul]
  exact add_le_add hs.2 ht.2

def p145_l56 (f : RowVector n → RowVector m) (x : RowVector n) (i j : Fin n) (δ : ℝ) (k : Fin m) :=
  f (x+δ • basisRow i+δ • basisRow j) k - f (x+δ • basisRow i) k -
    f (x+δ • basisRow j) k + f x k

abbrev rectangularDifference := @p145_l56

theorem p146_l22 (f : RowVector n → RowVector m) (x : RowVector n) (i j : Fin n)
    (δ : ℝ) (k : Fin m) :
    rectangularDifference f x i j δ k = rectangularDifference f x j i δ k := by
  unfold rectangularDifference p145_l56
  rw [add_right_comm x]
  ring

abbrev RectangularSymmetry := @p146_l22

theorem p145_l57 (h : SecondPartialData E f D H) (hδ : 0 < δ) (i : Fin n) (k : Fin m)
    (hs : ∀ t ∈ Icc 0 δ, y+t • basisRow i ∈ E) :
    RI (Icc 0 δ) (fun t => D i (y+t • basisRow i) k) (f (y+δ • basisRow i) k - f y k) := by
  have hc : ContinuousOn (fun t : ℝ => D i (y+t • basisRow i)) (Icc 0 δ) :=
    (h.firstContinuous i).comp (by fun_prop) (fun _ ht => hs _ ht)
  have hu := (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) k).comp_continuousOn hc
  have hd (t) (ht : t ∈ Icc 0 δ) :
      HasDerivAt (fun s : ℝ => f (y+s • basisRow i) k) (D i (y+t • basisRow i) k) t :=
    translatedPartial (h.first i _ (hs t ht)) k
  simpa only [Function.comp_def,zero_smul,add_zero] using primitiveIntegral hδ.le hu hd

abbrev CoordinateSegmentIntegral := @p145_l57

def firstPartialJump (D : Fin n → RowVector n → RowVector m) (x : RowVector n)
    (i j : Fin n) (δ : ℝ) (k : Fin m) (t : ℝ) :=
  D i (x+t • basisRow i+δ • basisRow j) k - D i (x+t • basisRow i) k

theorem p145_l73 (h : SecondPartialData E f D H) (hδ : 0 < δ) (i j : Fin n) (k : Fin m)
    (hs : Metric.closedBall x (2*δ) ⊆ E) :
    RI (Icc 0 δ) (firstPartialJump D x i j δ k) (rectangularDifference f x i j δ k) := by
  have h₀ : (0:ℝ) ∈ Icc 0 δ := left_mem_Icc.mpr hδ.le
  have h₁ : δ ∈ Icc 0 δ := right_mem_Icc.mpr hδ.le
  have ht := p145_l57 h hδ i k (y := x+δ • basisRow j)
    (fun _ hu => hs (rectangleInside j i h₁ hu))
  have hb := p145_l57 h hδ i k (y := x) (fun t hu =>
    hs (by simpa using (rectangleInside (x := x) j i h₀ hu)))
  have he : rectangularDifference f x i j δ k =
      (f (x+δ • basisRow j+δ • basisRow i) k - f (x+δ • basisRow j) k) -
      (f (x+δ • basisRow i) k - f x k) := by
    unfold rectangularDifference p145_l56
    rw [add_right_comm x]
    ring
  rw [he]
  apply (ht.sub hb).congr
  intro t _
  rw [Pi.sub_apply,firstPartialJump,add_right_comm x]

abbrev IntegralOfPartialJump := @p145_l73

end

end Tao.Analysis2.Chapter06
