import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.RadialDerivative
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open Function MeasureTheory Real
local notation "R" n:max => Fin n → ℝ
local notation "vec" i:max => (Pi.single i (1:ℝ))
local notation "M" => helper_minor
local notation "V" => helper_value
local notation "d" => definition_10_18
variable {k n : ℕ} {I : Fin (k+1) → Fin n} {x : R n}


local notation "P" => exercise_10_23_square
local notation "E" => exercise_10_23_domain
local notation "C" => helper_radial_contraction
local notation "w" => helper_radial_weight
local notation "ω" => exercise_10_23

variable {i : Fin n}
local notation "J" => Fin.snoc

def exercise_10_23_g (k : ℕ) (t : ℝ) :=
  ∫ s in (-1:ℝ)..t, (1-s^2)^(((k:ℝ)-1)/2)
noncomputable abbrev AngularAuxiliaryIntegral := @exercise_10_23_g
local notation "G" => exercise_10_23_g

theorem exercise_10_23_g_deriv {t : ℝ} (h : t ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt (G k) ((1-t^2)^(((k:ℝ)-1)/2)) t := by
  let a := ((k:ℝ)-1)/2
  have b : -1 < a := by unfold a; linarith [Nat.cast_nonneg (α := ℝ) k]
  have e : IntervalIntegrable (fun s : ℝ => (s+1)^a) volume (-1) t :=
    by simpa using (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t+1) b).comp_add_right 1
  have c : ContinuousOn (fun s : ℝ => (1-s)^a) (uIcc (-1) t) := by
    rw [uIcc_of_le h.1.le]
    intro s hs
    exact ((continuousAt_const.sub continuousAt_id).rpow_const
      (.inl (sub_pos.mpr (hs.2.trans_lt h.2)).ne')).continuousWithinAt
  have p : 0 < 1-t^2 := by nlinarith [h.1,h.2]
  apply intervalIntegral.integral_hasDerivAt_right
  · apply (e.mul_continuousOn c).congr_uIoo
    rw [uIoo_of_lt h.1]
    intro s hs
    dsimp only
    rw [← Real.mul_rpow (by linarith [hs.1] : 0 ≤ s+1) (by linarith [hs.2,h.2] : 0 ≤ 1-s),show (s+1)*(1-s) = 1-s^2 by ring]
  · exact (by fun_prop : Measurable (fun s : ℝ => (1-s^2)^a)).stronglyMeasurable.stronglyMeasurableAtFilter
  exact (continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const (.inl p.ne')
noncomputable abbrev AngularIntegralDerivative := @exercise_10_23_g_deriv

theorem helper_g_smooth (k : ℕ) : ContDiffOn ℝ 1 (G k) (Ioo (-1:ℝ) 1) := by
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by simp,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht => (exercise_10_23_g_deriv ht).differentiableAt.differentiableWithinAt,
    by simp,?_⟩
  rw [contDiffOn_zero]
  refine ContinuousOn.congr (f := fun t : ℝ => (1-t^2)^(((k:ℝ)-1)/2)) ?_
    (fun t h => (exercise_10_23_g_deriv h).deriv)
  intro t ht
  exact ((continuousAt_const.sub (continuousAt_id.pow 2)).rpow_const
    (.inl (show 1-t^2 ≠ 0 by nlinarith [ht.1,ht.2]))).continuousWithinAt
noncomputable abbrev AngularIntegralRegularity := @helper_g_smooth

theorem helper_snoc_square (I : Fin (k+1) → Fin n) (i : Fin n) (x : R n) :
    P (J I i) x = P I x + (x i)^2 := by
  rw [exercise_10_23_square,Fin.sum_univ_castSucc]
  simp [exercise_10_23_square]
noncomputable abbrev ExtendPartialRadius := @helper_snoc_square

theorem exercise_10_23_nested (I : Fin (k+1) → Fin n) (i : Fin n) :
    E I ⊆ E (J I i) := by
  intro x h
  change 0 < P (J I i) x
  rw [helper_snoc_square]
  exact add_pos_of_pos_of_nonneg h (sq_nonneg _)
noncomputable abbrev NestedRadialDomains := @exercise_10_23_nested

def helper_latitude (I : Fin (k+1) → Fin n) (i : Fin n) (x : R n) :=
  x i / √(P (J I i) x)
noncomputable abbrev LatitudeRatio := @helper_latitude

local notation "L" => helper_latitude

theorem helper_latitude_range (h : x ∈ E I) (i : Fin n) :
    L I i x ∈ Ioo (-1:ℝ) 1 := by
  have p : 0 < P I x := h
  have e : 0 < P (J I i) x := exercise_10_23_nested I i h
  have a := Real.sq_sqrt e.le
  rw [helper_snoc_square] at a
  unfold helper_latitude
  rw [helper_snoc_square]
  have b : 0 < √(P I x + x i^2) := by positivity
  exact ⟨(lt_div_iff₀ b).mpr (by nlinarith),(div_lt_iff₀ b).mpr (by nlinarith)⟩
noncomputable abbrev LatitudeStrictRange := @helper_latitude_range

def exercise_10_23_factor (I : Fin (k+1) → Fin n) (i : Fin n) (x : R n) :=
  (-1:ℝ)^(k+2) * G k (L I i x)
noncomputable abbrev RadialPrimitiveFactor := @exercise_10_23_factor

local notation "B" => exercise_10_23_factor

theorem helper_factor_regular (I : Fin (k+1) → Fin n) (i : Fin n) :
    ContDiffOn ℝ 1 (B I i) (E I) := by
  have p (x) (h : x ∈ E I) : 0 < P (J I i) x := exercise_10_23_nested I i h
  have a : ContDiffOn ℝ 1 (P (J I i)) (E I) := by unfold exercise_10_23_square; fun_prop
  have b : ContDiffOn ℝ 1 (L I i) (E I) :=
    (show ContDiffOn ℝ 1 (fun x : R n => x i) (E I) by fun_prop).div
      (a.sqrt (fun x h => (p x h).ne')) (fun x h => (sqrt_pos.mpr (p x h)).ne')
  exact contDiffOn_const.mul ((helper_g_smooth k).comp b (fun x h => helper_latitude_range h i))
noncomputable abbrev RadialFactorRegularity := @helper_factor_regular

theorem helper_latitude_deriv (h : x ∈ E I) (i : Fin n) (y : R n) :
    fderiv ℝ (B I i) x y =
      (-1:ℝ)^(k+2) * (1-(L I i x)^2)^(((k:ℝ)-1)/2) *
      ((y i * √(P (J I i) x) - x i * ((∑ l, x ((J I i : Fin (k+2) → Fin n) l) * y ((J I i : Fin (k+2) → Fin n) l)) / √(P (J I i) x))) /
        P (J I i) x) := by
  have p : 0 < P (J I i) x := exercise_10_23_nested I i h
  have b := sqrt_pos.mpr p
  have c := ((helper_factor_regular I i).contDiffAt ((helper_radial_domain_open I).mem_nhds h)).differentiableAt one_ne_zero
  apply (c.hasFDerivAt.hasLineDerivAt y).unique
  let z := fun t : ℝ => x + t • y
  have a (j : Fin n) : HasDerivAt (fun t => z t j) (y j) 0 := by
    simpa [z] using ((hasDerivAt_id' (0:ℝ)).mul_const (y j)).const_add (x j)
  have t : z 0 = x := by simp [z]
  have q : HasDerivAt (fun t => P (J I i) (z t)) (2 * ∑ j, x ((J I i : Fin (k+2) → Fin n) j)* y ((J I i : Fin (k+2) → Fin n) j)) 0 := by
    rw [Finset.mul_sum]
    apply HasDerivAt.fun_sum
    intro j _
    apply ((a ((J I i : Fin (k+2) → Fin n) j)).pow 2).congr_deriv
    simp [t]; ring
  have dw := (a i).div (q.sqrt (by rw [t]; exact p.ne')) (by rw [t]; exact b.ne')
  have e := ((exercise_10_23_g_deriv (k := k) (helper_latitude_range
    (show z 0 ∈ E I by rwa [t]) i)).comp (0:ℝ) dw).const_mul ((-1:ℝ)^(k+2))
  simp only [t,Real.sq_sqrt p.le] at e
  unfold HasLineDerivAt
  convert! e using 1
  <;> ring
noncomputable abbrev RadialFactorDerivative := @helper_latitude_deriv

theorem exercise_10_23_euler (h : x ∈ E I) (i : Fin n) : fderiv ℝ (B I i) x x = 0 := by
  have p : 0 < P (J I i) x := exercise_10_23_nested I i h
  have b := sqrt_pos.mpr p
  rw [helper_latitude_deriv h,show (∑ l, x ((J I i : Fin (k+2) → Fin n) l) * x ((J I i : Fin (k+2) → Fin n) l)) = P (J I i) x by
    simp [exercise_10_23_square,sq]]
  rw [show P (J I i) x / √(P (J I i) x) = √(P (J I i) x) from
    (div_eq_iff b.ne').mpr (Real.mul_self_sqrt p.le).symm]
  ring
noncomputable abbrev RadialFactorEulerIdentity := @exercise_10_23_euler

theorem helper_power_ratio {a b : ℝ} (p : 0 < a) (u : 0 < b) (k : ℕ) :
    (a/b)^(((k:ℝ)-1)/2) = (√a/√b)^k / (√a/√b) := by
  rw [← Real.sqrt_div p.le,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_mul (div_pos p u).le,
    ← Real.rpow_sub (div_pos p u)]
  congr 1; ring
noncomputable abbrev LatitudePowerRatio := @helper_power_ratio

theorem exercise_10_23_last (h : x ∈ E I) (a : i ∉ Set.range I) :
    fderiv ℝ (B I i) x (vec i) * w I x = (-1:ℝ)^(k+2) * w (J I i) x := by
  have p : 0 < P (J I i) x := exercise_10_23_nested I i h
  have b := sqrt_pos.mpr p
  have c : 0 < P I x := h
  have u := sqrt_pos.mpr c
  have l : 1 - (L I i x)^2 = P I x / P (J I i) x := by
    rw [helper_latitude,div_pow,sq_sqrt p.le]
    field_simp
    rw [helper_snoc_square]
    ring
  have e : ∀ j, I j ≠ i := fun j b => a ⟨j,b⟩
  rw [helper_latitude_deriv h,l,helper_power_ratio c p,Fin.sum_univ_castSucc]
  simp [e,helper_radial_weight,div_pow,pow_succ]
  field_simp
  ring_nf
  simp only [Real.sq_sqrt p.le,Real.sq_sqrt c.le]
  rw [show √(P (J I i) x)^4 = P (J I i) x ^ 2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,Real.sq_sqrt p.le],helper_snoc_square]
  ring
noncomputable abbrev RadialFactorLastPartial := @exercise_10_23_last

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
