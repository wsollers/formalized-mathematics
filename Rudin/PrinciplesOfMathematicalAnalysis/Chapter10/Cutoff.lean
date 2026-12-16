import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Simplex
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.CellBounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

local notation "S" => definition_10_1_slice
local notation "J" => definition_10_1_iterated
open Finset

local notation "Q" n:max => example_10_4_simplex n
local notation "I" n:max => Set.Icc (0:R n) 1

def example_10_4_cutoff (δ t : ℝ) := max 0 (min 1 ((1-t)/δ))
noncomputable abbrev SimplexCutoff := @example_10_4_cutoff
local notation "φ" => example_10_4_cutoff

theorem example_10_4_pieces {δ : ℝ} (h : 0 < δ) (t : ℝ) :
    φ δ t = if t ≤ 1-δ then 1 else if t ≤ 1 then (1-t)/δ else 0 := by
  unfold example_10_4_cutoff
  split_ifs with a b
  · rw [min_eq_left ((le_div_iff₀ h).mpr (by linarith)),max_eq_right zero_le_one]
  · rw [min_eq_right ((div_le_iff₀ h).mpr (by linarith)),
      max_eq_right (div_nonneg (by linarith) h.le)]
  exact max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) h.le))
noncomputable abbrev CutoffBranches := @example_10_4_pieces

def example_10_4_weight (δ : ℝ) (f : (R n) → ℝ) (x : R n) :=
  φ δ (∑ i, x i) * (Q n).indicator f x
noncomputable abbrev SimplexWeight := @example_10_4_weight
local notation "W" => example_10_4_weight

theorem example_10_4_continuous (C : ContinuousOn f (Q n)) (δ : ℝ) :
    ContinuousOn (W δ f) (I n) := by
  let K := {x : R n | 1 ≤ ∑ i, x i}
  have k : IsClosed K := isClosed_le continuous_const (by fun_prop)
  have L : ContinuousOn (W δ f) (Q n) := by
    have d : Continuous (fun x : R n => φ δ (∑ i, x i)) := by
      unfold example_10_4_cutoff
      fun_prop
    exact (d.continuousOn.mul C).congr (fun x hx => by simp [example_10_4_weight,hx])
  have H : ContinuousOn (W δ f) K := by
    apply (continuousOn_const (c := (0:ℝ))).congr
    intro x hx
    by_cases h : x ∈ Q n
    · simp [example_10_4_weight,le_antisymm h.2 hx,example_10_4_cutoff]
    simp [example_10_4_weight,h]
  apply (L.union_of_isClosed H example_10_4_closed k).mono
  intro x hx
  rcases le_total (∑ i, x i) 1 with l|l
  · exact .inl ⟨hx.1,l⟩
  exact .inr l
noncomputable abbrev WeightedSimplexContinuity := @example_10_4_continuous

theorem example_10_4_strip {δ : ℝ} (h : 0 < δ) (i : Fin n)
    (x : R n) (t : ℝ) (e : W δ f (update x i t) ≠ (Q n).indicator f (update x i t)) :
    t ∈ Set.Ioc (1-δ-∑ j ∈ Finset.univ.erase i, x j) (1-∑ j ∈ Finset.univ.erase i, x j) := by
  have q : update x i t ∈ Q n := by
    by_contra r
    exact e (by simp [example_10_4_weight,r])
  have a : 1-δ < ∑ j, update x i t j := by
    by_contra! l
    exact e (by rw [example_10_4_weight,example_10_4_pieces h,if_pos l,one_mul])
  have b := q.2
  have L : (∑ j, update x i t j) = t + ∑ j ∈ Finset.univ.erase i, x j := by
    rw [← add_sum_erase _ _ (mem_univ i),update_self]
    exact congrArg (t + ·) (sum_congr rfl fun j hj => update_of_ne (mem_erase.mp hj).1 _ _)
  rw [L] at a b
  exact ⟨by linarith,by linarith⟩
noncomputable abbrev SimplexStrip := @example_10_4_strip

theorem helper_strip_counterexample :
    let f := fun t : ℝ => t-3/4
    let U := {t ∈ Set.Icc (0:ℝ) 1 | φ (1/2) t * f t ≠ f t}
    Continuous f ∧ (5/8:ℝ) ∈ U ∧ (7/8:ℝ) ∈ U ∧ (3/4:ℝ) ∉ U ∧ ¬ Set.OrdConnected U := by
  intro f U
  have a : (5/8:ℝ) ∈ U := by norm_num [U,f,example_10_4_cutoff,max_def,min_def]
  have b : (7/8:ℝ) ∈ U := by norm_num [U,f,example_10_4_cutoff,max_def,min_def]
  have e : (3/4:ℝ) ∉ U := by norm_num [U,f]
  exact ⟨by unfold f; fun_prop,a,b,e,fun h => e (h.out a b (by norm_num))⟩
noncomputable abbrev GapInDiscrepancySet := @helper_strip_counterexample

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
