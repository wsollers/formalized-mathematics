import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripWeights
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.StripProfile

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter Topology
local notation "P" => (Fin 2 → ℝ)
local notation "e" i:max => (Pi.single (i : Fin 2) (1:ℝ))
local notation "D" => (fun (i : Fin 2) (f : P → ℝ) (x : P) =>
  fderiv ℝ f x (Pi.single i 1))
local notation "avg" => helper_strip_mean
local notation "den" => helper_strip_density
local notation "step" => helper_strip_transition
local notation "con" => helper_strip_constraint
variable {O : Set P} {ρ σ f g : P → ℝ} {B t ε : ℝ}

local notation "dir" => (fun (s : ℝ) => ((ContinuousLinearMap.proj 0 : P →L[ℝ] ℝ) +
  s • (ContinuousLinearMap.proj 1 : P →L[ℝ] ℝ)))

theorem helper_strip_cutoff {S : Set P} (k : IsCompact S) (o : IsOpen O) (h : S ⊆ O) :
    ∃ χ : P → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      (∀ x, χ x ∈ Icc (0:ℝ) 1) ∧ ∀ x ∈ S, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨L,c,j,l⟩ := exists_compact_between k o h
  obtain ⟨u,s,d,a⟩ := (isOpen_interior (s := L)).exists_contDiff_support_eq (n := 2)
  have ex : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, r ≤ u x := by
    rcases S.eq_empty_or_nonempty with rfl|ne
    · exact ⟨1,one_pos,by simp⟩
    obtain ⟨z,hz,hmin⟩ := k.exists_isMinOn ne d.continuous.continuousOn
    have m : z ∈ Function.support u := s.symm ▸ j hz
    exact ⟨u z,lt_of_le_of_ne (a (mem_range_self z)).1 (Ne.symm m),fun _ hx => hmin hx⟩
  obtain ⟨r,hr,hr'⟩ := ex
  let b : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let χ := fun x => 1 - b (u x)
  have sub : tsupport χ ⊆ L := by
    apply closure_minimal _ c.isClosed
    intro x hx
    apply interior_subset
    rw [← s]
    intro he
    exact hx (by simp [χ,show u x = 0 from he,
      b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)])
  refine ⟨χ,contDiff_const.sub (b.contDiff.comp d),c.of_isClosed_subset isClosed_closure sub,
    sub.trans l,fun x => ⟨sub_nonneg.mpr b.le_one,sub_le_self _ b.nonneg⟩,?_⟩
  intro x hx
  have lt : r/2 < u x := by linarith [hr' x hx]
  filter_upwards [d.continuous.continuousAt.eventually (lt_mem_nhds lt)] with y hy
  have z : b.rOut ≤ dist (u y) 0 := by
    rw [Real.dist_eq,sub_zero]
    exact (show r/2 ≤ u y from le_of_lt hy).trans (le_abs_self _)
  simp [χ,b.zero_of_le_dist z]
noncomputable abbrev CutoffNearCompactSet := @helper_strip_cutoff

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
