import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.Components
import Lebl.TastyBitsOfSeveralComplexVariables.AppendixB.Examples

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Chapter01 Set Filter Metric
open scoped Topology

namespace OmittedValues

def denom (z : ℂ) := z * (z-1)

def surface := {z : Space 3 | z 2 * denom (z 0) = 1}

def point : Space 3 := ![-1,0,1/2]

lemma member : point ∈ surface := by
  change (1/2:ℂ) * denom (-1) = 1
  norm_num [denom]

lemma analytic : Subvariety univ surface := by
  have d : Differentiable ℂ (fun z : Space 3 => z 2 * denom (z 0) - 1) := by
    unfold denom; fun_prop
  exact single_eqn isOpen_univ (subset_univ _) _ d.differentiableOn
    (fun _ _ => sub_eq_zero.symm)

def chart (z : Space 2) : Space 3 := ![z 0,z 1,(denom (z 0))⁻¹]

def free : Fin 2 ↪ Fin 3 := ⟨Fin.castSucc,Fin.castSucc_injective _⟩

lemma graph : GraphAt surface point 2 := by
  have nonzero : denom (axes free point 0) ≠ 0 := by
    change denom (-1) ≠ 0
    norm_num [denom]
  have diff : Differentiable ℂ (fun z : Space 2 => denom (z 0)) := by
    unfold denom; fun_prop
  refine ⟨member,free,chart,?_,?_⟩
  · filter_upwards [diff.continuous.continuousAt.eventually_ne nonzero] with z h
    refine ⟨differentiableAt_pi.mpr ?_,inv_mul_cancel₀ h,?_⟩
    · intro i
      fin_cases i
      · exact (differentiable_apply (0:Fin 2)) z
      · exact (differentiable_apply (1:Fin 2)) z
      · exact (diff z).inv h
    funext i; fin_cases i <;> rfl
  exact .of_forall fun z h => by
    have eq : z 2 * denom (z 0) = 1 := h
    funext i
    fin_cases i
    · rfl
    · rfl
    exact (eq_inv_of_mul_eq_one_left eq).symm

def reachable (Y : Set (Space 3)) :=
  ∀ q ∈ Y, ∃ f : ℂ → Space 3, DifferentiableOn ℂ f (ball 0 1) ∧
    MapsTo f (ball 0 1) Y ∧ f 0 = point ∧ f (1/2) = q


lemma obstruct {Y : Set (Space 3)} (e : Y =ᶠ[𝓝 point] surface) (reach : reachable Y) :
    False := by
  have center : point ∈ Y := Eq.mpr e.self_of_nhds member
  let π := fun z : Space 3 => (fun _ : Fin 1 => z 0)
  have dp : Differentiable ℂ π := by unfold π; fun_prop
  obtain ⟨M,h⟩ := AppendixB.Picard.halfBound
  have bounded : Bornology.IsBounded (π '' Y) := by
    apply (isBounded_iff_subset_closedBall 0).mpr
    refine ⟨M,?_⟩
    rintro _ ⟨z,i,rfl⟩
    obtain ⟨f,d,m,a,b⟩ := reach z i
    have zero : (0:ℂ) ∈ ball 0 1 := mem_ball_self one_pos
    have lim : Tendsto f (𝓝 0) (𝓝 point) := by
      simpa [a] using (d.differentiableAt (isOpen_ball.mem_nhds zero)).continuousAt.tendsto
    obtain ⟨V,s,o,k⟩ := _root_.mem_nhds_iff.mp ((isOpen_ball.eventually_mem zero).and
      (lim.eventually e))
    have all := exercise_6_5_5 ⟨isOpen_ball,isConnected_ball one_pos⟩ d
      (mapsTo_univ _ _) analytic o ⟨0,k⟩ (fun _ j => (s j).1)
        (fun _ j => Eq.mp (s j).2 (m (s j).1))
    have avoid (t) (j : t ∈ ball (0:ℂ) 1) : f t 0 ≠ 0 ∧ f t 0 ≠ 1 := by
      have eq : f t 2 * denom (f t 0) = 1 := all j
      constructor <;> intro l <;> simp [denom,l] at eq
    have val := h (fun t => f t 0) (differentiableOn_pi.mp d 0)
      (fun t j => (avoid t j).1) (fun t j => (avoid t j).2) (by rw [a]; rfl)
    rw [b] at val
    rw [mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans val)).mpr fun _ => val
  have all : π '' Y = {π point} := by
    refine exercise_6_7_8_bounded (mem_image_of_mem π center) bounded ?_
    rintro _ ⟨z,i,rfl⟩
    obtain ⟨f,d,m,a,b⟩ := reach z i
    exact ⟨π ∘ f,dp.comp_differentiableOn d,fun _ j => mem_image_of_mem π (m j),
      congrArg π a,congrArg π b⟩
  -- Use the explicit graph coordinates to vary the omitted-value coordinate.
  have atPoint : chart (axes free point) = point := by
    funext j; fin_cases j
    · rfl
    · rfl
    change (denom (-1))⁻¹ = 1/2
    norm_num [denom]
  let line := fun t : ℂ => axes free point + t • (![1,0] : Space 2)
  have l : Tendsto line (𝓝 0) (𝓝 (axes free point)) := by
    have c : Continuous line := by unfold line; fun_prop
    simpa only [show line 0 = axes free point by unfold line; rw [zero_smul,add_zero]] using c.tendsto 0
  have den : ∀ᶠ t in 𝓝 (axes free point), denom (t 0) ≠ 0 := by
    have c : Continuous (fun z : Space 2 => denom (z 0)) := by unfold denom; fun_prop
    exact c.continuousAt.eventually_ne (show denom (-1) ≠ 0 by norm_num [denom])
  have cont : ContinuousAt chart (axes free point) := by
    apply continuousAt_pi.mpr
    intro j
    fin_cases j
    · exact (continuous_apply (0:Fin 2)).continuousAt
    · exact (continuous_apply (1:Fin 2)).continuousAt
    · have c : Continuous (fun z : Space 2 => denom (z 0)) := by unfold denom; fun_prop
      exact c.continuousAt.inv₀ den.self_of_nhds
  have lim : Tendsto chart (𝓝 (axes free point)) (𝓝 point) := by simpa [atPoint] using cont.tendsto
  obtain ⟨t,ne,nz,eq⟩ := (eventually_mem_nhdsWithin.and
    ((l.eventually (den.and (lim.eventually e))).filter_mono (nhdsWithin_le_nhds
      (s := {(0:ℂ)}ᶜ)))).exists
  have mem : chart (line t) ∈ Y := Eq.mpr eq (inv_mul_cancel₀ nz)
  have hq := mem_image_of_mem π mem
  rw [all,mem_singleton_iff] at hq
  have bad : (-1:ℂ) + t * 1 = -1 := congrFun hq 0
  exact ne (by simpa using bad)

end OmittedValues

open OmittedValues in
theorem exercise_6_7_8_counterexample :
    Subvariety univ surface ∧ LocalDimension surface point 2 ∧
    ¬ definition_6_7_1 surface point ∧
    ∀ Y, Y =ᶠ[𝓝 point] surface → ¬ reachable Y :=
  ⟨analytic,p186_l28 graph,regular_irreducible (analytic.2.2 _ (mem_univ _)) ⟨2,graph⟩,
    fun _ h => obstruct h⟩
abbrev FixedParameterInterpolationObstruction := exercise_6_7_8_counterexample


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
