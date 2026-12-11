import Kaplansky.SetTheoryAndMetricSpaces.Section5_2.Separability
import Mathlib.Data.Rat.Encodable
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

noncomputable section
namespace Kaplansky.SetTheoryAndMetricSpaces.Section5_2
open Set Filter TopologicalSpace Cardinal
open scoped Topology Cardinal
universe u

theorem exercise_6 (α : Type u) [MetricSpace α] (d : Cardinal.{u}) (hd : ℵ₀ ≤ d) :
    ((∃ S : Set α, Dense S ∧ #S ≤ d) ↔
      (∃ B : Set (Set α), IsTopologicalBasis B ∧ #B ≤ d)) ∧
    ((∃ B : Set (Set α), IsTopologicalBasis B ∧ #B ≤ d) ↔
      (∀ U : Set (Set α), (∀ A ∈ U, IsOpen A) → ⋃₀ U = Set.univ →
        ∃ V ⊆ U, #V ≤ d ∧ ⋃₀ V = Set.univ)) := by
  classical
  let P := ∃ S : Set α, Dense S ∧ #S ≤ d
  let Q := ∃ B : Set (Set α), IsTopologicalBasis B ∧ #B ≤ d
  let R := ∀ U : Set (Set α), (∀ A ∈ U, IsOpen A) → ⋃₀ U = Set.univ →
    ∃ V ⊆ U, #V ≤ d ∧ ⋃₀ V = Set.univ
  have hpq : P → Q := by
    rintro ⟨S, hS, hcard⟩
    let f : S × ℚ → Set α := fun p => Metric.ball p.1.val (p.2 : ℝ)
    have he : range f = {U : Set α | ∃ x ∈ S, ∃ r : ℚ, U = Metric.ball x (r : ℝ)} := by
      ext U
      constructor
      · rintro ⟨⟨x, r⟩, rfl⟩; exact ⟨x, x.property, r, rfl⟩
      · rintro ⟨x, hx, r, rfl⟩; exact ⟨(⟨x, hx⟩, r), rfl⟩
    refine ⟨range f, he ▸ theorem_58 S hS, mk_range_le.trans ?_⟩
    rw [mk_prod]
    apply mul_le_of_le hd
    · simpa using hcard
    · apply le_trans _ hd
      simpa using (Cardinal.lift_le.{u}.mpr (mk_le_aleph0 (α := ℚ)))
  have hqr : Q → R := by
    rintro ⟨B, hB, hcard⟩ U ho hU
    let G : Set (Set α) := {A ∈ B | ∃ W ∈ U, A ⊆ W}
    have hex (A : G) : ∃ W ∈ U, A.val ⊆ W := A.property.2
    choose f hf hsub using hex
    refine ⟨range f, range_subset_iff.mpr hf, mk_range_le.trans ((mk_le_mk_of_subset (sep_subset _ _)).trans hcard), ?_⟩
    apply eq_univ_of_forall
    intro x
    obtain ⟨W, hWU, hxW⟩ := show x ∈ ⋃₀ U by rw [hU]; trivial
    obtain ⟨A, hAB, hxA, hAW⟩ := hB.exists_subset_of_mem_open hxW (ho W hWU)
    let g : G := ⟨A, hAB, W, hWU, hAW⟩
    exact mem_sUnion.mpr ⟨f g, mem_range_self g, hsub g hxA⟩
  have hrp : R → P := by
    intro h
    let U (n : ℕ) : Set (Set α) := range (fun x : α => Metric.ball x (1 / ((n : ℝ) + 1)))
    have hu (n : ℕ) : ∃ V ⊆ U n, #V ≤ d ∧ ⋃₀ V = Set.univ := by
      apply h (U n)
      · rintro _ ⟨x, rfl⟩; exact Metric.isOpen_ball
      · apply eq_univ_of_forall
        intro x
        exact mem_sUnion.mpr ⟨_, mem_range_self x, Metric.mem_ball_self (by positivity)⟩
    choose V hVU hVcard hVcover using hu
    have hex (n : ℕ) (A : V n) : ∃ x : α, Metric.ball x (1 / ((n : ℝ) + 1)) = A.val := hVU n A.property
    choose center hcenter using hex
    let S (n : ℕ) : Set α := range (center n)
    have hScard (n : ℕ) : #(S n) ≤ d := mk_range_le.trans (hVcard n)
    refine ⟨⋃ n, S n, ?_, ?_⟩
    · intro x
      apply Metric.mem_closure_iff.mpr
      intro ε hε
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
      obtain ⟨A, hAV, hxA⟩ := show x ∈ ⋃₀ V N by rw [hVcover N]; trivial
      have hxball : x ∈ Metric.ball (center N ⟨A, hAV⟩) (1 / ((N : ℝ) + 1)) := by
        rwa [hcenter]
      exact ⟨center N ⟨A, hAV⟩, mem_iUnion.mpr ⟨N, mem_range_self _⟩,
        hxball.trans (hN N le_rfl)⟩
    · have hi := mk_iUnion_le_sum_mk_lift (f := S)
      have hs : (Cardinal.sum fun n : ℕ => #(S n)) ≤ d := by
        apply (sum_le_lift_mk_mul_iSup _).trans
        apply mul_le_of_le hd
        · simpa using hd
        · exact ciSup_le hScard
      simpa using hi.trans hs
  exact ⟨⟨hpq, fun h => hrp (hqr h)⟩, ⟨hqr, fun h => hpq (hrp h)⟩⟩
abbrev DensityBaseCoverCardinalEquivalence := exercise_6

end Kaplansky.SetTheoryAndMetricSpaces.Section5_2
