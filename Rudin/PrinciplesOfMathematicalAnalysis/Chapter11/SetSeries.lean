import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SetFunctions
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter03.AbsoluteConvergenceRemarks

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set Filter
variable {X : Type*} {C : Set (Set X)} {A B : Set X} {φ : Set X → EReal}

local notation "R" => definition_11_1
local notation "S" => definition_11_1_sigma
local notation "Φ" => definition_11_2
local notation "Add" => definition_11_2_add
local notation "CA" => definition_11_2_countable

open scoped Function
open Chapter03

theorem helper_series_finite {f : ℕ → EReal} {x : ℝ}
    (h : Tendsto (fun n => ∑ i ∈ Finset.range n, f i) atTop (𝓝 (x:EReal))) (j : ℕ) :
    ((f j).toReal : EReal) = f j := by
  obtain ⟨n,u,l,t⟩ := ((eventually_gt_atTop j).and (h.eventually
    (Ioo_mem_nhds (EReal.bot_lt_coe x) (EReal.coe_lt_top x)))).exists
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr u)] at l t
  obtain ⟨a,b⟩ := EReal.add_ne_bot_iff.mp l.ne'
  exact EReal.coe_toReal (((EReal.add_ne_top_iff_ne_top₂ a b).mp t.ne).1) a
noncomputable abbrev FiniteTermsOfFiniteLimit := @helper_series_finite

theorem definition_11_2_order (h : CA C φ) {s : ℕ → Set X} (a : ∀ i, s i ∈ C)
    (p : Pairwise (Disjoint on s)) (b : (⋃ i, s i) ∈ C) :
    (∀ e : Equiv.Perm ℕ, Tendsto (fun n => ∑ i ∈ Finset.range n, φ (s (e i)))
      atTop (𝓝 (φ (⋃ i, s i)))) ∧
    ∀ x : ℝ, φ (⋃ i, s i) = x → absolute_convergence (fun i => (φ (s i)).toReal) := by
  have q (e : Equiv.Perm ℕ) : Tendsto (fun n => ∑ i ∈ Finset.range n, φ (s (e i)))
      atTop (𝓝 (φ (⋃ i, s i))) := by
    have k : (⋃ i, s (e i)) = ⋃ i, s i := e.surjective.iUnion_comp s
    have u := h (fun i => s (e i)) (fun _ => a _) (fun _ _ ne => p (e.injective.ne ne)) (k.symm ▸ b)
    rwa [k] at u
  refine ⟨q,fun x hx => ?_⟩
  let f := fun i => (φ (s i)).toReal
  have l := h s a p b
  rw [hx] at l
  have r (e : Equiv.Perm ℕ) : definition_3_21 (fun i => f (e i)) x := by
    apply (helper_limit_iff _ _).mpr
    apply EReal.tendsto_coe.mp
    have k (n) : ((∑ i ∈ Finset.range n, f (e i) : ℝ) : EReal) =
        ∑ i ∈ Finset.range n, φ (s (e i)) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ,Finset.sum_range_succ,EReal.coe_add,ih]
        exact congrArg (_ + ·) (helper_series_finite l (e n))
    simp_rw [k,← hx]
    exact q e
  by_contra z
  have t : remarks_3_46_conditional f := ⟨⟨x,r (Equiv.refl _)⟩,z⟩
  obtain ⟨e,u⟩ := remarks_3_46_rearrangements_fail f t
  exact u ⟨x,r e⟩
noncomputable abbrev SetSeriesOrder := @definition_11_2_order

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
