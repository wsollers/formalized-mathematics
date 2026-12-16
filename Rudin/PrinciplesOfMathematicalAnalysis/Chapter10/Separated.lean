import Rudin.PrinciplesOfMathematicalAnalysis.Chapter10.Cells
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.RealStone

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
open Filter Topology Set
noncomputable section

open MeasureTheory Function
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {a b x : R n} {f g : (R n) → ℝ}

open Chapter07 Submodule

def theorem_10_2_separated (a b : R n) (h : Fin n → C(ℝ,ℝ)) : C(Icc a b,ℝ) where
  toFun x := ∏ i, h i (x.val i)
  continuous_toFun := continuous_finsetProd _ fun i _ =>
    (h i).continuous.comp ((continuous_apply i).comp continuous_subtype_val)
noncomputable abbrev SeparatedProduct := @theorem_10_2_separated
local notation "T" => theorem_10_2_separated

def theorem_10_2_span (a b : R n) := span ℝ (Set.range (T a b))
noncomputable abbrev SeparatedSums := @theorem_10_2_span
local notation "A" => theorem_10_2_span

theorem theorem_10_2_algebra (a b : R n) :
    definition_7_28 (A a b : Set C(Icc a b,ℝ)) ∧
    definition_7_30 (A a b : Set C(Icc a b,ℝ)) ∧
    definition_7_30_nonvanishing (A a b : Set C(Icc a b,ℝ)) := by
  refine ⟨⟨fun _ u _ v => (A a b).add_mem u v,?_,fun c _ u => (A a b).smul_mem c u⟩,?_,?_⟩
  · intro f hf g hg
    refine Submodule.span_induction₂ (p := fun f g _ _ => f*g ∈ A a b)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ hf hg
    · rintro _ _ ⟨h,rfl⟩ ⟨k,rfl⟩
      apply subset_span
      exact ⟨fun i => h i * k i, by ext; simp [theorem_10_2_separated,Finset.prod_mul_distrib]⟩
    · intro y _; simp
    · intro x _; simp
    · intro x y z _ _ _ u v; rw [add_mul]; exact add_mem u v
    · intro x y z _ _ _ u v; rw [mul_add]; exact add_mem u v
    · intro r x y _ _ u; rw [smul_mul_assoc]; exact (A a b).smul_mem _ u
    intro r x y _ _ u; rw [mul_smul_comm]; exact (A a b).smul_mem _ u
  · intro x y e
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h => e (Subtype.ext h) : x.val ≠ y.val)
    let h := fun j : Fin n => if j = i then ContinuousMap.id ℝ else (1:C(ℝ,ℝ))
    have E (z : Icc a b) : T a b h z = z.val i := by
      change (∏ j, h j (z.val j)) = _
      rw [Finset.prod_eq_single i]
      · simp [h]
      · intro j _ hj; simp [h,hj]
      simp
    exact ⟨_,subset_span (Set.mem_range_self h),by rwa [E,E]⟩
  intro x
  exact ⟨T a b 1,subset_span (Set.mem_range_self _),by simp [theorem_10_2_separated]⟩
noncomputable abbrev SeparatedAlgebra := @theorem_10_2_algebra

theorem theorem_10_2_approximation (a b : R n) (f : C(Icc a b,ℝ)) {ε V : ℝ}
    (he : 0 < ε) (hV : 0 < V) :
    ∃ g ∈ A a b, ‖f-g‖ < ε/V := by
  obtain ⟨H,S,N⟩ := theorem_10_2_algebra a b
  obtain ⟨U,hU⟩ := definition_7_28_nonempty _ ⟨0,(A a b).zero_mem⟩ H
  rw [← hU] at S N
  have C := theorem_7_32 U S N f
  change f ∈ closure (U : Set C(Icc a b,ℝ)) at C
  rw [hU] at C
  obtain ⟨g,hg,e⟩ := Metric.mem_closure_iff.mp C _ (div_pos he hV)
  exact ⟨g,hg,by rwa [← dist_eq_norm]⟩
noncomputable abbrev SeparatedApproximation := @theorem_10_2_approximation

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter10
