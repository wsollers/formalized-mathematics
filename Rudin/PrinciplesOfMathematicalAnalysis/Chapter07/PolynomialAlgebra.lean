import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Algebras

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

open Polynomial

theorem definition_7_28_polynomials :
    FunctionAlgebra {f : C(ℝ,ℝ) | ∃ p : Polynomial ℝ, ∀ x, f x = p.eval x} := by
  refine ⟨?_,?_,?_⟩
  · rintro f ⟨p,P⟩ g ⟨q,Q⟩
    exact ⟨p+q,fun x => by simp [P,Q]⟩
  · rintro f ⟨p,P⟩ g ⟨q,Q⟩
    exact ⟨p*q,fun x => by simp [P,Q]⟩
  rintro c f ⟨p,P⟩
  exact ⟨C c*p,fun x => by simp [P]⟩
noncomputable abbrev RealPolynomialAlgebra := @definition_7_28_polynomials

theorem definition_7_30_polynomials :
    let A := {f : C(ℝ,ℝ) | ∃ p : Polynomial ℝ, ∀ x, f x = p.eval x}
    SeparatesPoints A ∧ VanishesNowhere A := by
  intro A
  exact ⟨fun x y h => ⟨ContinuousMap.id ℝ,⟨Polynomial.X,fun z => by simp⟩,h⟩,
    fun x => ⟨1,⟨1,fun z => by simp⟩,by simp⟩⟩
noncomputable abbrev PolynomialSeparationAndNonvanishing := @definition_7_30_polynomials

theorem definition_7_28_closure [TopologicalSpace X] {A : Set (BoundedContinuousFunction X ℂ)}
    (f : BoundedContinuousFunction X ℂ) :
    f ∈ closure A ↔ ∃ u : ℕ → BoundedContinuousFunction X ℂ, (∀ n, u n ∈ A) ∧
      TendstoUniformly (fun n => u n) f atTop := by
  simp only [mem_closure_iff_seq_limit,BoundedContinuousFunction.tendsto_iff_tendstoUniformly]
noncomputable abbrev UniformClosureBySequences := @definition_7_28_closure

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
