import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.Polynomials
import Mathlib.Topology.Algebra.NonUnitalAlgebra
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable {𝕜 : Type*} [RCLike 𝕜] [TopologicalSpace X]

def definition_7_28 (A : Set C(X,𝕜)) :=
  (∀ f ∈ A, ∀ g ∈ A, f+g ∈ A) ∧ (∀ f ∈ A, ∀ g ∈ A, f*g ∈ A) ∧
  ∀ c : 𝕜, ∀ f ∈ A, c • f ∈ A
noncomputable abbrev FunctionAlgebra := @definition_7_28

theorem definition_7_28_nonempty (A : Set C(X,𝕜)) (N : A.Nonempty) (H : FunctionAlgebra A) :
    ∃ S : NonUnitalSubalgebra 𝕜 C(X,𝕜), (S : Set C(X,𝕜)) = A := by
  obtain ⟨f,hf⟩ := N
  have Z : (0 : C(X,𝕜)) ∈ A := by
    rw [← zero_smul 𝕜 f]
    exact H.2.2 _ _ hf
  exact ⟨{
    carrier := A
    zero_mem' := Z
    add_mem' := fun h k => H.1 _ h _ k
    mul_mem' := fun h k => H.2.1 _ h _ k
    smul_mem' := fun c _ h => H.2.2 c _ h },rfl⟩
noncomputable abbrev NonemptyAlgebraAsNonunitalSubalgebra := @definition_7_28_nonempty

theorem theorem_7_29 {R : Type*} [NormedRing R] [NormedSpace 𝕜 R]
    [IsScalarTower 𝕜 R R] [SMulCommClass 𝕜 R R]
    (A : NonUnitalSubalgebra 𝕜 R) :
    IsClosed (closure (A : Set R)) ∧
    (∀ f ∈ closure (A : Set R), ∀ g ∈ closure (A : Set R),
      f+g ∈ closure (A : Set R) ∧ f*g ∈ closure (A : Set R)) ∧
    (∀ c : 𝕜, ∀ f ∈ closure (A : Set R), c • f ∈ closure (A : Set R)) ∧
    ∀ f : R, f ∈ closure (A : Set R) ↔ ∃ u : ℕ → R, (∀ n, u n ∈ A) ∧ Tendsto u atTop (𝓝 f) :=
  ⟨isClosed_closure,fun _ h _ k =>
    ⟨A.topologicalClosure.add_mem h k,A.topologicalClosure.mul_mem h k⟩,
    fun c _ h => A.topologicalClosure.smul_mem c h,fun _ => mem_closure_iff_seq_limit⟩
noncomputable abbrev ClosedAlgebra := @theorem_7_29

def definition_7_30 (A : Set C(X,𝕜)) := ∀ x y : X, x ≠ y → ∃ f ∈ A, f x ≠ f y
noncomputable abbrev SeparatesPoints := @definition_7_30

def definition_7_30_nonvanishing (A : Set C(X,𝕜)) := ∀ x : X, ∃ f ∈ A, f x ≠ 0
noncomputable abbrev VanishesNowhere := @definition_7_30_nonvanishing

theorem definition_7_30_even (A : Set C(ℝ,ℝ)) (H : ∀ f ∈ A, ∀ x, f (-x) = f x) :
    ¬SeparatesPoints A := by
  intro S
  obtain ⟨f,h,k⟩ := S (-1) 1 (by norm_num)
  exact k (H f h 1)
noncomputable abbrev EvenFunctionsFailSeparation := @definition_7_30_even

theorem theorem_7_31 (A : NonUnitalSubalgebra 𝕜 C(X,𝕜)) (S : SeparatesPoints (A : Set C(X,𝕜)))
    (V : VanishesNowhere (A : Set C(X,𝕜))) {x y : X} (h : x ≠ y) (a b : 𝕜) :
    ∃ f ∈ A, f x = a ∧ f y = b := by
  obtain ⟨g,hg,E⟩ := S x y h
  obtain ⟨p,hp,P⟩ := V x
  obtain ⟨q,hq,Q⟩ := V y
  let u := g*p - g y • p
  let v := g*q - g x • q
  have U : u ∈ A := A.sub_mem (A.mul_mem hg hp) (A.smul_mem _ hp)
  have W : v ∈ A := A.sub_mem (A.mul_mem hg hq) (A.smul_mem _ hq)
  have i : u x ≠ 0 := by simpa [u,sub_mul] using mul_ne_zero (sub_ne_zero.mpr E) P
  have j : v y ≠ 0 := by simpa [v,sub_mul] using mul_ne_zero (sub_ne_zero.mpr E.symm) Q
  refine ⟨(a/u x) • u + (b/v y) • v,A.add_mem (A.smul_mem _ U) (A.smul_mem _ W),?_⟩
  have e : u y = 0 := by simp [u]
  have d : v x = 0 := by simp [v]
  simp [e,d,i,j]
noncomputable abbrev TwoPointInterpolation := @theorem_7_31

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
