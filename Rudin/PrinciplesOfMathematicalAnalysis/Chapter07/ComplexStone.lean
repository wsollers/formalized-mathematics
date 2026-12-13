import Rudin.PrinciplesOfMathematicalAnalysis.Chapter07.RealStone

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
open Filter Topology Set
noncomputable section
variable {X Y : Type*} {s : Set X} {a b x : ℝ}

variable [TopologicalSpace X] [CompactSpace X]
  (A : NonUnitalSubalgebra ℂ C(X,ℂ))

def self_adjoint := ∀ f ∈ A, star f ∈ A
noncomputable abbrev SelfAdjointAlgebra := @self_adjoint

theorem theorem_7_33 (S : SeparatesPoints (A : Set C(X,ℂ)))
    (V : VanishesNowhere (A : Set C(X,ℂ))) (J : SelfAdjointAlgebra A) :
    ∀ f : C(X,ℂ), f ∈ A.topologicalClosure := by
  let L : C(X,ℝ) →L[ℝ] C(X,ℂ) := Complex.ofRealCLM.compLeftContinuous ℝ X
  let B : NonUnitalSubalgebra ℝ C(X,ℝ) := {
    carrier := {g | L g ∈ A}
    zero_mem' := by change L 0 ∈ A; rw [map_zero]; exact A.zero_mem
    add_mem' := by
      intro f g h k
      change L (f+g) ∈ A
      rw [map_add]
      exact A.add_mem h k
    mul_mem' := by
      intro f g h k
      change L (f*g) ∈ A
      rw [show L (f*g) = L f*L g by
        ext x : 1
        change ((f x*g x : ℝ) : ℂ) = (f x:ℂ)*g x
        rw [Complex.ofReal_mul]]
      exact A.mul_mem h k
    smul_mem' := by
      intro c f h
      change L (c • f) ∈ A
      rw [show L (c • f) = (c:ℂ) • L f by
        ext x : 1
        change ((c*f x : ℝ) : ℂ) = (c:ℂ)*f x
        rw [Complex.ofReal_mul]]
      exact A.smul_mem _ h }
  let R := fun f : C(X,ℂ) => (⟨fun x => (f x).re,Complex.continuous_re.comp f.continuous⟩ : C(X,ℝ))
  have K (f : C(X,ℂ)) (h : f ∈ A) : R f ∈ B := by
    change L (R f) ∈ A
    rw [show L (R f) = (2:ℂ)⁻¹ • (f+star f) by
      ext x : 1
      change ((f x).re : ℂ) = 2⁻¹*(f x+star (f x))
      rw [Complex.re_eq_add_conj,div_eq_inv_mul]; rfl]
    exact A.smul_mem _ (A.add_mem h (J _ h))
  have P : SeparatesPoints (B : Set C(X,ℝ)) := by
    intro x y e
    obtain ⟨f,h,i,j⟩ := theorem_7_31 A S V e 1 0
    exact ⟨R f,K f h,by simp [R,i,j]⟩
  have Q : VanishesNowhere (B : Set C(X,ℝ)) := by
    intro x
    obtain ⟨g,h,k⟩ := V x
    exact ⟨_,K _ (A.smul_mem (g x)⁻¹ h),by change ((g x)⁻¹ * g x).re ≠ 0; rw [inv_mul_cancel₀ k]; simp⟩
  have M (g : C(X,ℝ)) : L g ∈ A.topologicalClosure := by
    have U := theorem_7_32 B P Q g
    exact (closure_minimal (show (B : Set C(X,ℝ)) ⊆ L ⁻¹' (A.topologicalClosure : Set C(X,ℂ))
      from fun _ h => A.le_topologicalClosure h) (A.isClosed_topologicalClosure.preimage L.continuous)) U
  intro f
  let I : C(X,ℝ) := ⟨fun x => (f x).im,Complex.continuous_im.comp f.continuous⟩
  have E : f = L (R f) + Complex.I • L I := by
    ext x : 1
    change f x = ((f x).re:ℂ)+Complex.I*(f x).im
    rw [mul_comm,Complex.re_add_im]
  rw [E]
  exact A.topologicalClosure.add_mem (M _) (A.topologicalClosure.smul_mem _ (M _))
noncomputable abbrev ComplexStoneWeierstrass := @theorem_7_33

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter07
