import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.RankGraph
import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.RankFiber
import Mathlib.LinearAlgebra.Determinant

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X →L[ℝ] Y} {P : Y →L[ℝ] Y}

theorem theorem_9_32 (hs : IsOpen s) (ha : a ∈ s) (C : ContDiffOn ℝ 1 f s)
    (D : HasFDerivAt f A a)
    (r : ∀ x ∈ s, finrank ℝ (LinearMap.range (fderiv ℝ f x).toLinearMap) =
      finrank ℝ (LinearMap.range A.toLinearMap))
    (pr : LinearMap.range P.toLinearMap = LinearMap.range A.toLinearMap)
    (pp : ∀ y, P (P y) = P y) :
    ∃ (U V : Set X) (G H : X → X) (φ : Y → Y),
      IsOpen U ∧ a ∈ U ∧ U ⊆ s ∧ IsOpen V ∧
      MapsTo G U V ∧ MapsTo H V U ∧ LeftInvOn H G U ∧ RightInvOn H G V ∧
      ContDiffOn ℝ 1 H V ∧ ContDiffOn ℝ 1 G U ∧
      IsOpen (A.toLinearMap.rangeRestrict '' V) ∧ ContDiffOn ℝ 1 φ (A '' V) ∧
      (∀ y ∈ A '' V, P (φ y) = 0) ∧ ∀ x ∈ V, f (H x) = A x + φ (A x) := by
  haveI := FiniteDimensional.complete ℝ X
  have p (x : X) : P (A x) = A x := by
    have m : A x ∈ LinearMap.range P.toLinearMap := by rw [pr]; exact ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := m
    rw [← hy]
    exact pp y
  obtain ⟨S,h⟩ := theorem_9_32_section pr
  let G := helper_rank_change A S f
  obtain ⟨d,e⟩ := theorem_9_32_change D h p
  have c : ContDiffOn ℝ 1 G s := by
    unfold G helper_rank_change
    fun_prop
  obtain ⟨U,V,H,o,u,t,w,b,m,n,l,k,L,_⟩ := theorem_9_24 hs ha c d
  obtain ⟨ρ,pos,sub⟩ := Metric.isOpen_iff.mp w (G a) b
  let B := Metric.ball (G a) ρ
  have N : MapsTo H B s := fun _ hx => t (n (sub hx))
  have E (x) (hx : x ∈ B) : P (f (H x)) = A x := by
    rw [← e, show helper_rank_change A S f (H x) = x from k (sub hx)]
  have J : ContDiffOn ℝ 1 H B := L.mono sub
  have Q {x y : X} := theorem_9_32_fiber (x := x) (y := y) Metric.isOpen_ball (convex_ball (G a) ρ)
    (fun x hx => ((J.contDiffAt (Metric.isOpen_ball.mem_nhds hx)).differentiableAt one_ne_zero))
    (fun x hx => (C.contDiffAt (hs.mem_nhds (N hx))).differentiableAt one_ne_zero)
    (fun x hx => r _ (N hx)) E
  obtain ⟨W,φ,O,M,T,F,Z,Y'⟩ := theorem_9_32_graph Metric.isOpen_ball
    (Metric.mem_ball_self pos) (C.comp J N) E p h (fun _ hx _ hy eq => Q hx hy eq)
  let R := U ∩ G ⁻¹' W
  have Rsub : R ⊆ s := inter_subset_left.trans t
  refine ⟨R,W,G,H,φ,(c.mono t).continuousOn.isOpen_inter_preimage o O,
    ⟨u,M⟩,Rsub,O,fun _ hx => hx.2,?_,fun _ hx => l hx.1,fun _ hx => k (sub (T hx)),
    J.mono T, c.mono Rsub, ?_, F, Z, Y'⟩
  · intro x hx
    exact ⟨n (sub (T hx)), show G (H x) ∈ W by rwa [k (sub (T hx))]⟩
  · let R' := A.toLinearMap.rangeRestrict.toContinuousLinearMap
    have sur : Function.Surjective R' := LinearMap.range_eq_top.mp A.toLinearMap.range_rangeRestrict
    exact R'.isOpenMap sur W O
noncomputable abbrev ConstantRank := @theorem_9_32

theorem determinant_intro (B : X →ₗ[ℝ] X) : IsUnit B ↔ B.det ≠ 0 := by
  rw [LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
noncomputable abbrev DeterminantCriterion := @determinant_intro

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
