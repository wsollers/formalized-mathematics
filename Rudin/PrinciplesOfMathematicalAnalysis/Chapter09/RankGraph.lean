import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.RankChange

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {s : Set X} {a : X} {f : X → Y} {A : X →L[ℝ] Y} {P : Y →L[ℝ] Y}

variable {V : Set X} {H : X → X}

theorem theorem_9_32_graph {S : Y →L[ℝ] X} {b : X} (o : IsOpen V) (m : b ∈ V)
    (C : ContDiffOn ℝ 1 (f ∘ H) V)
    (e : ∀ x ∈ V, P (f (H x)) = A x) (p : ∀ x, P (A x) = A x)
    (h : ∀ y, A (S y) = P y)
    (q : ∀ x ∈ V, ∀ y ∈ V, A x = A y → f (H y) = f (H x)) :
    ∃ W : Set X, ∃ φ : Y → Y, IsOpen W ∧ b ∈ W ∧ W ⊆ V ∧
      ContDiffOn ℝ 1 φ (A '' W) ∧ (∀ y ∈ A '' W, P (φ y) = 0) ∧
      ∀ x ∈ W, f (H x) = A x + φ (A x) := by
  let l := fun y => b + S (y - A b)
  let W := V ∩ (l ∘ A) ⁻¹' V
  let φ := fun y => f (H (l y)) - y
  have L : ContDiff ℝ 1 l := by unfold l; fun_prop
  have M : MapsTo l (A '' W) V := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have E (x : X) : A (l (A x)) = A x := by
    unfold l
    rw [map_add, h, map_sub, p, p, add_comm, sub_add_cancel]
  refine ⟨W, φ, o.inter (o.preimage (L.continuous.comp A.continuous)),
    ⟨m, by simpa [Function.comp_def,l] using m⟩, inter_subset_left,
    (C.comp L.contDiffOn M).sub contDiffOn_id, ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    unfold φ
    rw [map_sub, e (l (A x)) hx.2, E, p, sub_self]
  · intro x hx
    unfold φ
    rw [q x hx.1 (l (A x)) hx.2 (E x).symm, add_comm, sub_add_cancel]
noncomputable abbrev SmoothGraph := @theorem_9_32_graph

theorem theorem_9_32_geometry (e : ∀ x ∈ V, P (f (H x)) = A x)
    {φ : Y → Y} (q : ∀ x ∈ V, f (H x) = A x + φ (A x)) :
    BijOn P ((f ∘ H) '' V) (A '' V) ∧
    ∀ x ∈ V, ∀ y ∈ V, f (H x) = f (H y) ↔ x - y ∈ LinearMap.ker A.toLinearMap := by
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(e _ hx).symm⟩
    · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
      simp only [Function.comp_apply, e _ hx, e _ hy] at h
      simp only [Function.comp_apply, q x hx, q y hy, h]
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,e _ hx⟩
  · intro x hx y hy
    change _ ↔ A (x-y) = 0
    rw [map_sub, sub_eq_zero]
    exact ⟨fun t => by rw [← e _ hx, ← e _ hy, t], fun t => by rw [q _ hx, q _ hy, t]⟩
noncomputable abbrev GraphAndLevelSets := @theorem_9_32_geometry

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
