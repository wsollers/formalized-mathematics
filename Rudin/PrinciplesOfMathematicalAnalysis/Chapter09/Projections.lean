import Rudin.PrinciplesOfMathematicalAnalysis.Chapter09.Dimension
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Dual.Lemmas

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
open Filter Topology Set
noncomputable section

open Module
variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

def definition_9_30 (A : X →ₗ[ℝ] Y) := finrank ℝ (LinearMap.range A)
noncomputable abbrev KernelAndRank := @definition_9_30

theorem definition_9_30_full [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] X) :
    Function.Bijective A ↔ definition_9_30 A = finrank ℝ X := by
  constructor
  · intro h
    exact LinearMap.finrank_range_of_inj h.1
  intro h
  have q := LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq h)
  exact ⟨LinearMap.injective_iff_surjective.mpr q, q⟩
noncomputable abbrev FullRankOperator := @definition_9_30_full

theorem definition_9_30_zero [FiniteDimensional ℝ X] (A : X →ₗ[ℝ] Y)
    (h : definition_9_30 A = 0) : A = 0 ∧ LinearMap.ker A = ⊤ := by
  have q : LinearMap.range A = ⊥ := Submodule.finrank_eq_zero.mp h
  have e : A = 0 := by
    ext x
    have m : A x ∈ LinearMap.range A := ⟨_, rfl⟩
    rwa [q, Submodule.mem_bot] at m
  simp [e]
noncomputable abbrev RankZeroOperator := @definition_9_30_zero

theorem projection_9_31 (P : X →ₗ[ℝ] X) :
    P.comp P = P ↔ ∀ x ∈ LinearMap.range P, P x = x := by
  constructor
  · rintro h _ ⟨x,rfl⟩
    exact DFunLike.congr_fun h x
  exact fun h => LinearMap.ext fun x => h _ ⟨x,rfl⟩
noncomputable abbrev ProjectionCriterion := @projection_9_31

theorem projection_9_31_split (P : X →ₗ[ℝ] X) (h : P.comp P = P) (x : X) :
    ∃! z : X × X, z.1 ∈ LinearMap.range P ∧ z.2 ∈ LinearMap.ker P ∧ z.1 + z.2 = x := by
  have p : P (P x) = P x := DFunLike.congr_fun h x
  refine ⟨(P x, x - P x), ⟨⟨x,rfl⟩, by simp [p], by simp⟩, ?_⟩
  rintro ⟨u,v⟩ ⟨a,b,c⟩
  change u + v = x at c
  have d : P v = 0 := b
  have e : u = P x := by rw [← c, map_add, (projection_9_31 P).mp h _ a, d, add_zero]
  exact Prod.ext e (show v = x - P x by rw [← e, ← c, add_sub_cancel_left])
noncomputable abbrev ProjectionSplitting := @projection_9_31_split

theorem projection_9_31_exists (V : Submodule ℝ X) :
    ∃ P : X →ₗ[ℝ] X, P.comp P = P ∧ LinearMap.range P = V := by
  obtain ⟨W,h⟩ := V.exists_isCompl
  refine ⟨V.projection W h, (projection_9_31 _).mpr ?_, Submodule.range_projection h⟩
  rw [Submodule.range_projection h]
  exact fun _ hx => Submodule.projection_apply_of_mem_left h hx
noncomputable abbrev PrescribedRange := @projection_9_31_exists

theorem projection_9_31_infinite (V : Submodule ℝ X) (b : V ≠ ⊥) (t : V ≠ ⊤) :
    Set.Infinite {P : X →ₗ[ℝ] X | P.comp P = P ∧ LinearMap.range P = V} := by
  obtain ⟨P,i,r⟩ := projection_9_31_exists V
  obtain ⟨v,hv,n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot b
  obtain ⟨x,hx⟩ : ∃ x, x ∉ V := by
    by_contra! H
    exact t (top_unique fun x _ => H x)
  have a : x - P x ≠ 0 := sub_ne_zero.mpr fun e => hx (by rw [e, ← r]; exact ⟨x,rfl⟩)
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℝ a
  let Q := fun c : ℝ => P + (l.comp (LinearMap.id - P)).smulRight (c • v)
  have E (c : ℝ) (y : X) : Q c y = P y + l (y - P y) • c • v := rfl
  have G (c : ℝ) (y : X) (hy : y ∈ V) : Q c y = y := by
    have e := (projection_9_31 P).mp i y (r.symm ▸ hy)
    simp [E, e]
  have H : Function.Injective Q := by
    intro c d e
    have eq : Q c x = Q d x := DFunLike.congr_fun e x
    simp only [E, hl, one_smul, add_right_inj] at eq
    exact (smul_left_injective ℝ n) eq
  apply (Set.infinite_range_of_injective H).mono
  rintro _ ⟨c,rfl⟩
  have R : LinearMap.range (Q c) = V := by
    ext y
    constructor
    · rintro ⟨z,rfl⟩
      rw [E]
      exact V.add_mem (by rw [← r]; exact ⟨z,rfl⟩) (V.smul_mem _ (V.smul_mem _ hv))
    exact fun hy => ⟨y,G c y hy⟩
  exact ⟨(projection_9_31 _).mpr (R.symm ▸ G c), R⟩
noncomputable abbrev InfinitelyManyProjections := @projection_9_31_infinite

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter09
