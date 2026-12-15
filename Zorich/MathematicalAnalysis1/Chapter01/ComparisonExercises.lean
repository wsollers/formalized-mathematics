import Zorich.MathematicalAnalysis1.Chapter01.Cardinals
import Mathlib.Data.PNat.Basic

/-! §1.4.4, Exercise 1. The displaced layers start with the zeroth iterate. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

noncomputable section

open Set Function

variable {X Y : Type*}

private abbrev ClosedUnit := Icc (0 : ℝ) 1
private abbrev OpenUnit := Ioo (0 : ℝ) 1

private def squeezeUnit (x : ClosedUnit) : ClosedUnit :=
  ⟨(x.val+1)/3,by constructor <;> linarith [x.property.1,x.property.2]⟩

private theorem squeezeInj : Injective squeezeUnit := by
  intro x y e
  have h : (x.val+1)/3 = (y.val+1)/3 := congrArg Subtype.val e
  exact Subtype.ext (by linarith)

private theorem squeezeInterior (x : ClosedUnit) : (squeezeUnit x).val ∈ OpenUnit := by
  change 0 < (x.val+1)/3 ∧ (x.val+1)/3 < 1
  constructor <;> linarith [x.property.1,x.property.2]

theorem exercise_1_4_1_a_bernstein : ∃ f : ClosedUnit → OpenUnit, Bijective f := by
  let i : ClosedUnit → OpenUnit := fun x => ⟨_,squeezeInterior x⟩
  let j : OpenUnit → ClosedUnit := fun x => ⟨x.val,x.property.1.le,x.property.2.le⟩
  have hi : Injective i := fun _ _ h => squeezeInj (Subtype.ext (congrArg (fun z : OpenUnit => z.val) h))
  have hj : Injective j := fun _ _ h => Subtype.ext (congrArg (fun z : ClosedUnit => z.val) h)
  exact Embedding.schroeder_bernstein hi hj

theorem exercise_1_4_1_b_obstruction :
    BijOn Nat.succ univ (Ioi 0) ∧
    (0 : ℕ) ∉ (⋃ n : ℕ, (Nat.succ^[n+1] '' univ) \ (Nat.succ^[n+1] '' Ioi 0)) ∧
    (0 : ℕ) ∉ Ioi 0 := by
  refine ⟨⟨fun _ _ => Nat.succ_pos _,Nat.succ_injective.injOn,?_⟩,?_,(show ¬ (0:ℕ) < 0 from lt_irrefl _)⟩
  · rintro (_|n) hn
    · exact (lt_irrefl (0 : ℕ) (show 0 < 0 from hn)).elim
    · exact ⟨n,trivial,rfl⟩
  · intro h
    obtain ⟨n,⟨x,_,e⟩,_⟩ := mem_iUnion.mp h
    rw [iterate_succ_apply'] at e
    exact Nat.succ_ne_zero _ e

def layers (f : X → X) (S : Set X) :=
  ⋃ n : ℕ, (f^[n] '' univ) \ (f^[n] '' S)

open scoped Classical in
def displace (f : X → X) (S : Set X) (x : X) := if x ∈ layers f S then f x else x

private theorem inLayers {f : X → X} (hf : Injective f) (S : Set X) (x : X) :
    x ∈ layers f S ↔ ∃ n : ℕ, ∃ z ∉ S, f^[n] z = x := by
  unfold layers
  rw [mem_iUnion]
  constructor
  · rintro ⟨n,⟨z,_,rfl⟩,e⟩
    exact ⟨n,z,fun h => e ⟨z,h,rfl⟩,rfl⟩
  · rintro ⟨n,z,hz,rfl⟩
    refine ⟨n,⟨z,trivial,rfl⟩,?_⟩
    rintro ⟨w,hw,e⟩
    exact hz ((hf.iterate n e) ▸ hw)

theorem exercise_1_4_1_b_corrected (f : X → X) (S : Set X) (hf : Injective f) (hs : ∀ x, f x ∈ S) :
    Injective (displace f S) ∧ range (displace f S) = S := by
  classical
  have step {x : X} (hx : x ∈ layers f S) : f x ∈ layers f S := by
    obtain ⟨n,z,hz,rfl⟩ := (inLayers hf S _).mp hx
    exact (inLayers hf S _).mpr ⟨n+1,z,hz,iterate_succ_apply' f n z⟩
  constructor
  · intro x y e
    by_cases hx : x ∈ layers f S <;> by_cases hy : y ∈ layers f S <;>
      simp only [displace,hx,hy,if_true,if_false] at e
    · exact hf e
    · exact (hy (e ▸ step hx)).elim
    · exact (hx (e.symm ▸ step hy)).elim
    · exact e
  · ext x
    constructor
    · rintro ⟨y,rfl⟩
      unfold displace
      split_ifs with h
      · exact hs y
      · by_contra n
        exact h ((inLayers hf S _).mpr ⟨0,y,n,rfl⟩)
    · intro hx
      by_cases h : x ∈ layers f S
      · obtain ⟨n,z,hz,rfl⟩ := (inLayers hf S _).mp h
        cases n with
        | zero => exact (hz hx).elim
        | succ n =>
          have a := (inLayers hf S _).mpr ⟨n,z,hz,rfl⟩
          exact ⟨f^[n] z,by rw [displace,if_pos a,iterate_succ_apply']⟩
      · exact ⟨x,by rw [displace,if_neg h]⟩

theorem exercise_1_4_1_b_reduction (i : X → Y) (j : Y → X) (hi : Injective i) (hj : Injective j) :
    Nonempty (X ≃ Y) := by
  obtain ⟨h,e⟩ := exercise_1_4_1_b_corrected (j ∘ i) (range j) (hj.comp hi)
    (fun x => ⟨i x,rfl⟩)
  have a : Nonempty (X ≃ range j) := by
    rw [← e]
    exact ⟨Equiv.ofInjective _ h⟩
  exact a.map (fun d => d.trans (Equiv.ofInjective j hj).symm)

theorem exercise_1_4_1_a_direct :
    let S := {x : ClosedUnit | x.val ∈ OpenUnit}
    let g := displace squeezeUnit S
    ∃ d : ClosedUnit → OpenUnit, Bijective d ∧ ∀ x, (d x).val = (g x).val := by
  intro S g
  obtain ⟨hi,he⟩ := exercise_1_4_1_b_corrected squeezeUnit S squeezeInj squeezeInterior
  have maps (x : ClosedUnit) : (g x).val ∈ OpenUnit := by
    change g x ∈ S
    rw [← he]
    exact ⟨x,rfl⟩
  refine ⟨fun x => ⟨_,maps x⟩,⟨?_,?_⟩,fun _ => rfl⟩
  · intro x y h
    exact hi (Subtype.ext (congrArg (fun z : OpenUnit => z.val) h))
  · intro y
    let z : ClosedUnit := ⟨y.val,y.property.1.le,y.property.2.le⟩
    have hz : z ∈ S := y.property
    rw [← he] at hz
    obtain ⟨x,hx⟩ := hz
    exact ⟨x,Subtype.ext (congrArg (fun z : ClosedUnit => z.val) hx)⟩

abbrev UnitIntervalsByBernstein := @exercise_1_4_1_a_bernstein
abbrev PositiveLayersMissZero := @exercise_1_4_1_b_obstruction
abbrev DisplacedLayersBijection := @exercise_1_4_1_b_corrected
abbrev NestedSetReduction := @exercise_1_4_1_b_reduction
abbrev UnitIntervalsDirect := @exercise_1_4_1_a_direct

end

end Zorich.MathematicalAnalysis1.Chapter01
