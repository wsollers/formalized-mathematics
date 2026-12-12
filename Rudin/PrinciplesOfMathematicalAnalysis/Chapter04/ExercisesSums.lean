import Rudin.PrinciplesOfMathematicalAnalysis.Chapter04.ExercisesConvex
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Algebra.Group.Pointwise

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
open Filter Topology Set
variable {X Y Z : Type*} [MetricSpace X] [MetricSpace Y] [MetricSpace Z]

open scoped Pointwise
open Real

theorem exercise_4_25_sum {V : Type*} [AddCommGroup V] (A B : Set V) (z : V) :
    z ∈ A + B ↔ ∃ x ∈ A, ∃ y ∈ B, x + y = z := Iff.rfl
abbrev MembershipInPointwiseSum := @exercise_4_25_sum

theorem exercise_4_25 {V : Type*} [NormedAddCommGroup V] {K C : Set V}
    (hk : IsCompact K) (hc : IsClosed C) : IsClosed (K + C) :=
  hc.add_left_of_isCompact hk
abbrev CompactPlusClosedIsClosed := @exercise_4_25

theorem exercise_4_25_irrational {α : ℝ} (h : Irrational α) :
    let A := range ((↑) : ℤ → ℝ)
    let B := range (fun n : ℤ => α*n)
    IsClosed A ∧ IsClosed B ∧ (A+B).Countable ∧ Dense (A+B) ∧ ¬IsClosed (A+B) := by
  intro A B
  have hc : (A+B).Countable := (countable_range ((↑) : ℤ → ℝ)).image2
    (countable_range (fun n : ℤ => α*n)) (· + ·)
  have hd : Dense (A+B) := by
    have hd' := (dense_addSubgroupClosure_pair_iff (a := α) (b := 1)).mpr (by simpa using h)
    apply hd'.mono
    intro z hz
    change z ∈ AddSubgroup.closure ({α,1} : Set ℝ) at hz
    have H : ∃ m n : ℤ, (m : ℝ) + α*n = z := by
      induction hz using AddSubgroup.closure_induction with
      | mem x hx =>
        simp only [mem_insert_iff, mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact ⟨0,1,by simp⟩
        exact ⟨1,0,by simp⟩
      | zero => exact ⟨0,0,by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨m,n,rfl⟩ := hx
        obtain ⟨p,q,rfl⟩ := hy
        exact ⟨m+p,n+q,by push_cast; ring⟩
      | neg x _ hx =>
        obtain ⟨m,n,rfl⟩ := hx
        exact ⟨-m,-n,by push_cast; ring⟩
    obtain ⟨m,n,e⟩ := H
    exact ⟨_, ⟨m,rfl⟩, _, ⟨n,rfl⟩, e⟩
  refine ⟨Int.isClosedEmbedding_coe_real.isClosed_range,
    ((isClosedMap_smul₀ α).comp Int.isClosedEmbedding_coe_real.isClosedMap).isClosed_range,
    hc, hd, fun he => ?_⟩
  rw [← he.closure_eq, hd.closure_eq] at hc
  exact not_countable (α := ℝ) (Set.countable_univ_iff.mp hc)
abbrev IrrationalLatticeSumCountableDenseAndNotClosed := @exercise_4_25_irrational

theorem exercise_4_26 [CompactSpace Y] {g : Y → Z} (hc : Continuous g)
    (hi : Function.Injective g) (f : X → Y) :
    (UniformContinuous (g ∘ f) → UniformContinuous f) ∧
    (Continuous (g ∘ f) → Continuous f) := by
  let e := Equiv.ofInjective g hi
  have he : Continuous e := hc.rangeFactorization
  have hk := (theorem_4_17 e he).1
  letI : CompactSpace (range g) := isCompact_iff_compactSpace.mp (isCompact_range hc)
  have hu := CompactSpace.uniformContinuous_of_continuous hk
  constructor
  · intro h
    have h' : UniformContinuous (e ∘ f) :=
      isUniformEmbedding_subtype_val.isUniformInducing.uniformContinuous_iff.mpr h
    simpa [Function.comp_def] using hu.comp h'
  intro h
  have h' : Continuous (e ∘ f) := h.subtype_mk (fun x => mem_range_self (f x))
  simpa [Function.comp_def] using hk.comp h'
abbrev RecoverContinuityFromComposition := @exercise_4_26

theorem exercise_4_26_failure :
    let Y := Ico 0 (2*π)
    ¬IsCompact Y ∧ CompactSpace Circle ∧
      ∃ (f : Circle → Y) (g : Y → Circle), Continuous g ∧ Function.Injective g ∧
        Continuous (g ∘ f) ∧ UniformContinuous (g ∘ f) ∧ ¬Continuous f ∧ ¬UniformContinuous f := by
  intro Y
  let g : Y → Circle := fun y => Circle.exp y
  have h := example_4_21
  have hb : Function.Bijective g := by
    constructor
    · exact fun x y he => Subtype.ext (h.2.1.injOn x.property y.property he)
    intro z
    obtain ⟨x,hx,e⟩ := h.2.1.surjOn (mem_univ z)
    exact ⟨⟨x,hx⟩, e⟩
  let e := Equiv.ofBijective g hb
  have hid : g ∘ e.symm = id := funext e.apply_symm_apply
  have hn : ¬Continuous e.symm := by
    intro hc
    apply example_4_21_inverse (fun z => (e.symm z : ℝ)) _ (continuous_subtype_val.comp hc).continuousAt
    intro x hx
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)
  exact ⟨h.2.2.1, inferInstance, e.symm, g, h.1.comp continuous_subtype_val, hb.1,
    hid.symm ▸ continuous_id, hid.symm ▸ uniformContinuous_id, hn, fun hu => hn hu.continuous⟩
abbrev NoncompactMiddleSpaceWithCompactEndpoints := @exercise_4_26_failure

end Rudin.PrinciplesOfMathematicalAnalysis.Chapter04
