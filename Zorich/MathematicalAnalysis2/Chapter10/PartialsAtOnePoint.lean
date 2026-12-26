import Zorich.MathematicalAnalysis2.Chapter10.DifferentiableByStages

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set
open scoped ENNReal

universe u
variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type u} {Y : Type u}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y} {x : PiLp p X}

-- PDF 102:40–45. Given a list of derivatives already taken,
-- prepend n further indices. Only at the final order do we ask
-- for continuity, and only at x.
def partialsAtPoint (K : Type*) [RCLike K] [∀ i, NormedSpace K (X i)] [NormedSpace K Y]
    (U : Set (PiLp p X)) (f : PiLp p X → Y) (x : PiLp p X) :
    ℕ → List (Fin m) → Prop
  | 0, indices =>
    (p102_l31 K U f indices).domain ∈ 𝓝 x ∧
      ContinuousAt (p102_l31 K U f indices).representative x
  | n + 1, indices =>
    (p102_l31 K U f indices).domain ∈ 𝓝 x ∧
      ∀ i, partialsAtPoint K U f x n (i :: indices)

variable {indices : List (Fin m)}

-- Use an open neighborhood common to all m partial mappings.
-- Theorem 2 then gives the tangent. The estimate from its proof
-- also gives continuity on a possibly smaller neighborhood.
theorem oneMorePartial (regular : partialsAtPoint K U f x 1 indices) :
    let g := (p102_l31 K U f indices).representative
    let D : ∀ i, PiLp p X → continuousLinearSubspace K (X i)
        (partialRange K X Y indices).carrier :=
      fun i => (p102_l31 K U f (i :: indices)).representative
    definition_10_3_2 univ g x (p095_l32 D x) ∧
    ∀ᶠ y in 𝓝 x, partialsAtPoint K U f y 0 indices := by
  let F := p102_l31 K U f indices
  let D : ∀ i, PiLp p X → continuousLinearSubspace K (X i)
      (partialRange K X Y indices).carrier :=
    fun i => (p102_l31 K U f (i :: indices)).representative
  simp only [partialsAtPoint] at regular
  let V := interior {y | y ∈ F.domain ∧ ∀ i, y ∈ (p102_l31 K U f (i :: indices)).domain}
  have near : V ∈ 𝓝 x := interior_mem_nhds.mpr
    (inter_mem regular.1 (eventually_all.mpr fun i => (regular.2 i).1))
  have derivatives : hasPartialDerivativesOn V F.representative D := by
    intro i y member
    have inside : y ∈ {z | z ∈ F.domain ∧ ∀ j, z ∈ (p102_l31 K U f (j :: indices)).domain} :=
      interior_subset member
    have derivative := (higherPartialAt K U f indices i (x := y) (inside.2 i) _).mpr rfl
    obtain ⟨openSlice, base⟩ := p087_l39 y i isOpen_interior member
    exact localTangent derivative (openSlice.mem_nhds base) EventuallyEq.rfl
  have continuity : ∀ i, ContinuousAt (D i) x := fun i => (regular.2 i).2
  have derivative := (theorem_10_4_2 near derivatives
    (fun i => (continuity i).continuousWithinAt)).2
  refine ⟨localTangent derivative univ_mem EventuallyEq.rfl, ?_⟩
  filter_upwards [continuousNearOfPartials near derivatives continuity,
    eventually_eventually_nhds.mpr regular.1] with y continuous around
  rw [partialsAtPoint]
  exact ⟨around, continuous⟩

-- Remove one differentiation. Finiteness lets us make all the
-- resulting neighborhoods common to every choice of the next index.
theorem lowerPartialsNear (n : ℕ) (regular : partialsAtPoint K U f x (n + 1) indices) :
    ∀ᶠ y in 𝓝 x, partialsAtPoint K U f y n indices := by
  induction n generalizing indices with
  | zero => exact (oneMorePartial regular).2
  | succ n previous =>
    rw [partialsAtPoint] at regular
    have allIndices : ∀ᶠ y in 𝓝 x, ∀ i, partialsAtPoint K U f y n (i :: indices) :=
      eventually_all.mpr fun i => previous (regular.2 i)
    filter_upwards [eventually_eventually_nhds.mpr regular.1, allIndices] with y near each
    rw [partialsAtPoint]
    exact ⟨near, each⟩

theorem firstPartialsAtPoint (n : ℕ) (regular : partialsAtPoint K U f x (n + 1) indices) :
    partialsAtPoint K U f x 1 indices := by
  induction n with
  | zero => exact regular
  | succ n previous => exact previous (lowerPartialsNear (n + 1) regular).self_of_nhds

-- The derivative in Theorem 2 is a sum of coordinate derivatives
-- precomposed with the corresponding projections. The differentiations
-- still required can be performed on each of these summands.
theorem sumOfPartialStages {D : ∀ i, PiLp p X → continuousLinearSubspace K (X i) Y}
    {n : ℕ} (higher : ∀ i, byStages K x n (D i)) :
    byStages K x n (p095_l32 D) := by
  let projection (i : Fin m) : continuousLinearSubspace K (PiLp p X) (X i) :=
    ⟨{ toFun := fun h => h i
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl }, PiLp.continuous_apply p X i⟩
  let term (i : Fin m) := (composeBefore Y (projection i)).val ∘ D i
  have each (i : Fin m) : byStages K x n (term i) :=
    byStages.postcompose _ (higher i)
  have summed (s : Finset (Fin m)) : byStages K x n (∑ i ∈ s, term i) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact byStages.zero K n
    | @insert i s fresh previous =>
      rw [Finset.sum_insert fresh]
      exact (each i).add previous
  have combined : p095_l32 D = ∑ i, term i := by
    funext y
    apply Subtype.ext
    apply LinearMap.ext
    intro h
    rw [Finset.sum_apply, Submodule.coe_sum, LinearMap.sum_apply]
    rfl
  rw [combined]
  exact summed _

theorem stagesFromPartials (n : ℕ) (regular : partialsAtPoint K U f x (n + 1) indices) :
    byStages K x n (p102_l31 K U f indices).representative := by
  induction n generalizing indices with
  | zero =>
    rw [byStages]
    have derivative := (oneMorePartial regular).1
    exact ⟨derivative.1, _, derivative.2⟩
  | succ n previous =>
    rw [byStages]
    have nearby := lowerPartialsNear (n + 1) regular
    rw [partialsAtPoint] at regular
    let D : ∀ i, PiLp p X → continuousLinearSubspace K (X i)
        (partialRange K X Y indices).carrier :=
      fun i => (p102_l31 K U f (i :: indices)).representative
    refine ⟨p095_l32 D, ?_, sumOfPartialStages fun i => previous (regular.2 i)⟩
    filter_upwards [nearby] with y lower
    exact (oneMorePartial (firstPartialsAtPoint n lower)).1

-- The printed hypothesis concerns only the highest order. Every
-- preceding slice is defined wherever one further derivative exists.
-- If there are no factors, the only possible list is empty.
omit [Fact (1 ≤ p)] in
theorem partialsAtPointOfTop (n : ℕ) (near : U ∈ 𝓝 x)
    (defined : ∀ extra : List (Fin m), extra.length = n →
      (p102_l31 K U f (extra ++ indices)).domain ∈ 𝓝 x)
    (continuous : ∀ extra : List (Fin m), extra.length = n →
      ContinuousAt (p102_l31 K U f (extra ++ indices)).representative x) :
    partialsAtPoint K U f x n indices := by
  induction n generalizing indices with
  | zero =>
    rw [partialsAtPoint]
    exact ⟨defined [] rfl, continuous [] rfl⟩
  | succ n previous =>
    have higher (i : Fin m) : partialsAtPoint K U f x n (i :: indices) := by
      apply previous
      · intro extra length
        have result := defined (extra ++ [i]) (by simp [length])
        rw [List.append_assoc] at result
        exact result
      · intro extra length
        have result := continuous (extra ++ [i]) (by simp [length])
        rw [List.append_assoc] at result
        exact result
    rw [partialsAtPoint]
    refine ⟨?_, higher⟩
    cases indices with
    | nil => exact near
    | cons i tail =>
      have around : (p102_l31 K U f (i :: i :: tail)).domain ∈ 𝓝 x := by
        have step := higher i
        cases n <;> rw [partialsAtPoint] at step <;> exact step.1
      filter_upwards [around] with y member
      have base : y i ∈ partialDomain (p102_l31 K U f (i :: tail)).domain y i :=
        interior_subset member.1
      change coordinateSlice y i (y i) ∈ (p102_l31 K U f (i :: tail)).domain at base
      rwa [coordinateSliceAtBase] at base

-- PDF 102:40–45. A mapping on the product has the indicated
-- differential if all its partials of that order are defined
-- in a neighborhood and continuous at the point in question.
theorem p102_l40 (n : ℕ) (near : U ∈ 𝓝 x)
    (defined : ∀ indices : List (Fin m), indices.length = n + 1 →
      (p102_l31 K U f indices).domain ∈ 𝓝 x)
    (continuous : ∀ indices : List (Fin m), indices.length = n + 1 →
      ContinuousWithinAt (p102_l31 K U f indices).representative
        (p102_l31 K U f indices).domain x) :
    x ∈ (definition_10_5_1 K U f (n + 1)).domain := by
  have regular : partialsAtPoint K U f x (n + 1) [] := by
    apply partialsAtPointOfTop _ near
    · intro extra length
      rw [List.append_nil]
      exact defined extra length
    intro extra length
    rw [List.append_nil]
    exact (continuous extra length).continuousAt (defined extra length)
  have stages := stagesFromPartials n regular
  have atPoint := byStages.domain (U := U) (F := f) 0 n stages near EventuallyEq.rfl
  rw [Nat.zero_add] at atPoint
  exact atPoint

abbrev HigherDifferentialFromContinuousPartials := @p102_l40

end
end Zorich.MathematicalAnalysis2.Chapter10
