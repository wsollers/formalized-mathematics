import Zorich.MathematicalAnalysis2.Chapter10.ContinuousStagesOnAxes
import Zorich.MathematicalAnalysis2.Chapter10.PartialArgumentNorm

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Set ArgumentSplit
open scoped ENNReal

universe u
variable {K : Type*} [RCLike K] {m : ℕ} {X : Fin m → Type u} {Y : Type u}
  [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace K (X i)]
  [NormedAddCommGroup Y] [NormedSpace K Y] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {U : Set (PiLp p X)} {f : PiLp p X → Y}

-- PDF 102:46–58. The partial derivative indexed by the given list
-- must exist on all of U. Measure continuity in its operator norm.
def continuousPartial (K : Type*) [RCLike K] [∀ i, NormedSpace K (X i)] [NormedSpace K Y]
    (U : Set (PiLp p X)) (f : PiLp p X → Y) (indices : List (Fin m)) : Prop :=
  (p102_l31 K U f indices).domain = U ∧
    ContinuousOn (p102_l31 K U f indices).representative U

-- The existence of a longer partial derivative implies the existence
-- of each preceding derivative at that point.
omit [Fact (1 ≤ p)] in
theorem partialDomainOfSuffix (extra indices : List (Fin m)) :
    (p102_l31 K U f (extra ++ indices)).domain ⊆ (p102_l31 K U f indices).domain := by
  induction extra with
  | nil => exact Subset.rfl
  | cons i extra previous =>
    intro x member
    apply previous
    have base : x i ∈ partialDomain (p102_l31 K U f (extra ++ indices)).domain x i :=
      interior_subset member.1
    change coordinateSlice x i (x i) ∈ (p102_l31 K U f (extra ++ indices)).domain at base
    rwa [coordinateSliceAtBase] at base

-- Each additional order of total differentiation corresponds to
-- prepending one more index. The rightmost additional index names
-- the first partial mapping used in the induction.
theorem continuousStagesForPartials (domain : IsOpen U) (n : ℕ) (indices : List (Fin m))
    (base : (p102_l31 K U f indices).domain = U) :
    continuousStages K U n (p102_l31 K U f indices).representative ↔
      ∀ extra : List (Fin m), extra.length = n → continuousPartial K U f (extra ++ indices) := by
  induction n generalizing indices with
  | zero =>
    rw [continuousStages]
    constructor
    · intro continuous extra length
      rw [List.length_eq_zero_iff.mp length]
      exact ⟨base, continuous⟩
    intro allPartials
    exact (allPartials [] rfl).2
  | succ n previous =>
    rw [continuousStagesOnProduct domain]
    constructor
    · rintro ⟨D, partials, higher⟩ extra length
      induction extra using List.reverseRecOn with
      | nil => simp at length
      | append_singleton extra i _ =>
        have shorter : extra.length = n := by simpa using length
        have next : (p102_l31 K U f (i :: indices)).domain = U := by
          refine Subset.antisymm (higherPartialDomainSubset K U f _) ?_
          intro x member
          change definition_10_3_1 (partialDomain (p102_l31 K U f indices).domain x i)
            (definition_10_3_3 (p102_l31 K U f indices).representative x i) (x i) K
          rw [base]
          have tangent := partials i x member
          exact ⟨tangent.1, D i x, tangent.2⟩
        have same : EqOn (D i) (p102_l31 K U f (i :: indices)).representative U := by
          intro x member
          have inside : x ∈ (p102_l31 K U f (i :: indices)).domain := next.symm ▸ member
          apply (higherPartialAt K U f indices i inside _).mp
          rw [base]
          exact partials i x member
        rw [List.append_assoc]
        exact (previous (i :: indices) next).mp ((higher i).congr domain same) extra shorter
    intro allPartials
    -- Repeat index i to extend the list to the prescribed length.
    -- This supplies existence on U before we use the induction.
    have each (i : Fin m) (extra : List (Fin m)) (length : extra.length = n) :
        continuousPartial K U f (extra ++ i :: indices) := by
      have full := allPartials (extra ++ [i]) (by simp [length])
      rw [List.append_assoc] at full
      exact full
    have next (i : Fin m) : (p102_l31 K U f (i :: indices)).domain = U := by
      refine Subset.antisymm (higherPartialDomainSubset K U f _) ?_
      have all := (each i (List.replicate n i) (List.length_replicate)).1
      have subset := partialDomainOfSuffix (K := K) (U := U) (f := f)
        (List.replicate n i) (i :: indices)
      rw [all] at subset
      exact subset
    refine ⟨fun i => (p102_l31 K U f (i :: indices)).representative, ?_,
      fun i => (previous _ (next i)).mpr (each i)⟩
    intro i x member
    have inside : x ∈ (p102_l31 K U f (i :: indices)).domain := by rwa [next i]
    have tangent := (higherPartialAt K U f indices i inside _).mpr rfl
    rw [base] at tangent
    exact tangent

theorem continuousOrder_iff_partials (domain : IsOpen U) (n : ℕ) :
    continuousOrder K U f n ↔
      ∀ indices : List (Fin m), indices.length = n → continuousPartial K U f indices := by
  rw [continuousOrder_iff_stages domain]
  have all := continuousStagesForPartials (K := K) (f := f) domain n [] rfl
  simp only [List.append_nil] at all
  exact all

-- The highest partials suffice. After recovering continuity of
-- the total derivative, stop the recursion at each lower order.
theorem allContinuousOrdersOnProduct (domain : IsOpen U) (n : ℕ) :
    (continuousOrder K U f n ↔
      ∀ indices : List (Fin m), indices.length = n → continuousPartial K U f indices) ∧
    ((∀ indices : List (Fin m), indices.length = n → continuousPartial K U f indices) ↔
      ∀ indices : List (Fin m), indices.length ≤ n → continuousPartial K U f indices) := by
  have criterion := continuousOrder_iff_partials (K := K) (f := f) domain n
  refine ⟨criterion, ?_, fun lower indices length => lower indices length.le⟩
  intro highest indices order
  have regular := (continuousOrder_iff_stages domain n).mp (criterion.mpr highest)
  have lower := (continuousOrder_iff_stages domain indices.length).mpr (regular.lower order)
  exact (continuousOrder_iff_partials domain _).mp lower indices rfl

-- Switch between the iterated operators and the multilinear spaces
-- in the printed statement. The inverse isometry recovers continuity
-- in the reverse direction.
omit [∀ i, NormedSpace K (X i)] [Fact (1 ≤ p)] in
private theorem continuousInIsometricRange {E F : Type u}
    [NormedAddCommGroup E] [NormedSpace K E] [NormedAddCommGroup F] [NormedSpace K F]
    (e : E ≃ₗᵢ[K] F) (g : PiLp p X → E) :
    ContinuousOn (e ∘ g) U ↔ ContinuousOn g U := by
  refine ⟨fun transformed => ?_, fun original => e.continuous.comp_continuousOn original⟩
  have inverse := e.symm.continuous.comp_continuousOn transformed
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using inverse

def continuousPartialInSlots (K : Type*) [RCLike K] [∀ i, NormedSpace K (X i)] [NormedSpace K Y]
    (U : Set (PiLp p X)) (f : PiLp p X → Y) : List (Fin m) → Prop
  | [] => ContinuousOn f U
  | i :: rest =>
    (p102_l31 K U f (i :: rest)).domain = U ∧
      ContinuousOn (partialArguments K X Y i rest ∘
        (p102_l31 K U f (i :: rest)).representative) U

omit [Fact (1 ≤ p)] in
theorem continuousPartialInSlots_iff (indices : List (Fin m)) :
    continuousPartialInSlots K U f indices ↔ continuousPartial K U f indices := by
  cases indices with
  | nil =>
    rw [continuousPartialInSlots]
    exact ⟨fun c => ⟨rfl, c⟩, fun h => h.2⟩
  | cons i rest =>
    rw [continuousPartialInSlots, continuousInIsometricRange]
    rfl

-- PDF 102:46–58. Both assertions on the page, with n+1 the
-- positive order and the empty list denoting the original mapping.
theorem p102_l46 (domain : IsOpen U) (n : ℕ) :
    ((U ⊆ (definition_10_5_1 K U f (n + 1)).domain ∧
      ContinuousOn (differentialArguments K (PiLp p X) Y n ∘
        (definition_10_5_1 K U f (n + 1)).representative) U) ↔
      ∀ indices : List (Fin m), indices.length = n + 1 →
        continuousPartialInSlots K U f indices) ∧
    ((∀ indices : List (Fin m), indices.length = n + 1 →
        continuousPartialInSlots K U f indices) ↔
      ∀ indices : List (Fin m), indices.length ≤ n + 1 →
        continuousPartialInSlots K U f indices) := by
  rw [continuousInIsometricRange]
  simp only [continuousPartialInSlots_iff]
  exact allContinuousOrdersOnProduct domain (n + 1)

abbrev ContinuityOfHigherDifferentialIffPartials := @p102_l46

end
end Zorich.MathematicalAnalysis2.Chapter10
