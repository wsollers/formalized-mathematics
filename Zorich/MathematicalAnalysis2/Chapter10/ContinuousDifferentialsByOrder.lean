import Zorich.MathematicalAnalysis2.Chapter10.DifferentiableByStages

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Filter Topology Set

universe u
variable {K : Type*} [RCLike K] {E Y Z : Type u} [NormedAddCommGroup E] [NormedSpace K E]
  [NormedAddCommGroup Y] [NormedSpace K Y] [NormedAddCommGroup Z] [NormedSpace K Z]
  {U : Set E} {f g : E → Y}

-- PDF 102:46–58. The mapping of order n must be defined everywhere
-- on U, and be continuous there in the operator norm. We use the
-- iterated operators of Definition 1, isometric to multilinear maps.
def continuousOrder (K : Type*) [RCLike K] [NormedSpace K E] [NormedSpace K Y]
    (U : Set E) (f : E → Y) (n : ℕ) : Prop :=
  U ⊆ (definition_10_5_1 K U f n).domain ∧
    ContinuousOn (definition_10_5_1 K U f n).representative U

-- An equivalent recursive formulation. Each step chooses the
-- representative of the next differential on the common open set.
def continuousStages (K : Type*) [RCLike K] [NormedSpace K E] (U : Set E) :
    ℕ → ∀ {Y : Type u} [NormedAddCommGroup Y] [NormedSpace K Y], (E → Y) → Prop
  | 0, _, _, _, f => ContinuousOn f U
  | n + 1, Y, _, _, f =>
    ∃ D : E → continuousLinearSubspace K E Y,
      (∀ x ∈ U, definition_10_3_2 U f x (D x)) ∧ continuousStages K U n D

theorem continuousStages.congr {n : ℕ} (domain : IsOpen U)
    (regular : continuousStages K U n f) (agrees : EqOn f g U) :
    continuousStages K U n g := by
  cases n with
  | zero =>
    rw [continuousStages] at regular ⊢
    exact regular.congr agrees.symm
  | succ n =>
    rw [continuousStages] at regular ⊢
    obtain ⟨D, tangent, higher⟩ := regular
    refine ⟨D, fun x point => ?_, higher⟩
    have near := domain.mem_nhds point
    exact localTangent (tangent x point) near (agrees.eventuallyEq_of_mem near)

theorem continuousStages.continuous {n : ℕ} (regular : continuousStages K U n f) :
    ContinuousOn f U := by
  cases n with
  | zero => rwa [continuousStages] at regular
  | succ n =>
    rw [continuousStages] at regular
    obtain ⟨D, tangent, _⟩ := regular
    intro x point
    have d := tangent x point
    exact (p079_l24 (K := K) ⟨d.1, D x, d.2⟩).continuousWithinAt

theorem continuousStages.lower {j n : ℕ} (regular : continuousStages K U n f)
    (order : j ≤ n) : continuousStages K U j f := by
  induction j generalizing Y n with
  | zero => rw [continuousStages]; exact regular.continuous
  | succ j previous =>
    cases n with
    | zero => omega
    | succ n =>
      rw [continuousStages] at regular ⊢
      obtain ⟨D, tangent, higher⟩ := regular
      exact ⟨D, tangent, previous higher (Nat.le_of_succ_le_succ order)⟩

-- Starting with the jth differential, n further differentiations
-- reach exactly order j+n. Uniqueness identifies each representative.
theorem stagesFromOrder (domain : IsOpen U) (j n : ℕ)
    (defined : U ⊆ (definition_10_5_1 K U f j).domain) :
    continuousOrder K U f (j + n) ↔
      continuousStages K U n (definition_10_5_1 K U f j).representative := by
  induction n generalizing j with
  | zero =>
    rw [continuousOrder, continuousStages, Nat.add_zero]
    exact and_iff_right defined
  | succ n previous =>
    rw [show j + (n + 1) = j + 1 + n by omega, continuousStages]
    have eqDomain := Subset.antisymm (derivativeDomainSubset K U f j) defined
    constructor
    · intro total
      have descend (r : ℕ) : U ⊆ (definition_10_5_1 K U f (j + 1 + r)).domain →
          U ⊆ (definition_10_5_1 K U f (j + 1)).domain := by
        induction r with
        | zero => exact id
        | succ r step =>
          intro top
          exact step ((top.trans (derivativeDomainInterior K U f (j + 1 + r))).trans
            interior_subset)
      have next := descend n total.1
      refine ⟨_, ?_, (previous (j + 1) next).mp total⟩
      intro x member
      have tangent := (formula_10_60 K U f j (next member)).1
      rw [eqDomain] at tangent
      exact tangent
    rintro ⟨D, tangent, higher⟩
    have next : U ⊆ (definition_10_5_1 K U f (j + 1)).domain := by
      intro x member
      change definition_10_3_1 (definition_10_5_1 K U f j).domain
        (definition_10_5_1 K U f j).representative x K
      rw [eqDomain]
      have d := tangent x member
      exact ⟨d.1, D x, d.2⟩
    apply (previous (j + 1) next).mpr
    apply higher.congr domain
    intro x member
    apply (formula_10_60 K U f j (next member)).2
    rw [eqDomain]
    exact tangent x member

theorem continuousOrder_iff_stages (domain : IsOpen U) (n : ℕ) :
    continuousOrder K U f n ↔ continuousStages K U n f := by
  have identity := stagesFromOrder (K := K) (f := f) domain 0 n Subset.rfl
  rw [Nat.zero_add] at identity
  exact identity

-- At order one this is the definition used in §10.4.
theorem firstContinuousStage (domain : IsOpen U) :
    continuousStages K U 1 f ↔ definition_10_4_1 K U f := by
  simp only [continuousStages]
  constructor
  · rintro ⟨D, tangent, continuous⟩
    have d : differentiableOnOpenSet K U f :=
      ⟨domain, fun x point => ⟨(tangent x point).1, D x, (tangent x point).2⟩⟩
    refine ⟨d, ?_⟩
    have same : U.restrict D = formula_10_51 d := by
      funext x
      exact (proposition_10_3_1 (d.2 x x.property)).unique
        (tangent x x.property) (derivativeMapping_at d x)
    rw [← same]
    exact continuousOn_iff_continuous_restrict.mp continuous
  rintro ⟨d, continuous⟩
  refine ⟨tangentRepresentative K U f, fun x member => tangentRepresentativeAt (d.2 x member), ?_⟩
  rw [continuousOn_iff_continuous_restrict, tangentRepresentativeOn d]
  exact continuous

end
end Zorich.MathematicalAnalysis2.Chapter10
