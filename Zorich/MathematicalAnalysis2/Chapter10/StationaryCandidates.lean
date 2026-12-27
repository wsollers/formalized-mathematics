import Zorich.MathematicalAnalysis2.Chapter10.InteriorExtrema

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {f : X → ℝ} {x : X}

-- PDF 106:12–16. Apply the sign argument of Theorem 2 at order
-- one. This case only uses the expansion defining the differential.
-- A nonzero linear part would have opposite signs on opposite rays.
theorem stationaryAtExtremum (d : definition_10_3_1 U f x ℝ) (extremum : IsLocalExtr f x) :
    differentialAt d = 0 := by
  rw [← firstDifferentialOperator d]
  have member : x ∈ (definition_10_5_1 ℝ U f 1).domain := d
  by_contra nonzero
  obtain ⟨h, _, witness⟩ := nonzeroDiagonal 0 member nonzero
  let term := leadingDifferential 0 member (fun j positive order => by omega)
  have even : Even 1 := by
    rcases extremum with minimum | maximum
    · exact (term.necessaryForMinimum minimum ⟨h, witness⟩).1
    exact (term.neg.necessaryForMinimum maximum.neg ⟨h, neg_ne_zero.mpr witness⟩).1
  exact (by decide : ¬Even 1) even

def stationaryPoints (U : Set X) (f : X → ℝ) : Set X :=
  {x ∈ U | (definition_10_5_1 ℝ U f 1).representative x = 0}

-- Knowing the extremum exists permits restricting the search to
-- stationary points. If several solve f′(x) = 0, compare their
-- values according to the known type of the extremum.
theorem remark_10_6_3 (d : differentiableOnOpenSet ℝ U f) :
    let candidates := stationaryPoints U f
    (∀ x ∈ U, IsLocalExtr f x → x ∈ candidates) ∧
    ((∃ a ∈ U, IsMinOn f U a) → ∀ x,
      (x ∈ U ∧ IsMinOn f U x) ↔ (x ∈ candidates ∧ IsMinOn f candidates x)) ∧
    ((∃ a ∈ U, IsMaxOn f U a) → ∀ x,
      (x ∈ U ∧ IsMaxOn f U x) ↔ (x ∈ candidates ∧ IsMaxOn f candidates x)) := by
  have necessary (z : X) (inside : z ∈ U) (extremum : IsLocalExtr f z) :
      z ∈ stationaryPoints U f :=
    ⟨inside, (firstDifferentialOperator (d.2 z inside)).trans
      (stationaryAtExtremum (d.2 z inside) extremum)⟩
  have subset : stationaryPoints U f ⊆ U := fun _ candidate => candidate.1
  refine ⟨necessary, ?_, ?_⟩
  · rintro ⟨a, member, minimum⟩ z
    have candidate := necessary a member (Or.inl (minimum.isLocalMin (d.1.mem_nhds member)))
    constructor
    · rintro ⟨inside, least⟩
      exact ⟨necessary z inside (Or.inl (least.isLocalMin (d.1.mem_nhds inside))),
        least.on_subset subset⟩
    rintro ⟨inside, least⟩
    exact ⟨subset inside, isMinOn_iff.mpr (fun y hy =>
      (isMinOn_iff.mp least a candidate).trans (isMinOn_iff.mp minimum y hy))⟩
  rintro ⟨a, member, maximum⟩ z
  have candidate := necessary a member (Or.inr (maximum.isLocalMax (d.1.mem_nhds member)))
  constructor
  · rintro ⟨inside, greatest⟩
    exact ⟨necessary z inside (Or.inr (greatest.isLocalMax (d.1.mem_nhds inside))),
      greatest.on_subset subset⟩
  rintro ⟨inside, greatest⟩
  exact ⟨subset inside, isMaxOn_iff.mpr (fun y hy =>
    (isMaxOn_iff.mp maximum y hy).trans (isMaxOn_iff.mp greatest a candidate))⟩

-- In particular, if solving the first derivative equation gives
-- only one point, any known interior extremum must occur there.
theorem identifyStationaryPoint (d : differentiableOnOpenSet ℝ U f)
    (only : ∀ z ∈ stationaryPoints U f, z = x) {a : X} (inside : a ∈ U)
    (extremum : IsLocalExtr f a) : a = x :=
  only a ((remark_10_6_3 d).1 a inside extremum)

abbrev RestrictExtremumSearch := @remark_10_6_3

end
end Zorich.MathematicalAnalysis2.Chapter10
