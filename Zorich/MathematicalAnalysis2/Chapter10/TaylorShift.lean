import Zorich.MathematicalAnalysis2.Chapter10.DerivativeOfRepeatedDifferential

namespace Zorich.MathematicalAnalysis2.Chapter10
noncomputable section
open DifferentialTarget

universe u
variable {K : Type*} [RCLike K] {X Y : Type u}
  [NormedAddCommGroup X] [NormedSpace K X] [NormedAddCommGroup Y] [NormedSpace K Y]

-- PDF 104:6–21. To apply the induction hypothesis to f′, read
-- the last argument of a differential of f as the input of
-- the operator returned by the corresponding differential of f′.
namespace TaylorShift

private def nextRange (X : Type u) [NormedAddCommGroup X] [NormedSpace K X]
    (R : DifferentialRange.{u} K) : DifferentialRange K :=
  ⟨continuousLinearSubspace K X R.carrier⟩

private def nextMapping {R : DifferentialRange.{u} K} (F : DifferentialMapping X R.carrier) :
    DifferentialMapping X (nextRange X R).carrier :=
  ⟨{x | definition_10_3_1 F.domain F.representative x K},
    tangentRepresentative K F.domain F.representative⟩

private def identify {R S : DifferentialRange.{u} K} (same : R = S) (A : R.carrier) :
    S.carrier := same ▸ A

private def identifyMapping {R S : DifferentialRange.{u} K} (same : R = S)
    (F : DifferentialMapping X R.carrier) : DifferentialMapping X S.carrier :=
  ⟨F.domain, fun x => identify same (F.representative x)⟩

private theorem nextMapping_identify {R S : DifferentialRange.{u} K} (same : R = S)
    (F : DifferentialMapping X R.carrier) :
    identifyMapping (congrArg (nextRange X) same) (nextMapping (R := R) F) =
      nextMapping (R := S) (identifyMapping same F) := by
  subst S
  rfl

private theorem apply_identify {R S : DifferentialRange.{u} K} (same : R = S)
    (A : (nextRange X R).carrier) (h : X) :
    (identify (congrArg (nextRange X) same) A).val h = identify same (A.val h) := by
  subst S
  rfl

variable (K) (U : Set X) (f : X → Y)

-- Both ways of counting give the same operator space and
-- the same mapping, including its domain of definition.
private theorem shift (n : ℕ) :
    let D := definition_10_5_1 K U f 1
    ∃ same : derivativeRange K X Y (n + 1) =
        derivativeRange K X (continuousLinearSubspace K X Y) n,
      identifyMapping same (definition_10_5_1 K U f (n + 1)) =
        definition_10_5_1 K D.domain D.representative n ∧
      ∀ (A : (derivativeRange K X Y (n + 1)).carrier) (h z : X),
        (evaluateTuple K Y (n + 1) (Fin.snoc (fun _ => h) z)).val A =
          ((evaluateTuple K (continuousLinearSubspace K X Y) n
            (fun _ => h)).val (identify same A)).val z := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun A h z => ?_⟩
    change A.val ((Fin.snoc (fun _ => h) z : Fin 1 → X) (Fin.last 0)) = A.val z
    rw [Fin.snoc_last]
  | succ n previous =>
    obtain ⟨same, maps, values⟩ := previous
    refine ⟨congrArg (nextRange X) same, ?_, fun A h z => ?_⟩
    · exact (nextMapping_identify same (definition_10_5_1 K U f (n + 1))).trans
        (congrArg (nextMapping (R := derivativeRange K X (continuousLinearSubspace K X Y) n)) maps)
    let v : Fin (n + 2) → X := Fin.snoc (fun _ => h) z
    have first : v 0 = h := by
      change v (Fin.castSucc 0) = h
      simp only [v, Fin.snoc_castSucc]
    have rest : Fin.tail v = Fin.snoc (fun _ => h) z := by
      funext i
      change v i.succ = _
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [v, Fin.succ_last, Fin.snoc_last]
      simp only [v, Fin.succ_castSucc, Fin.snoc_castSucc]
    change (evaluateTuple K Y (n + 1) (Fin.tail v)).val (A.val (v 0)) =
      ((evaluateTuple K (continuousLinearSubspace K X Y) n (fun _ => h)).val
        ((identify (congrArg (nextRange X) same) A).val h)).val z
    rw [first, rest, values]
    exact congrArg (fun B => ((evaluateTuple K (continuousLinearSubspace K X Y) n
      (fun _ => h)).val B).val z) (apply_identify same A h).symm

theorem domain (n : ℕ) :
    let D := definition_10_5_1 K U f 1
    (definition_10_5_1 K U f (n + 1)).domain =
      (definition_10_5_1 K D.domain D.representative n).domain := by
  obtain ⟨_, maps, _⟩ := shift K U f n
  exact congrArg DifferentialMapping.domain maps

def power (x : X) (n : ℕ) (h : X) : Y :=
  (evaluateTuple K Y n (fun _ => h)).val ((definition_10_5_1 K U f n).representative x)

theorem diagonal {x : X} (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain) :
    power K U f x (n + 1) = formula_10_68 n member := by
  funext h
  unfold formula_10_68 multilinearDifferential
  rw [evaluateTupleValue]
  rfl

theorem lastSlot {x : X} (n : ℕ) (member : x ∈ (definition_10_5_1 K U f (n + 1)).domain)
    (h : X) :
    let D := definition_10_5_1 K U f 1
    lastArgumentAt (multilinearDifferential n member) h =
      power K D.domain D.representative x n h := by
  obtain ⟨same, maps, values⟩ := shift K U f n
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  change (multilinearDifferential n member).val
    (Function.update (fun _ => h) (Fin.last n) z) = _
  have tuple : Function.update (fun _ => h) (Fin.last n) z =
      (Fin.snoc (fun _ => h) z : Fin (n + 1) → X) := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.snoc_last, Function.update_self]
    rw [Fin.snoc_castSucc, Function.update_of_ne (Fin.castSucc_ne_last j)]
  unfold multilinearDifferential
  rw [tuple, evaluateTupleValue, values]
  exact congrArg (fun B => ((evaluateTuple K (continuousLinearSubspace K X Y) n
    (fun _ => h)).val B).val z) (congrArg (fun F => F.representative x) maps)

-- The same identification preserves the operator norm and continuity.
-- These are the two hypotheses to transfer in §10.6.4, Problem 1.
private theorem norm_identify {R S : DifferentialRange.{u} K} (same : R = S) (A : R.carrier) :
    ‖identify same A‖ = ‖A‖ := by
  subst S
  rfl

omit [NormedSpace K X] in
private theorem continuous_identify {R S : DifferentialRange.{u} K} (same : R = S)
    (F : X → R.carrier) (V : Set X) (regular : ContinuousOn F V) :
    ContinuousOn (fun z => identify same (F z)) V := by
  subst S
  exact regular

theorem norm_shift (n : ℕ) (x : X) :
    let D := definition_10_5_1 K U f 1
    ‖(definition_10_5_1 K D.domain D.representative n).representative x‖ =
      ‖(definition_10_5_1 K U f (n + 1)).representative x‖ := by
  obtain ⟨same, maps, _⟩ := shift K U f n
  dsimp only
  rw [← maps]
  exact norm_identify K same _

theorem continuous_shift (n : ℕ) {V : Set X}
    (regular : ContinuousOn (definition_10_5_1 K U f (n + 1)).representative V) :
    let D := definition_10_5_1 K U f 1
    ContinuousOn (definition_10_5_1 K D.domain D.representative n).representative V := by
  obtain ⟨same, maps, _⟩ := shift K U f n
  dsimp only
  rw [← maps]
  exact continuous_identify K same _ _ regular

end TaylorShift
end
end Zorich.MathematicalAnalysis2.Chapter10
