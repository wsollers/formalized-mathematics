import Tao.Analysis2.Chapter06.GradientPair

/-! Definition 6.5.1 through Example 6.5.3, PDF 144–145.
D i is the i-th partial and H i j is the j-th partial of D i.
Keep the two indices in differentiation order. -/

namespace Tao.Analysis2.Chapter06

noncomputable section

open Set

variable {n m : ℕ} [NeZero n] [NeZero m]
variable {E : Set (RowVector n)} {f : RowVector n → RowVector m}
variable {D : Fin n → RowVector n → RowVector m}
variable {H : Fin n → Fin n → RowVector n → RowVector m}

structure SecondPartialData (E : Set (RowVector n)) (f : RowVector n → RowVector m)
    (D : Fin n → RowVector n → RowVector m)
    (H : Fin n → Fin n → RowVector n → RowVector m) : Prop where
  domain : IsOpen E
  first : ∀ i x, x ∈ E → HasPartial E f x i (D i x)
  firstContinuous : ∀ i, ContinuousOn (D i) E
  second : ∀ i j x, x ∈ E → HasPartial E (D i) x j (H i j x)
  secondContinuous : ∀ i j, ContinuousOn (H i j) E

def definition_6_5_1 (E : Set (RowVector n)) (f : RowVector n → RowVector m) :=
  ∃ D H, SecondPartialData E f D H

abbrev TwiceContinuouslyDifferentiable := @definition_6_5_1

theorem p144_l28 :
    TwiceContinuouslyDifferentiable E f ↔ IsOpen E ∧
      ∃ D : Fin n → RowVector n → RowVector m,
        (∀ i x, x ∈ E → HasPartial E f x i (D i x)) ∧
        (∀ i, ContinuousOn (D i) E) ∧ ∀ i, ContinuouslyDifferentiable E (D i) := by
  constructor
  · rintro ⟨D,H,h⟩
    exact ⟨h.domain,D,h.first,h.firstContinuous,
      fun i => ⟨H i,h.second i,h.secondContinuous i⟩⟩
  · rintro ⟨ho,D,h₁,h₂,h₃⟩
    unfold ContinuouslyDifferentiable p136_l44 at h₃
    choose H hd hc using h₃
    exact ⟨D,H,ho,h₁,h₂,hd,hc⟩

abbrev ContinuousPartialsOfPartials := @p144_l28

def remark_6_5_2 (E : Set (RowVector n)) : ℕ → (RowVector n → RowVector m) → Prop
  | 0, g => ContinuousOn g E
  | 1, g => ContinuouslyDifferentiable E g
  | k+2, g => ∃ D : Fin n → RowVector n → RowVector m,
      (∀ i x, x ∈ E → HasPartial E g x i (D i x)) ∧
      (∀ i, ContinuousOn (D i) E) ∧ ∀ i, remark_6_5_2 E (k+1) (D i)

abbrev ContinuousOrder := @remark_6_5_2

theorem p144_l32 (ho : IsOpen E) :
    (ContinuousOrder E 1 f ↔ ContinuouslyDifferentiable E f) ∧
    (ContinuousOrder E 2 f ↔ TwiceContinuouslyDifferentiable E f) := by
  rw [p144_l28,and_iff_right ho]
  exact ⟨Iff.rfl,Iff.rfl⟩

abbrev FirstAndSecondContinuousOrders := @p144_l32

def pairedFirst (i : Fin 2) (x : RowVector 2) := matrixColumn (pairedMatrix x) i

def pairedSecond (i j : Fin 2) (_ : RowVector 2) : RowVector 2 :=
  (!![(!₂[2,0] : RowVector 2),!₂[1,0];!₂[1,0],!₂[0,2]]) i j

theorem pairedFirstLinear (i : Fin 2) : LinearTransformation (pairedFirst i) := by
  refine ⟨fun x y => ?_,fun x c => ?_⟩ <;> ext j <;> fin_cases i <;> fin_cases j <;>
    simp [pairedFirst,matrixColumn,pairedMatrix] <;> ring

theorem pairedSecondValues (i j : Fin 2) (x : RowVector 2) :
    pairedFirst i (basisRow j) = pairedSecond i j x := by
  ext k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [pairedFirst,matrixColumn,pairedMatrix,pairedSecond,basisRowValue]

theorem p144_l35 : SecondPartialData univ pairedPolynomial pairedFirst pairedSecond := by
  refine ⟨isOpen_univ,fun i x _ => p141_l15 x i,
    fun i => (exercise_6_1_4 (pairedFirstLinear i)).2.continuousOn,
    fun i j x _ => ?_,fun _ _ => continuousOn_const⟩
  rw [← pairedSecondValues]
  exact (p137_l29 (by simp) ((exercise_6_4_1 (pairedFirstLinear i)).2.1 x) j).1

abbrev PairedPolynomialDoublePartials := p144_l35

theorem example_6_5_3 : ContinuouslyDifferentiable univ pairedPolynomial ∧
    TwiceContinuouslyDifferentiable univ pairedPolynomial :=
  ⟨⟨pairedFirst,p144_l35.first,p144_l35.firstContinuous⟩,pairedFirst,pairedSecond,p144_l35⟩

abbrev PairedPolynomialTwiceDifferentiable := example_6_5_3

theorem p145_l04 : pairedSecond 0 1 = pairedSecond 1 0 := rfl

abbrev PairedMixedPartialsEqual := p145_l04

end

end Tao.Analysis2.Chapter06
