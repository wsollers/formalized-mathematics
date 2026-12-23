import Tao.Analysis2.Chapter03.UniformMetric

/-! §3.4. Completeness for the uniform metric and its continuous subspace (PDF 63–64). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ}

def p063_l41 (d : X → X → ℝ) (ρ : Y → Y → ℝ) : Set ↥(BoundedFunctions X ρ) :=
  {f | ContinuousIn d ρ f.val}

abbrev BoundedContinuousFunctions := @p063_l41

theorem p064_l04 (d : X → X → ℝ) (hρ : MetricLaws ρ) :
    ClosedIn (UniformDistance ρ) (BoundedContinuousFunctions d ρ) := by
  have hb := exercise_3_4_1 X hρ
  apply (proposition_1_2_15_b hb _).1.mpr
  intro f hf
  obtain ⟨u,hu,hl⟩ := (proposition_1_2_10 hb _ f).2.mp hf
  exact corollary_3_3_2 hρ ((proposition_3_4_4 hρ u f).mp hl) (fun n hn => hu n hn)

abbrev ContinuousSubspaceClosed := @p064_l04

theorem boundedFunctionsComplete (X : Type*) (hρ : MetricLaws ρ) (hc : CompleteIn ρ) :
    CompleteIn (UniformDistance (X := X) ρ) := by
  intro u hu
  have atPoint (x : X) : CauchyIn ρ (fun n => (u n).val x) := by
    intro ε hε
    obtain ⟨N,hN⟩ := hu ε hε
    refine ⟨N,fun j hj k hk => ?_⟩
    exact (valueDistanceLe hρ _ _ x).trans_lt (hN j hj k hk)
  choose f hf using fun x => hc _ (atPoint x)
  have uniform : UniformLimitIn ρ (fun n => (u n).val) f := by
    intro ε hε
    obtain ⟨N,hN⟩ := hu _ (half_pos hε)
    refine ⟨N+1,by omega,fun j hj x => ?_⟩
    obtain ⟨M,_,hM⟩ := hf x _ (half_pos hε)
    let k := max M N
    have h₁ := (valueDistanceLe hρ _ _ x).trans_lt (hN j (by omega) k (le_max_right ..))
    have h₂ : ρ ((u k).val x) (f x) ≤ ε/2 := hM k (le_max_left ..)
    exact (hρ.triangle _ ((u k).val x) _).trans_lt ((add_lt_add_of_lt_of_le h₁ h₂).trans_eq
      (add_halves ε))
  let g : ↥(BoundedFunctions X ρ) :=
    ⟨f,proposition_3_3_6 hρ uniform fun n _ => (u n).property⟩
  have hl := (proposition_3_4_4 hρ u g).mpr uniform
  refine ⟨g,fun ε hε => ?_⟩
  obtain ⟨N,hN,ht⟩ := hl ε hε
  exact ⟨N,by omega,ht⟩

theorem theorem_3_4_5 (d : X → X → ℝ) (hρ : MetricLaws ρ) (hc : CompleteIn ρ) :
    CompleteIn (fun f g : ↥(BoundedContinuousFunctions d ρ) => UniformDistance ρ f.val g.val) :=
  proposition_1_4_12_b (exercise_3_4_1 X hρ) (boundedFunctionsComplete X hρ hc)
    _ (p064_l04 d hρ)

abbrev BoundedContinuousFunctionsComplete := @theorem_3_4_5
abbrev exercise_3_4_3 := @theorem_3_4_5
abbrev VerifyFunctionSpaceCompleteness := @exercise_3_4_3

end

end Tao.Analysis2.Chapter03
