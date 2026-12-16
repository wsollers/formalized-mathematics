import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Bounds

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
open scoped ENNReal Function
variable {X : Type*}
open scoped NNReal
variable [MeasurableSpace X] {μ : Measure X} {f g : X → EReal}

local notation "L" => definition_11_22_integrable
local notation "J" => definition_11_22
local notation "D" => definition_11_22_defined

theorem theorem_11_24_a (μ : Measure X) (u : X → ℝ≥0∞) :
    definition_11_12 {A : Set X | MeasurableSet A} (fun A => ∫⁻ x in A, u x ∂μ) :=
  ⟨(helper_rudin_measure μ).1,by simp,fun _ m d => lintegral_iUnion m d u⟩
noncomputable abbrev NonnegativeSetIntegral := @theorem_11_24_a

theorem theorem_11_24_b (h : L μ f) :
    definition_11_2_countable {A : Set X | MeasurableSet A}
      (fun A => J (μ.restrict A) f) := by
  obtain ⟨_,u,i,p⟩ := definition_11_22_bridge.mp h
  intro s m d _
  have e (A : Set X) : J (μ.restrict A) f = ↑(∫ x in A, u x ∂μ) :=
    helper_signed_real i.integrableOn (ae_restrict_of_ae p)
  have t := (hasSum_integral_iUnion m d (i.integrableOn (s := ⋃ n, s n))).tendsto_sum_nat
  have b (n : ℕ) : ∑ j ∈ Finset.range n, J (μ.restrict (s j)) f =
      ↑(∑ j ∈ Finset.range n, ∫ x in s j, u x ∂μ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,Finset.sum_range_succ,ih,e,EReal.coe_add]
  simp_rw [b,e]
  exact EReal.tendsto_coe.mpr t
noncomputable abbrev SignedSetIntegral := @theorem_11_24_b

theorem theorem_11_24_bounds (μ : Measure X) (u : X → ℝ≥0∞) {s : ℕ → Set X}
    (m : ∀ n, MeasurableSet (s n)) (d : Pairwise (Disjoint on s)) (n : ℕ) :
    (∫⁻ x in ⋃ j, s j, u x ∂μ) ≤ ∑' j, ∫⁻ x in s j, u x ∂μ ∧
    (∑ j ∈ Finset.range n, ∫⁻ x in s j, u x ∂μ) ≤ ∫⁻ x in ⋃ j, s j, u x ∂μ := by
  rw [lintegral_iUnion m d]
  exact ⟨le_rfl,ENNReal.sum_le_tsum _⟩
noncomputable abbrev IntegralUnionBounds := @theorem_11_24_bounds

theorem theorem_11_24_characteristic {E : Set X} (m : MeasurableSet E) (A : Set X) :
    (∫⁻ x in A, E.indicator (fun _ => (1:ℝ≥0∞)) x ∂μ) = μ (A ∩ E) := by
  rw [lintegral_indicator m,lintegral_const,one_mul,Measure.restrict_apply_univ,
    Measure.restrict_apply m,inter_comm]
noncomputable abbrev IntegralCharacteristic := @theorem_11_24_characteristic

theorem theorem_11_24_null {A B : Set X} (a : B ⊆ A) (z : μ (A \ B) = 0) :
    J (μ.restrict A) f = J (μ.restrict B) f := by
  rw [Measure.restrict_congr_set (ae_eq_set.mpr ⟨z,by simp [sdiff_eq_empty.mpr a]⟩)]
noncomputable abbrev IntegralRemoveNull := @theorem_11_24_null

theorem remarks_11_25 (μ : Measure X) (E : Set X) (m : MeasurableSet E) :
    Equivalence (fun f g : X → EReal => μ ({x | f x ≠ g x} ∩ E) = 0) := by
  have r (f g : X → EReal) : μ ({x | f x ≠ g x} ∩ E) = 0 ↔ f =ᵐ[μ.restrict E] g := by
    rw [Filter.EventuallyEq,ae_iff,Measure.restrict_apply' m]
  simp_rw [r]
  exact ⟨fun _ => .rfl, fun h => h.symm, fun a b => a.trans b⟩
noncomputable abbrev EqualAlmostEverywhere := @remarks_11_25

theorem remarks_11_25_integrals {E A : Set X} (a : A ⊆ E) (h : f =ᵐ[μ.restrict E] g) :
    J (μ.restrict A) f = J (μ.restrict A) g := by
  have p := h.filter_mono (ae_mono (Measure.restrict_mono a le_rfl))
  unfold definition_11_22
  congr 2 <;> apply lintegral_congr_ae <;> filter_upwards [p] with x t <;> rw [t]
noncomputable abbrev EqualIntegrals := @remarks_11_25_integrals

theorem remarks_11_25_ae (P : X → Prop) : (∀ᵐ x ∂μ, P x) ↔ μ {x | ¬ P x} = 0 := ae_iff
noncomputable abbrev AlmostEverywhere := @remarks_11_25_ae

theorem remarks_11_25_finite (h : L μ f) : ∀ᵐ x ∂μ, ∃ y : ℝ, f x = y := by
  filter_upwards [helper_integrable_finite h] with x t
  exact ⟨_,(EReal.coe_toReal t.1 t.2).symm⟩
noncomputable abbrev FiniteAlmostEverywhere := @remarks_11_25_finite

theorem theorem_11_26 (h : L μ f) :
    L μ (fun x => max (f x) (-f x)) ∧
    max (J μ f) (-J μ f) ≤ J μ (fun x => max (f x) (-f x)) := by
  obtain ⟨m,u,i,p⟩ := definition_11_22_bridge.mp h
  have e : (fun x => max (f x) (-f x)) =ᵐ[μ] fun x => (↑|u x| : EReal) := by
    filter_upwards [p] with x t
    rw [t,abs_eq_max_neg]
    rcases le_total (u x) (-u x) with a|a
    · rw [max_eq_right a,EReal.coe_neg,max_eq_right (by exact_mod_cast a)]
    · rw [max_eq_left a,max_eq_left (by exact_mod_cast a)]
  refine ⟨definition_11_22_bridge.mpr ⟨theorem_11_16 m,_,i.abs,e⟩,?_⟩
  rw [helper_signed_real i p,helper_signed_real i.abs e,← EReal.coe_neg,max_le_iff,
    EReal.coe_le_coe_iff,EReal.coe_le_coe_iff,← max_le_iff,← abs_eq_max_neg]
  exact abs_integral_le_integral_abs
noncomputable abbrev AbsoluteIntegral := @theorem_11_26

theorem theorem_11_24_approx (μ : Measure X) (f : X → ℝ≥0∞) (A B : Set X)
    (a : (∫⁻ x in A, f x ∂μ) ≠ ∞) (b : (∫⁻ x in B, f x ∂μ) ≠ ∞)
    {ε : ℝ≥0∞} (p : 0 < ε) :
    ∃ s : SimpleFunc X ℝ≥0, (∀ x, ↑(s x) ≤ f x) ∧
      (∫⁻ x in A, f x ∂μ) ≤ (∫⁻ x in A, ↑(s x) ∂μ) + ε ∧
      (∫⁻ x in B, f x ∂μ) ≤ (∫⁻ x in B, ↑(s x) ∂μ) + ε := by
  have aux (ν : Measure X) (n : (∫⁻ x, f x ∂ν) ≠ ∞) :
      ∃ s : SimpleFunc X ℝ≥0, (∀ x, ↑(s x) ≤ f x) ∧
        (∫⁻ x, f x ∂ν) ≤ (∫⁻ x, ↑(s x) ∂ν) + ε := by
    by_cases h : (∫⁻ x, f x ∂ν) ≤ ε
    · exact ⟨0,fun x => by simp,h.trans le_add_self⟩
    have t := ENNReal.sub_lt_self n (p.trans (lt_of_not_ge h)).ne' p.ne'
    nth_rw 2 [lintegral_eq_nnreal] at t
    obtain ⟨s,u⟩ := lt_iSup_iff.mp t
    obtain ⟨l,r⟩ := lt_iSup_iff.mp u
    refine ⟨s,l,tsub_le_iff_right.mp (r.le.trans ?_)⟩
    exact (SimpleFunc.lintegral_eq_lintegral _ _).symm.le
  obtain ⟨s,l,u⟩ := aux _ a
  obtain ⟨t,r,v⟩ := aux _ b
  refine ⟨s ⊔ t,fun x => ?_,u.trans (add_le_add_left (lintegral_mono fun x => ?_) _),
    v.trans (add_le_add_left (lintegral_mono fun x => ?_) _)⟩
  · simp [sup_le_iff,l x,r x]
  · exact ENNReal.coe_le_coe.mpr ((show s ≤ s ⊔ t from le_sup_left) x)
  · exact ENNReal.coe_le_coe.mpr ((show t ≤ s ⊔ t from le_sup_right) x)
noncomputable abbrev SimultaneousApproximation := @theorem_11_24_approx

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
