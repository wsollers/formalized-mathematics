import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.RegularContent
import Mathlib.MeasureTheory.OuterMeasure.OfFunction

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

open scoped ENNReal
variable [NeZero n]

variable {μ : Set (R n) → ℝ≥0∞}
local notation "Reg" => definition_11_5

theorem helper_content_zero (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) : μ ∅ = 0 := by
  have a := (helper_box_semiring n).isSetRing_supClosure.empty_mem
  have e := h.1 a a (by simp)
  rw [union_self] at e
  exact (ENNReal.add_right_inj (f _ a)).mp (by rw [add_zero]; exact e.symm)
noncomputable abbrev RegularEmptyContent := @helper_content_zero

def helper_cover_cost (μ : Set (R n) → ℝ≥0∞) (A : Set (R n)) := by
  classical
  exact if A ∈ E n ∧ IsOpen A then μ A else ∞
noncomputable abbrev OpenBoxCoverCost := @helper_cover_cost

theorem helper_cost_open (μ : Set (R n) → ℝ≥0∞) (a : A ∈ E n ∧ IsOpen A) :
    helper_cover_cost μ A = μ A := by simp [helper_cover_cost,a]
noncomputable abbrev ElementaryCoverCost := @helper_cost_open

def definition_11_7 (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) : OuterMeasure (R n) :=
  OuterMeasure.ofFunction (helper_cover_cost μ)
    ((helper_cost_open μ ⟨(helper_box_semiring n).isSetRing_supClosure.empty_mem,isOpen_empty⟩).trans
      (helper_content_zero h f))
noncomputable abbrev OuterContent := @definition_11_7
local notation "M" => definition_11_7

theorem definition_11_7_inf (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) (A : Set (R n)) :
    M h f A = ⨅ (t : ℕ → Set (R n)) (_ : ∀ i, t i ∈ E n ∧ IsOpen (t i))
      (_ : A ⊆ ⋃ i, t i), ∑' i, μ (t i) := by
  unfold definition_11_7
  rw [OuterMeasure.ofFunction_eq_iInf_mem (helper_cover_cost μ) _ (P := fun A => A ∈ E n ∧ IsOpen A)
    (fun A a => by simp [helper_cover_cost,a])]
  refine iInf_congr fun t => iInf_congr fun u => iInf_congr fun _ => ?_
  exact tsum_congr fun i => helper_cost_open μ (u i)
noncomputable abbrev OpenElementaryCoverInfimum := @definition_11_7_inf

theorem definition_11_7_mono (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) (s : A ⊆ B) :
    0 ≤ M h f A ∧ M h f A ≤ M h f B := ⟨bot_le,measure_mono s⟩
noncomputable abbrev OuterContentMonotone := @definition_11_7_mono

theorem helper_content_mono (h : Reg n μ) (a : A ∈ E n) (b : B ∈ E n)
    (s : A ⊆ B) : μ A ≤ μ B := by
  have d := h.1 (((definition_11_4_ring n).1 b a).2) a disjoint_sdiff_left
  rw [sdiff_union_of_subset s] at d
  exact d.symm ▸ le_add_self
noncomputable abbrev MonotoneElementaryContent := @helper_content_mono

theorem helper_content_cover (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞)
    {t : ℕ → Set (R n)} (a : ∀ i, t i ∈ E n) (F : Finset ℕ) :
    μ (⋃ i ∈ F, t i) ≤ ∑ i ∈ F, μ (t i) := by
  have r := (helper_box_semiring n).isSetRing_supClosure
  induction F using Finset.induction with
  | empty => simp [helper_content_zero h f]
  | @insert i F hi ih =>
    have b := r.biUnion_mem (s := t) F (fun j _ => a j)
    have c := r.sdiff_mem (a i) b
    have e := h.1 c b disjoint_sdiff_left
    rw [sdiff_union_self] at e
    rw [Finset.set_biUnion_insert,Finset.sum_insert hi,e]
    exact add_le_add (helper_content_mono h c (a i) sdiff_subset) ih
noncomputable abbrev ElementaryFiniteCoverBound := @helper_content_cover

theorem theorem_11_8 (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) (a : A ∈ E n) :
    M h f A = μ A := by
  apply le_antisymm
  · apply ENNReal.le_of_forall_pos_le_add
    intro ε p _
    obtain ⟨_,_,G,b,_,o,_,l,u,_⟩ := h.2 A a ε (by positivity)
    refine (measure_mono l : M h f A ≤ M h f G).trans ?_
    unfold definition_11_7
    exact (OuterMeasure.ofFunction_le _).trans ((helper_cost_open μ ⟨b,o⟩).le.trans u)
  rw [definition_11_7_inf]
  refine le_iInf fun t => le_iInf fun b => le_iInf fun l => ?_
  apply ENNReal.le_of_forall_pos_le_add
  intro ε p _
  obtain ⟨K,k,_,_,c,_,s,_,_,u⟩ := h.2 A a ε (by positivity)
  obtain ⟨v,w,j⟩ := helper_elementary_bounds k
  obtain ⟨F,q⟩ := (isCompact_Icc.of_isClosed_subset c j).elim_finite_subcover t
    (fun i => (b i).2) (s.trans l)
  have r := (helper_box_semiring n).isSetRing_supClosure.biUnion_mem (s := t) F
    (fun i _ => (b i).1)
  exact u.trans (add_le_add ((helper_content_mono h k r q).trans
    ((helper_content_cover h f (fun i => (b i).1) F).trans (ENNReal.sum_le_tsum _))) le_rfl)
noncomputable abbrev OuterExtension := @theorem_11_8

theorem theorem_11_8_b (h : Reg n μ) (f : ∀ A ∈ E n, μ A ≠ ∞) (t : ℕ → Set (R n)) :
    M h f (⋃ i, t i) ≤ ∑' i, M h f (t i) := measure_iUnion_le _
noncomputable abbrev OuterSubadditivity := @theorem_11_8_b

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
