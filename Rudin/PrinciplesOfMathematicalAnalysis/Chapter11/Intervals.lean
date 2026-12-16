import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.SetFunctions
import Mathlib.Order.UpperLower.Closure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

def helper_box (s : Fin n → Set ℝ) : Set (R n) := Set.univ.pi s
noncomputable abbrev CoordinateBox := @helper_box

def definition_11_4 (n : ℕ) : Set (Set (R n)) :=
  {A | ∃ s : Fin n → Set ℝ, (∀ i, BddBelow (s i) ∧ BddAbove (s i) ∧ (s i).OrdConnected) ∧
    A = helper_box s}
noncomputable abbrev EuclideanInterval := @definition_11_4

def definition_11_4_elementary (n : ℕ) := supClosure (definition_11_4 n)
noncomputable abbrev ElementarySet := @definition_11_4_elementary

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

theorem definition_11_4_endpoints {s : Set ℝ} :
    (BddBelow s ∧ BddAbove s ∧ s.OrdConnected) ↔
    ∃ a b : ℝ, a ≤ b ∧ s ∈ ({Icc a b,Ico a b,Ioc a b,Ioo a b} : Set (Set ℝ)) := by
  constructor
  · rintro ⟨l,u,h⟩
    rcases s.eq_empty_or_nonempty with rfl|m
    · exact ⟨0,0,le_rfl,by simp⟩
    have c : IsConnected s := ⟨m,isPreconnected_iff_ordConnected.mpr h⟩
    exact ⟨_,_,csInf_le_csSup m l u,mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset
      (c.Ioo_csInf_csSup_subset l u) (subset_Icc_csInf_csSup l u)⟩
  rintro ⟨a,b,_,m⟩
  simp only [mem_insert_iff,mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨bddBelow_Icc,bddAbove_Icc,ordConnected_Icc⟩
  · exact ⟨bddBelow_Ico,bddAbove_Ico,ordConnected_Ico⟩
  · exact ⟨bddBelow_Ioc,bddAbove_Ioc,ordConnected_Ioc⟩
  exact ⟨bddBelow_Ioo,bddAbove_Ioo,ordConnected_Ioo⟩
noncomputable abbrev FourEndpointChoices := @definition_11_4_endpoints

theorem helper_box_mem {s : Fin n → Set ℝ} {x : R n} : x ∈ Box s ↔ ∀ i, x i ∈ s i := by
  simp [helper_box]
noncomputable abbrev BoxMembership := @helper_box_mem

theorem helper_box_inter (a : A ∈ I n) (b : B ∈ I n) : A ∩ B ∈ I n := by
  obtain ⟨s,h,rfl⟩ := a
  obtain ⟨t,k,rfl⟩ := b
  refine ⟨fun i => s i ∩ t i,fun i => ⟨(h i).1.mono inter_subset_left,
    (h i).2.1.mono inter_subset_left,(h i).2.2.inter (k i).2.2⟩,?_⟩
  ext; simp [helper_box_mem,forall_and]
noncomputable abbrev BoxIntersection := @helper_box_inter

theorem helper_box_cut (a : A ∈ I n) (i : Fin n) {u : Set ℝ} (h : u.OrdConnected) :
    A ∩ {x | x i ∈ u} ∈ I n := by
  obtain ⟨s,k,rfl⟩ := a
  refine ⟨Function.update s i (s i ∩ u),?_,?_⟩
  · intro j
    by_cases l : j = i
    · subst j
      rw [Function.update_self]
      exact ⟨(k i).1.mono inter_subset_left,(k i).2.1.mono inter_subset_left,(k i).2.2.inter h⟩
    rw [Function.update_of_ne l];exact k j
  ext x
  simp only [mem_inter_iff,helper_box_mem,mem_setOf_eq]
  constructor
  · rintro ⟨b,c⟩ j
    by_cases l : j = i
    · subst j; rw [Function.update_self];exact ⟨b i,c⟩
    rw [Function.update_of_ne l]; exact b j
  intro b
  have c := b i
  rw [Function.update_self] at c
  refine ⟨fun j => ?_,c.2⟩
  by_cases l : j = i
  · subst j; exact c.1
  simpa [l] using b j
noncomputable abbrev BoxCoordinateCut := @helper_box_cut

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
