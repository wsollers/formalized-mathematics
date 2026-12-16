import Rudin.PrinciplesOfMathematicalAnalysis.Chapter11.Intervals

namespace Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
open Filter Topology Set
noncomputable section

open MeasureTheory Set
local notation "R" n:max => Fin n → ℝ
variable {n : ℕ} {A B : Set (R n)}

local notation "I" => definition_11_4
local notation "E" => definition_11_4_elementary
local notation "Box" => helper_box

theorem helper_box_partition {ι : Type*} (U : ι → Set (R n))
    (h : ∀ i A, A ∈ I n → A ∩ U i ∈ I n ∧ A \ U i ∈ I n)
    (F : Finset ι) (a : A ∈ I n) :
    ∃ P : Finset (Set (R n)), ↑P ⊆ I n ∧ PairwiseDisjoint (P : Set (Set (R n))) id ∧
      A \ (⋂ i ∈ F, U i) = ⋃₀ P := by
  classical
  induction F using Finset.induction generalizing A with
  | empty => exact ⟨∅,by simp,by simp,by simp⟩
  | @insert i F hi ih =>
    obtain ⟨P,w,p,q⟩ := ih (h i A a).1
    refine ⟨insert (A \ U i) P,?_,?_,?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset (h i A a).2 w
    · rw [Finset.coe_insert,pairwiseDisjoint_insert]
      refine ⟨p,fun B hb _ => disjoint_left.mpr fun x hx hy => ?_⟩
      have e : x ∈ ⋃₀ P := ⟨B,hb,hy⟩
      rw [← q] at e
      exact hx.2 e.1.2
    rw [Finset.coe_insert,sUnion_insert,← q]
    ext x
    simp only [Set.mem_sdiff,mem_iInter,Finset.mem_insert,mem_union,mem_inter_iff]
    constructor
    · rintro ⟨hx,l⟩
      by_cases u : x ∈ U i
      · exact Or.inr ⟨⟨hx,u⟩,fun e => l fun j hj => hj.elim (fun r => r.symm ▸ u) (e j)⟩
      exact Or.inl ⟨hx,u⟩
    rintro (⟨a,b⟩|⟨⟨a,_⟩,b⟩)
    · exact ⟨a,fun e => b (e i (Or.inl rfl))⟩
    exact ⟨a,fun e => b fun j hj => e j (Or.inr hj)⟩
noncomputable abbrev PartitionByCoordinateCuts := @helper_box_partition

theorem helper_box_semiring (n : ℕ) [NeZero n] : IsSetSemiring (I n) := by
  refine ⟨?_,fun _ a _ b => helper_box_inter a b,?_⟩
  · refine ⟨fun _ => ∅,fun _ => definition_11_4_endpoints.mpr ⟨0,0,le_rfl,by simp⟩,?_⟩
    ext x; simp [helper_box_mem]
  rintro A a _ ⟨s,h,rfl⟩
  let V := fun j : Fin n × Bool => if j.2 then (upperClosure (s j.1) : Set ℝ)
    else (lowerClosure (s j.1) : Set ℝ)
  let U := fun j : Fin n × Bool => {x : R n | x j.1 ∈ V j}
  have c (j) : (V j).OrdConnected ∧ (V j)ᶜ.OrdConnected := by
    unfold V
    split
    · have u : IsUpperSet (upperClosure (s j.1) : Set ℝ) := (upperClosure _).2
      exact ⟨u.ordConnected,u.compl.ordConnected⟩
    have u : IsLowerSet (lowerClosure (s j.1) : Set ℝ) := (lowerClosure _).2
    exact ⟨u.ordConnected,u.compl.ordConnected⟩
  have e : Box s = ⋂ i ∈ Finset.univ, U i := by
    ext x
    simp only [helper_box_mem,mem_iInter,Finset.mem_univ,forall_const,Prod.forall,Bool.forall_bool,
      U,mem_setOf_eq,V,Bool.false_eq_true,↓reduceIte]
    apply forall_congr'
    intro i
    rw [and_comm,← mem_inter_iff,(h i).2.2.upperClosure_inter_lowerClosure]
  rw [e]
  exact helper_box_partition U (fun j _ b => ⟨helper_box_cut b _ (c j).1,
    helper_box_cut b _ (c j).2⟩) _ a
noncomputable abbrev IntervalSemiring := @helper_box_semiring

theorem definition_11_4_disjoint [NeZero n] (a : A ∈ E n) :
    ∃ P : Finpartition A, ↑P.parts ⊆ I n :=
  (helper_box_semiring n).mem_supClosure_iff.mp a
noncomputable abbrev ElementaryDisjointDecomposition := @definition_11_4_disjoint

end
end Rudin.PrinciplesOfMathematicalAnalysis.Chapter11
