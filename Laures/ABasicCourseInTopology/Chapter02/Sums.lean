import Laures.ABasicCourseInTopology.Chapter02.Pullback
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology TopologicalSpace Set
universe u v w

section Family
variable {M : Type u} {ι : Type v} {A : ι → Type w} [tA : ∀ i, TopologicalSpace (A i)]

abbrev definition_2_3_1 (f : ∀ i, A i → M) := ⨆ i, coinduced (f i) (tA i)
abbrev FamilyCoinduced := @definition_2_3_1

theorem p038_l08 (f : ∀ i, A i → M) (U : Set M) :
    IsOpen[FamilyCoinduced f] U ↔ ∀ i, IsOpen (f i ⁻¹' U) := isOpen_iSup_iff
abbrev FinalOpenTest := @p038_l08

theorem p038_l14 (f : ∀ i, A i → M) (t : TopologicalSpace M) :
    FamilyCoinduced f ≤ t ↔ ∀ i, Continuous[tA i,t] (f i) := by
  simp only [FamilyCoinduced, definition_2_3_1, iSup_le_iff, continuous_iff_coinduced_le]
abbrev FinestForFamily := @p038_l14

theorem final_test (f : ∀ i, A i → M) {T : Type*} (s : TopologicalSpace T) (g : M → T) :
    Continuous[FamilyCoinduced f,s] g ↔ ∀ i, Continuous[tA i,s] (g ∘ f i) := by
  simp only [FamilyCoinduced, definition_2_3_1, continuous_iSup_dom, continuous_coinduced_dom]

theorem theorem_2_3_2 (f : ∀ i, A i → M) (t : TopologicalSpace M) :
    t = FamilyCoinduced f ↔ ∀ (T : Type u) (s : TopologicalSpace T) (g : M → T),
      Continuous[t,s] g ↔ ∀ i, Continuous[tA i,s] (g ∘ f i) := by
  constructor
  · rintro rfl T s g
    exact final_test f s g
  · intro h
    have tests (s : TopologicalSpace M) : t ≤ s ↔ FamilyCoinduced f ≤ s :=
      continuous_id_iff_le.symm.trans ((h M s id).trans
        ((final_test f s id).symm.trans continuous_id_iff_le))
    exact le_antisymm ((tests _).mpr le_rfl) ((tests t).mp le_rfl)
abbrev FinalUniversalProperty := @theorem_2_3_2

theorem definition_2_3_3 (A : ι → Type w) [∀ i, TopologicalSpace (A i)] :
    (inferInstance : TopologicalSpace (Σ i, A i)) =
      FamilyCoinduced (A := A) (fun i => Sigma.mk i) := rfl
abbrev DisjointUnionTopology := @definition_2_3_3

theorem p039_l24 (A : ι → Type w) :
    Pairwise (fun i j => Disjoint (range (@Sigma.mk ι A i)) (range (@Sigma.mk ι A j))) ∧
      (⋃ i, range (@Sigma.mk ι A i)) = univ := by
  constructor
  · intro i j hij
    apply Set.disjoint_left.mpr
    rintro _ ⟨a,rfl⟩ ⟨b,e⟩
    exact hij (congrArg Sigma.fst e.symm)
  · exact eq_univ_of_forall fun ⟨i,a⟩ => mem_iUnion.mpr ⟨i,a,rfl⟩
abbrev SummandPartition := @p039_l24

theorem p039_l27 (s : Set (Sigma A)) :
    IsOpen s ↔ ∀ i, IsOpen (Sigma.mk i ⁻¹' s) := isOpen_sigma_iff
abbrev SummandOpenTest := @p039_l27

theorem p039_l30 (i : ι) : IsOpenEmbedding (@Sigma.mk ι A i) := .sigmaMk
abbrev OpenSummandInclusions := @p039_l30

abbrev figure_2_5 := Σ _ : Fin 3, ↥(UnitSphere 1)
abbrev ThreeCircles := figure_2_5

theorem remark_2_3_5 {T : Type*} [TopologicalSpace T] (g : Sigma A → T) :
    Continuous g ↔ ∀ i, Continuous (g ∘ Sigma.mk i) := continuous_sigma_iff
abbrev SumUniversalProperty := @remark_2_3_5

def exercise_2_3_36 [TopologicalSpace ι] [DiscreteTopology ι] (A : ι → Type w)
    [∀ i, TopologicalSpace (A i)] [∀ i, Unique (A i)] : Sigma A ≃ₜ ι where
  toFun := Sigma.fst
  invFun i := ⟨i,default⟩
  left_inv := by
    rintro ⟨i,x⟩
    exact congrArg (Sigma.mk i) (Subsingleton.elim _ x)
  right_inv _ := rfl
  continuous_toFun := continuous_sigma fun _ => continuous_const
  continuous_invFun := continuous_of_discreteTopology
abbrev SumOfPoints := @exercise_2_3_36
end Family

def example_2_3_4 :
    (↥(Icc (0 : ℝ) 1) ⊕ ↥(Ioo (2 : ℝ) 3)) ≃ₜ ↥(Icc (0 : ℝ) 1 ∪ Ioo 2 3) := by
  let a : Icc (0 : ℝ) 1 → ℝ := Subtype.val
  let b : Ioo (2 : ℝ) 3 → ℝ := Subtype.val
  have ha : IsEmbedding a := .subtypeVal
  have hb : IsEmbedding b := .subtypeVal
  have h : IsEmbedding (Sum.elim a b) := by
    apply ha.sumElim hb
    · simp only [a,b,Subtype.range_coe,isClosed_Icc.closure_eq]
      exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2,hy.1]
    · simp only [a,b,Subtype.range_coe,closure_Ioo (show (2 : ℝ) ≠ 3 by norm_num)]
      exact Set.disjoint_left.mpr fun _ hx hy => by linarith [hx.2,hy.1]
  apply h.toHomeomorph.trans
  apply Homeomorph.setCongr
  ext x
  constructor
  · rintro ⟨u|v,rfl⟩
    · exact Or.inl u.property
    · exact Or.inr v.property
  · rintro (hx|hx)
    · exact ⟨Sum.inl ⟨x,hx⟩,rfl⟩
    · exact ⟨Sum.inr ⟨x,hx⟩,rfl⟩
abbrev SeparatedIntervals := example_2_3_4

def circleSquare : C(Circle,Circle) := ⟨fun z => z ^ 2,continuous_id.pow 2⟩

def exercise_2_3_37 : FiberProduct circleSquare circleSquare ≃ₜ (Circle ⊕ Circle) := by
  let a : Circle → FiberProduct circleSquare circleSquare := fun z => ⟨(z,z),rfl⟩
  let b : Circle → FiberProduct circleSquare circleSquare := fun z =>
    ⟨(z,-z), Circle.ext (by simp [circleSquare,neg_sq])⟩
  have ha : Continuous a := (continuous_id.prodMk continuous_id).subtype_mk _
  have hb : Continuous b := by
    have hn : Continuous (fun z : Circle => -z) :=
      (continuous_subtype_val.neg).subtype_mk _
    exact (continuous_id.prodMk hn).subtype_mk _
  have hi : Function.Injective (Sum.elim a b) := by
    have ia : Function.Injective a := fun _ _ h => congrArg (fun p => p.val.1) h
    have ib : Function.Injective b := fun _ _ h => congrArg (fun p => p.val.1) h
    refine ia.sumElim ib ?_
    intro z w hw
    have h : z = w := congrArg (fun p => p.val.1) hw
    subst w
    exact Circle.neg_ne_self z (congrArg (fun p => p.val.2) hw.symm)
  have hs : Function.Surjective (Sum.elim a b) := by
    rintro ⟨⟨z,w⟩,h⟩
    have he : (w : ℂ) ^ 2 = (z : ℂ) ^ 2 := congrArg (fun u : Circle => (u : ℂ)) h.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hw|hw
    · exact ⟨Sum.inl z, Subtype.ext (Prod.ext rfl (Circle.ext hw).symm)⟩
    · exact ⟨Sum.inr z, Subtype.ext (Prod.ext rfl (Circle.ext hw.symm))⟩
  have he := isHomeomorph_iff_continuous_bijective.mpr ⟨ha.sumElim hb,hi,hs⟩
  exact (he.homeomorph _).symm
abbrev SquaringPullbackTwoCopies := exercise_2_3_37

theorem exercise_2_3_38 :
    IsOpen {p : Σ _ : Icc (0 : ℝ) 1, ℝ | p.2 ∈ Ioo 0 1} :=
  isOpen_sigma_iff.mpr fun _ => isOpen_Ioo
abbrev SumOfOpenIntervals := exercise_2_3_38

end Laures.ABasicCourseInTopology.Chapter02
