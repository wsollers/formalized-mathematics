import Laures.ABasicCourseInTopology.Chapter02.Products
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.DenselyOrdered

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter02
open Topology Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def exercise_2_2_30 (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] : (X × Y) × Z ≃ₜ X × Y × Z := Homeomorph.prodAssoc X Y Z
abbrev ReassociateProduct := @exercise_2_2_30

theorem exercise_2_2_31 :
    ¬ IsOpen (univ.pi (fun _ : Icc (0 : ℝ) 1 => Ioo (0 : ℝ) 1)) := by
  classical
  letI : Infinite (Icc (0 : ℝ) 1) := Icc.infinite zero_lt_one
  intro h
  obtain ⟨I,U,hU,hsub⟩ := isOpen_pi_iff.mp h (fun _ => 1/2)
    (fun _ _ => by constructor <;> norm_num)
  obtain ⟨x,hx⟩ := Infinite.exists_notMem_finset I
  let g : IntervalFunctions := fun y => if y = x then 0 else 1/2
  have hg : g ∈ (I : Set _).pi U := by
    intro y hy
    have hne : y ≠ x := fun e => hx (e ▸ hy)
    simpa [g,hne] using (hU y hy).2
  have := hsub hg x (mem_univ _)
  simp [g] at this
abbrev OpenBoxNotProductOpen := exercise_2_2_31

theorem exercise_2_2_32 {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]
    (M : ∀ i, Set (A i)) :
    univ.pi (fun i => closure (M i)) = closure (univ.pi M) :=
  (closure_pi_set univ M).symm
abbrev ProductClosure := @exercise_2_2_32

theorem exercise_2_2_33_closed : ¬ IsClosedMap (Prod.snd : ℝ × ℝ → ℝ) := by
  let H : Set (ℝ × ℝ) := {p | p.1 * p.2 = 1}
  have hc : IsClosed H := isClosed_eq (continuous_fst.mul continuous_snd) continuous_const
  have him : Prod.snd '' H = ({0}ᶜ : Set ℝ) := by
    ext y
    constructor
    · rintro ⟨⟨x,y⟩,h,rfl⟩
      change x * y = 1 at h
      exact fun hy => by rw [show y = 0 from hy, mul_zero] at h; exact zero_ne_one h
    · intro hy
      exact ⟨(y⁻¹,y),inv_mul_cancel₀ hy,rfl⟩
  intro h
  have hh := h H hc
  rw [him] at hh
  exact not_isOpen_singleton (0 : ℝ) (by simpa using hh.isOpen_compl)
abbrev ProjectionNotAlwaysClosed := exercise_2_2_33_closed

theorem exercise_2_2_33_open : IsOpenMap (Prod.snd : X × Y → Y) := isOpenMap_snd
abbrev ProjectionAlwaysOpen := @exercise_2_2_33_open

theorem exercise_2_2_34 :
    ∃ F G : Set ℝ, frontier (F ×ˢ G) ≠ frontier F ×ˢ G ∪ F ×ˢ frontier G := by
  refine ⟨Ioi 0,Ioi 0,fun h => ?_⟩
  have hz := Set.ext_iff.mp h (0,0)
  simp [frontier_prod_eq,frontier_Ioi,closure_Ioi] at hz
abbrev MissingBoundaryCorner := exercise_2_2_34

theorem exercise_2_2_34_formula (F : Set X) (G : Set Y) :
    frontier (F ×ˢ G) = closure F ×ˢ frontier G ∪ frontier F ×ˢ closure G :=
  frontier_prod_eq F G
abbrev BoundaryWithClosures := @exercise_2_2_34_formula

private theorem oneSide (f : ℝ → ℝ) (hf : Continuous f) (hz : ∀ t, f t ≠ 0)
    (a b : ℝ) : 0 < f a ↔ 0 < f b := by
  have forward (s t : ℝ) (h : 0 < f s) : 0 < f t := by
    by_contra! ht
    obtain ⟨u,hu⟩ := intermediate_value_univ t s hf (show (0 : ℝ) ∈ Icc (f t) (f s) from
      ⟨ht,h.le⟩)
    exact hz u hu
  exact ⟨forward a b,forward b a⟩

theorem exercise_2_2_35 (e : ℝ ≃ₜ X × Y) : Nonempty (Unique X) ∨ Nonempty (Unique Y) := by
  letI : Nonempty X := ⟨(e 0).1⟩
  letI : Nonempty Y := ⟨(e 0).2⟩
  rcases subsingleton_or_nontrivial X with h|h
  · exact Or.inl ⟨⟨⟨(e 0).1⟩,fun _ => Subsingleton.elim _ _⟩⟩
  rcases subsingleton_or_nontrivial Y with h'|h'
  · exact Or.inr ⟨⟨⟨(e 0).2⟩,fun _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨x,hx⟩ := exists_ne (e 0).1
  obtain ⟨y,hy⟩ := exists_ne (e 0).2
  have row (u : X) (hu : u ≠ (e 0).1) (v w : Y) :
      0 < e.symm (u,v) ↔ 0 < e.symm (u,w) := by
    have H := oneSide (fun t => e.symm (u,(e t).2))
      (e.symm.continuous.comp (continuous_const.prodMk e.continuous.snd))
      (fun t ht => hu (congrArg Prod.fst (e.symm_apply_eq.mp ht))) (e.symm (u,v)) (e.symm (u,w))
    simpa using H
  have col (v : Y) (hv : v ≠ (e 0).2) (u w : X) :
      0 < e.symm (u,v) ↔ 0 < e.symm (w,v) := by
    have H := oneSide (fun t => e.symm ((e t).1,v))
      (e.symm.continuous.comp (e.continuous.fst.prodMk continuous_const))
      (fun t ht => hv (congrArg Prod.snd (e.symm_apply_eq.mp ht))) (e.symm (u,v)) (e.symm (w,v))
    simpa using H
  have side (t : ℝ) (ht : t ≠ 0) : 0 < t ↔ 0 < e.symm (x,y) := by
    have H : 0 < e.symm ((e t).1,(e t).2) ↔ 0 < e.symm (x,y) := by
      by_cases hu : (e t).1 = (e 0).1
      · have hv : (e t).2 ≠ (e 0).2 := fun h => ht (e.injective (Prod.ext hu h))
        exact (col _ hv _ x).trans (row _ hx _ y)
      · exact (row _ hu _ y).trans (col _ hy _ x)
    simpa using H
  have hc := (side 1 one_ne_zero).trans (side (-1) (by norm_num)).symm
  norm_num at hc
abbrev RealLineIsPrime := @exercise_2_2_35

end Laures.ABasicCourseInTopology.Chapter02
