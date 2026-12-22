import Laures.ABasicCourseInTopology.Chapter01.ClosedSets
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Tactic.Ring

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set Filter Topology

theorem exercise_1_3_15_a :
    frontier {p : Plane | 0 < p.1 ∧ p.2 ≠ 0} =
      {p | p.1 = 0 ∨ (0 < p.1 ∧ p.2 = 0)} := by
  change frontier (Ioi (0 : ℝ) ×ˢ ({0} : Set ℝ)ᶜ) = _
  rw [(isOpen_Ioi.prod isClosed_singleton.isOpen_compl).frontier_eq, closure_prod_eq,
    closure_Ioi, closure_compl_singleton]
  ext p
  simp only [Set.mem_sdiff, mem_prod, mem_Ici, mem_univ, mem_Ioi, mem_compl_iff,
    mem_singleton_iff, mem_setOf_eq]
  grind
abbrev SlitHalfPlaneBoundary := exercise_1_3_15_a

def saddle (p : Plane) := p.1^2 - p.2^2

private theorem saddle_cont : Continuous saddle := by unfold saddle; fun_prop

private theorem pushSquare (a : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ b : ℝ, dist a b < r ∧ a^2 < b^2 := by
  by_cases ha : 0 ≤ a
  · refine ⟨a+r/2, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · nlinarith [mul_nonneg ha hr.le, sq_pos_of_pos hr]
  · refine ⟨a-r/2, ?_, ?_⟩
    · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    · nlinarith [mul_neg_of_neg_of_pos (lt_of_not_ge ha) hr, sq_pos_of_pos hr]

theorem exercise_1_3_15_b :
    frontier {p : Plane | 0 ≤ p.1^2 - p.2^2 ∧ p.1^2 - p.2^2 < 1} =
      {p | p.1^2 - p.2^2 = 0 ∨ p.1^2 - p.2^2 = 1} := by
  let S := saddle ⁻¹' Ico 0 1
  change frontier S = {p | saddle p = 0 ∨ saddle p = 1}
  ext p
  constructor
  · intro h
    have hc : closure S ⊆ saddle ⁻¹' Icc 0 1 :=
      closure_minimal (preimage_mono Ico_subset_Icc_self) (isClosed_Icc.preimage saddle_cont)
    have hp : saddle p ∈ Icc 0 1 := hc h.1
    change saddle p = 0 ∨ saddle p = 1
    by_contra! hn
    have hi : saddle p ∈ Ioo 0 1 :=
      ⟨lt_of_le_of_ne hp.1 hn.1.symm, lt_of_le_of_ne hp.2 hn.2⟩
    exact h.2 (interior_maximal (show saddle ⁻¹' Ioo 0 1 ⊆ S from preimage_mono Ioo_subset_Ico_self)
      (isOpen_Ioo.preimage saddle_cont) hi)
  rw [frontier_eq_closure_inter_closure]
  rintro (hp | hp)
  · refine ⟨subset_closure (show saddle p ∈ Ico 0 1 by simp [hp]), Metric.mem_closure_iff.mpr ?_⟩
    intro ε hε
    obtain ⟨b,hb,hs⟩ := pushSquare p.2 hε
    refine ⟨(p.1,b), fun hm => ?_, ?_⟩
    · have h : 0 ≤ p.1^2 - b^2 := hm.1
      unfold saddle at hp
      linarith
    · rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa using hε,hb⟩
  · refine ⟨Metric.mem_closure_iff.mpr ?_, subset_closure (fun hm => not_lt.mpr hp.ge hm.2)⟩
    intro ε hε
    obtain ⟨δ,hδ,hd⟩ := Metric.continuous_iff.mp saddle_cont p 1 one_pos
    obtain ⟨b,hb,hs⟩ := pushSquare p.2 (lt_min hε hδ)
    have hnear : dist (p.1,b) p < min ε δ := by
      rw [Prod.dist_eq, max_lt_iff, dist_comm b]
      exact ⟨by simpa using lt_min hε hδ,hb⟩
    have hv := hd _ (lt_min_iff.mp hnear).2
    rw [Real.dist_eq, hp, abs_lt] at hv
    refine ⟨(p.1,b), ⟨by linarith [hv.1], ?_⟩, (dist_comm _ _).trans_lt (lt_min_iff.mp hnear).1⟩
    change p.1^2 - b^2 < 1
    unfold saddle at hp
    linarith
abbrev HyperbolicStripBoundary := exercise_1_3_15_b

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem exercise_1_3_16 {A B : Set X} (ha : IsClosed A) (hb : IsClosed B)
    (hab : A ∪ B = univ) (f : A → Y) (g : B → Y) (hf : Continuous f) (hg : Continuous g)
    (agree : ∀ x (hx : x ∈ A) (hy : x ∈ B), f ⟨x,hx⟩ = g ⟨x,hy⟩) :
    ∃! h : X → Y, Continuous h ∧ A.restrict h = f ∧ B.restrict h = g := by
  classical
  have cover (x : X) : x ∈ A ∨ x ∈ B := show x ∈ A ∪ B by rw [hab]; trivial
  let h (x : X) := if hx : x ∈ A then f ⟨x,hx⟩ else g ⟨x,(cover x).resolve_left hx⟩
  have ha' : A.restrict h = f := by
    funext x
    simp [restrict,h,x.property]
  have hb' : B.restrict h = g := by
    funext x
    by_cases hx : x.val ∈ A
    · simpa [restrict,h,hx] using agree x.val hx x.property
    · simp [restrict,h,hx]
  refine ⟨h,⟨?_,ha',hb'⟩,?_⟩
  · rw [← continuousOn_univ, ← hab, continuousOn_union_iff_of_isClosed ha hb,
      continuousOn_iff_continuous_restrict, continuousOn_iff_continuous_restrict, ha', hb']
    exact ⟨hf,hg⟩
  · rintro k ⟨_,ka,kb⟩
    funext x
    rcases cover x with hx|hx
    · exact congrFun (ka.trans ha'.symm) ⟨x,hx⟩
    · exact congrFun (kb.trans hb'.symm) ⟨x,hx⟩
abbrev TwoClosedPieces := @exercise_1_3_16

def closeOutside (A : Set X) := closure Aᶜ

theorem exercise_1_3_17_closed (A : Set X) : IsClosed (closeOutside A) := isClosed_closure
abbrev ClosedExterior := @exercise_1_3_17_closed

theorem exercise_1_3_17 {A : Set X} (h : IsClosed A) :
    closeOutside (closeOutside (closeOutside A)) = closeOutside A := by
  have h₁ : closeOutside (closeOutside A) ⊆ A := by
    simpa only [closeOutside, ← interior_eq_compl_closure_compl] using h.closure_interior_subset
  apply subset_antisymm
  · exact closure_minimal (compl_subset_comm.mpr
      (subset_closure (s := (closeOutside A)ᶜ))) isClosed_closure
  · exact closure_mono (compl_subset_compl.mpr h₁)
abbrev TripleExterior := @exercise_1_3_17

theorem exercise_1_3_19 (X : Type*) (h : Set X → Set X)
    (he : h ∅ = ∅) (hext : ∀ A, A ⊆ h A) (hi : ∀ A, h (h A) = h A)
    (hu : ∀ A B, h (A ∪ B) = h A ∪ h B) :
    ∃! t : TopologicalSpace X, ∀ S, @closure X t S = h S := by
  have mono : Monotone h := by
    intro A B hab
    have eq := hu A B
    rw [union_eq_self_of_subset_left hab] at eq
    exact subset_union_left.trans eq.symm.subset
  let C := {A | h A = A}
  have inter (S : Set (Set X)) (hs : S ⊆ C) : ⋂₀ S ∈ C := by
    apply subset_antisymm _ (hext _)
    intro x hx U hU
    have hsub : h (⋂₀ S) ⊆ h U := mono (sInter_subset_of_mem hU)
    exact (show h U = U from hs hU) ▸ hsub hx
  have union (A : Set X) (ha : A ∈ C) (B : Set X) (hb : B ∈ C) : A ∪ B ∈ C := by
    change h (A ∪ B) = A ∪ B
    rw [hu, show h A = A from ha, show h B = B from hb]
  let t := TopologicalSpace.ofClosed C he inter union
  letI := t
  have fixed (A : Set X) : IsClosed A ↔ h A = A := by
    rw [← isOpen_compl_iff]
    change h Aᶜᶜ = Aᶜᶜ ↔ h A = A
    rw [compl_compl]
  have eq (S : Set X) : closure S = h S := by
    refine subset_antisymm (closure_minimal (hext S) ((fixed _).mpr (hi S))) ?_
    exact (mono subset_closure).trans ((fixed _).mp isClosed_closure).subset
  refine ⟨t,eq,fun t' ht => ?_⟩
  apply TopologicalSpace.ext_isClosed
  intro U
  simp only [← closure_eq_iff_isClosed, ht, eq]
abbrev UniqueTopologyOfClosure := exercise_1_3_19

theorem exercise_1_3_20 (f : X → Y) :
    Continuous f ↔ ∀ M, f '' closure M ⊆ closure (f '' M) :=
  continuous_iff_image_closure_subset_closure_image
abbrev ContinuityByImageClosure := @exercise_1_3_20

end Laures.ABasicCourseInTopology.Chapter01
