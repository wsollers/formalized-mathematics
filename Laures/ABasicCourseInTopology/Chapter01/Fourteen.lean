import Laures.ABasicCourseInTopology.Chapter01.ClosedSets
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Card

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter01
open Set

inductive Reach (s : Set ℝ) : Set ℝ → Prop
  | start : Reach s s
  | close {t} : Reach s t → Reach s (closure t)
  | flip {t} : Reach s t → Reach s tᶜ

private theorem Reach.inside {s t} (h : Reach s t) : Reach s (interior t) := by
  rw [interior_eq_compl_closure_compl]
  exact h.flip.close.flip

private def seven (s : Set ℝ) : Fin 7 → Set ℝ :=
  ![s, closure s, interior s, closure (interior s), interior (closure s),
    closure (interior (closure s)), interior (closure (interior s))]

private def form (s : Set ℝ) (k : Fin 7 × Bool) : Set ℝ :=
  if k.2 then (seven s k.1)ᶜ else seven s k.1

private theorem normal (s : Set ℝ) : {t | Reach s t} = range (form s) := by
  ext t
  change Reach s t ↔ _
  constructor
  · intro h
    induction h with
    | start => exact ⟨(0,false),rfl⟩
    | flip _ ih =>
      obtain ⟨⟨i,b⟩,rfl⟩ := ih
      exact ⟨(i,!b), by cases b <;> simp [form]⟩
    | close _ ih =>
      obtain ⟨⟨i,b⟩,rfl⟩ := ih
      let nextC : Fin 7 → Fin 7 := ![1,1,3,3,5,5,3]
      let nextI : Fin 7 → Fin 7 := ![2,4,2,6,4,4,6]
      cases b
      · exact ⟨(nextC i,false), by fin_cases i <;> simp [form,nextC,seven]⟩
      · exact ⟨(nextI i,true), by fin_cases i <;> simp [form,nextI,seven,closure_compl]⟩
  · rintro ⟨⟨i,b⟩,rfl⟩
    have h : Reach s (seven s i) := by
      have hs : Reach s s := .start
      fin_cases i
      exacts [hs,hs.close,hs.inside,hs.inside.close,hs.close.inside,
        hs.close.inside.close,hs.inside.close.inside]
    cases b
    · exact h
    · exact h.flip

theorem exercise_1_3_18_bound (s : Set ℝ) : {t | Reach s t}.encard ≤ 14 := by
  rw [normal, ← image_univ]
  simpa using Set.encard_image_le (form s) univ
abbrev ClosureComplementBound := exercise_1_3_18_bound

private def gap := Ioo (0 : ℝ) 1 ∪ Ioo 1 2
private def dust := rationals ∩ Ioo 4 6
private def witness := (gap ∪ {3}) ∪ dust

private theorem gapClosed : closure gap = Icc 0 2 := by
  unfold gap
  rw [closure_union, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1),
    closure_Ioo (by norm_num : (1 : ℝ) ≠ 2), Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]

private theorem dustClosed : closure dust = Icc 4 6 := by
  have h : closure rationals ∩ Ioo 4 6 ⊆ closure dust := isOpen_Ioo.closure_inter
  rw [example_1_3_5_dense.closure_eq, univ_inter] at h
  have he := closure_Ioo (by norm_num : (4 : ℝ) ≠ 6)
  rw [← he]
  exact subset_antisymm (closure_mono inter_subset_right) (closure_minimal h isClosed_closure)

private theorem separate : Disjoint (Icc (0 : ℝ) 2 ∪ {3}) (Icc 4 6) := by
  rw [disjoint_left]
  simp only [mem_union,mem_Icc,mem_singleton_iff]
  intro x hx hy
  rcases hx with h | rfl
  · linarith [h.2,hy.1]
  · linarith [hy.1]

private theorem witnessValues :
    closure witness = (Icc 0 2 ∪ {3}) ∪ Icc 4 6 ∧ interior witness = gap ∧
    interior (closure witness) = Ioo 0 2 ∪ Ioo 4 6 := by
  have hx : Disjoint (Icc (0 : ℝ) 2) {3} := by
    norm_num [disjoint_singleton_right]
  have ho : IsOpen gap := isOpen_Ioo.union isOpen_Ioo
  have hq : interior rationals = ∅ := interior_eq_empty_iff_dense_compl.mpr dense_irrational
  have hz : interior dust = ∅ :=
    eq_empty_of_subset_empty ((interior_mono (show dust ⊆ rationals from inter_subset_left)).trans
      hq.subset)
  have he : closure witness = (Icc 0 2 ∪ {3}) ∪ Icc 4 6 := by
    simp only [witness,closure_union,gapClosed,dustClosed,closure_singleton]
  refine ⟨he,?_,?_⟩
  · unfold witness
    rw [interior_union_of_disjoint_closure (by
        rw [closure_union, gapClosed, closure_singleton, dustClosed]; exact separate),
      interior_union_of_disjoint_closure (by rw [gapClosed,closure_singleton]; exact hx),
      ho.interior_eq, interior_singleton, hz, union_empty, union_empty]
  · rw [he, interior_union_of_disjoint_closure (by
        rw [closure_union,closure_Icc,closure_singleton,closure_Icc]; exact separate),
      interior_union_of_disjoint_closure (by rw [closure_Icc,closure_singleton]; exact hx),
      interior_Icc,interior_singleton,union_empty,interior_Icc]

open Classical in
private def trace (s : Set ℝ) : Bool × Bool × Bool × Bool × Bool × Bool :=
  (decide (0 ∈ s),decide (1 ∈ s),decide (3 ∈ s),decide (4 ∈ s),decide (5 ∈ s),decide (7 ∈ s))

private def codes : Fin 7 → Bool × Bool × Bool × Bool × Bool × Bool :=
  ![(false,false,true,false,true,false), (true,true,true,true,true,false),
    (false,false,false,false,false,false), (true,true,false,false,false,false),
    (false,true,false,false,true,false), (true,true,false,true,true,false),
    (false,true,false,false,false,false)]

private theorem traces (i : Fin 7) : trace (seven witness i) = codes i := by
  obtain ⟨hc,hi,hic⟩ := witnessValues
  have h5 : (5 : ℝ) ∈ rationals := ⟨5,by norm_num⟩
  have hci : closure (interior witness) = Icc 0 2 := by rw [hi,gapClosed]
  have hcic : closure (interior (closure witness)) = Icc 0 2 ∪ Icc 4 6 := by
    rw [hic, closure_union, closure_Ioo (by norm_num : (0 : ℝ) ≠ 2),
      closure_Ioo (by norm_num : (4 : ℝ) ≠ 6)]
  have hici : interior (closure (interior witness)) = Ioo 0 2 := by rw [hci,interior_Icc]
  have forms : seven witness =
      ![witness,(Icc 0 2 ∪ {3}) ∪ Icc 4 6,gap,Icc 0 2,Ioo 0 2 ∪ Ioo 4 6,
        Icc 0 2 ∪ Icc 4 6,Ioo 0 2] := by
    unfold seven
    rw [hcic,hici,hci,hic,hi,hc]
  rw [forms]
  fin_cases i <;> norm_num [trace,codes,h5,witness,gap,dust]

private theorem injForm : Function.Injective (form witness) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ he
  have no (i : Fin 7) : (7 : ℝ) ∉ seven witness i := by
    have h := traces i
    have hh := congrArg (fun z : Bool × Bool × Bool × Bool × Bool × Bool =>
      z.2.2.2.2.2) h
    fin_cases i <;> simpa [trace,codes] using hh
  have ht := Set.ext_iff.mp he 7
  have eq : b = c := by
    cases b <;> cases c <;> first | rfl | simp [form, no i, no j] at ht
  subst c
  have hs : seven witness i = seven witness j := by cases b <;> simpa [form] using he
  have hinj : ∀ i j, codes i = codes j → i = j := by decide
  rw [hinj i j (by rw [← traces,← traces,hs])]

theorem exercise_1_3_18_sharp : ∃ s : Set ℝ, {t | Reach s t}.encard = 14 := by
  refine ⟨witness,?_⟩
  rw [normal, ← image_univ, injForm.encard_image]
  simp
abbrev FourteenAttained := exercise_1_3_18_sharp

end Laures.ABasicCourseInTopology.Chapter01
