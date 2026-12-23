import Tao.Analysis2.Chapter03.LimitingValues

/-! Proposition 3.1.5 and Remark 3.1.6 (PDF 54–55). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ}
  {E : Set X} {x : X} {L M : Y}

def extendedValue (f : E → Y) (x : X) (L : Y) (t : ↥(insert x E)) :=
  if h : t.val = x then L else f ⟨t.val,t.property.resolve_left h⟩

abbrev addedPoint (E : Set X) (x : X) : ↥(insert x E) := ⟨x,Or.inl rfl⟩

theorem extendedValue_self (f : E → Y) (x : X) (L : Y) :
    extendedValue f x L (addedPoint E x) = L := dif_pos rfl

theorem extendedValue_agrees (f : E → Y) (x : X) (L : Y)
    (hm : ∀ hx : x ∈ E, f ⟨x,hx⟩ = L) (t : E) :
    extendedValue f x L ⟨t.val,Or.inr t.property⟩ = f t := by
  rcases t with ⟨t,ht⟩
  by_cases h : t = x
  · subst t
    exact (extendedValue_self f x L).trans (hm ht).symm
  · exact dif_neg h

def SequentialLimit (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : E → Y) (x : X) (L : Y) : Prop :=
  ∀ u : ℕ → E, ConvergesIn d 1 (fun n => (u n).val) x → ConvergesIn ρ 1 (f ∘ u) L

def OpenLimit (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : E → Y) (x : X) (L : Y) : Prop :=
  ∀ V, OpenIn ρ V → L ∈ V → ∃ U, OpenIn d U ∧ x ∈ U ∧ ∀ t : E, t.val ∈ U → f t ∈ V

def ContinuousExtension (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : E → Y) (x : X) (L : Y) : Prop :=
  ContinuousAtIn (fun a b : ↥(insert x E) => d a b) ρ (extendedValue f x L) (addedPoint E x) ∧
    ∀ hx : x ∈ E, f ⟨x,hx⟩ = L

theorem proposition_3_1_5 (hd : MetricLaws d) (hρ : MetricLaws ρ) (f : E → Y)
    (ha : x ∈ ClosureOf d E) (L : Y) :
    (LimitIn d ρ E f x L ↔ SequentialLimit d ρ f x L) ∧
    (LimitIn d ρ E f x L ↔ OpenLimit d ρ f x L) ∧
    (LimitIn d ρ E f x L ↔ ContinuousExtension d ρ f x L) := by
  refine ⟨?_,?_,?_⟩
  · constructor
    · intro h u hu ε hε
      obtain ⟨δ,hδ,hb⟩ := h.2 ε hε
      obtain ⟨N,hm,hN⟩ := hu _ (half_pos hδ)
      exact ⟨N,hm,fun n hn => (hb (u n) ((hN n hn).trans_lt (half_lt_self hδ))).le⟩
    · intro h
      refine ⟨ha,?_⟩
      by_contra hc
      unfold LimitTest at hc
      push Not at hc
      obtain ⟨ε,hε,hbad⟩ := hc
      choose u hnear hfar using fun n : ℕ => hbad (1 / ((n : ℝ) + 1)) (by positivity)
      have hu : ConvergesIn d 1 (fun n => (u n).val) x := by
        intro δ hδ
        obtain ⟨N,hN⟩ := eventually_atTop.mp
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hδ))
        exact ⟨max N 1,by omega,fun n hn => (hnear n).le.trans (hN n (by omega)).le⟩
      obtain ⟨N,_,hN⟩ := h u hu _ (half_pos hε)
      exact (hfar N).not_gt ((hN N le_rfl).trans_lt (half_lt_self hε))
  · constructor
    · intro h V ho hv
      obtain ⟨ε,hε,hb⟩ := (proposition_1_2_15_a hρ V).2.mp ho L hv
      obtain ⟨δ,hδ,ht⟩ := h.2 ε hε
      exact ⟨_,(proposition_1_2_15_c hd x δ hδ).1,(remark_1_2_4 hd x).2.1 _ hδ,
        fun t hm => hb (ht t hm)⟩
    · intro h
      refine ⟨ha,fun ε hε => ?_⟩
      obtain ⟨U,ho,hx,ht⟩ := h _ (proposition_1_2_15_c hρ L ε hε).1
        ((remark_1_2_4 hρ L).2.1 _ hε)
      obtain ⟨δ,hδ,hb⟩ := (proposition_1_2_15_a hd U).2.mp ho x hx
      exact ⟨δ,hδ,fun t hm => ht t (hb hm)⟩
  · constructor
    · intro h
      refine ⟨?_,valueAtMember hd hρ h.2⟩
      intro ε hε
      obtain ⟨δ,hδ,hb⟩ := h.2 ε hε
      refine ⟨δ,hδ,fun t ht => ?_⟩
      rw [extendedValue_self]
      by_cases he : t.val = x
      · simpa only [extendedValue,dif_pos he,hρ.self] using hε
      · rw [extendedValue,dif_neg he]
        exact hb _ ht
    · rintro ⟨h,hm⟩
      refine ⟨ha,fun ε hε => ?_⟩
      obtain ⟨δ,hδ,hb⟩ := h ε hε
      refine ⟨δ,hδ,fun t ht => ?_⟩
      have hh := hb ⟨t.val,Or.inr t.property⟩ ht
      rwa [extendedValue_self,extendedValue_agrees f x L hm t] at hh

abbrev LimitingValueCriteria := @proposition_3_1_5
abbrev exercise_3_1_2 := @proposition_3_1_5
abbrev VerifyLimitingValueCriteria := @exercise_3_1_2

theorem remark_3_1_6 (hd : MetricLaws d) (hρ : MetricLaws ρ)
    {f : E → Y} (h : LimitIn d ρ E f x L) (h' : LimitIn d ρ E f x M) : L = M := by
  obtain ⟨u,hu,hl⟩ := (proposition_1_2_10 hd E x).2.mp h.1
  let v := fun n : ℕ => (⟨u (max n 1),hu _ (le_max_right ..)⟩ : E)
  have hv : ConvergesIn d 1 (fun n => (v n).val) x := by
    intro ε hε
    obtain ⟨N,hm,hN⟩ := hl ε hε
    exact ⟨N,hm,fun n hn => hN _ (hn.trans (le_max_left ..))⟩
  exact proposition_1_1_20 hρ ((proposition_3_1_5 hd hρ f h.1 L).1.mp h v hv)
    ((proposition_3_1_5 hd hρ f h.1 M).1.mp h' v hv)

abbrev LimitingValueUnique := @remark_3_1_6

end

end Tao.Analysis2.Chapter03
