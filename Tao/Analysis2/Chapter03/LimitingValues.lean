import Tao.Analysis2.Chapter02.Continuity

/-! §3.1. Limiting values on a specified subset (PDF 53–55). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology
open scoped Classical

variable {X Y : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ}
  {E : Set X} {x : X} {L M : Y}

theorem p053_l03 (hd : MetricLaws d) (u : ℕ → X) (x : X) :
    (ConvergesIn d 1 u x ↔ Tendsto (fun n => d (u n) x) atTop (𝓝 0)) ∧
    (ConvergesIn d 1 u x ↔ ∀ ε > 0, ∃ N : ℕ, 0 < N ∧ ∀ n > N, d (u n) x < ε) := by
  refine ⟨p020_l06 hd, ?_⟩
  constructor
  · intro h ε hε
    obtain ⟨N,hN,hb⟩ := h _ (half_pos hε)
    exact ⟨N,by omega,fun n hn => (hb n hn.le).trans_lt (half_lt_self hε)⟩
  · intro h ε hε
    obtain ⟨N,_,hb⟩ := h ε hε
    exact ⟨N+1,by omega,fun n hn => (hb n (by omega)).le⟩

abbrev StrictTailLimit := @p053_l03

def LimitTest (d : X → X → ℝ) (ρ : Y → Y → ℝ) (E : Set X) (f : E → Y) (x : X) (L : Y) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ t : E, d t.val x < δ → ρ (f t) L < ε

def definition_3_1_1 (d : X → X → ℝ) (ρ : Y → Y → ℝ)
    (E : Set X) (f : E → Y) (x : X) (L : Y) : Prop :=
  x ∈ ClosureOf d E ∧ LimitTest d ρ E f x L
abbrev LimitIn := @definition_3_1_1

def deletedRestriction (f : E → Y) (x : X) (t : ↥(E \ {x})) : Y := f ⟨t.val,t.property.1⟩

theorem remark_3_1_2 (hd : MetricLaws d) (ρ : Y → Y → ℝ) (f : E → Y) (x : X) (L : Y) :
    LimitIn d ρ (E \ {x}) (deletedRestriction f x) x L ↔
    x ∈ ClosureOf d (E \ {x}) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ t : E, 0 < d t.val x → d t.val x < δ → ρ (f t) L < ε := by
  apply and_congr_right
  intro _
  constructor
  · intro h ε hε
    obtain ⟨δ,hδ,hb⟩ := h ε hε
    refine ⟨δ,hδ,fun t ht hlt => ?_⟩
    have hn : t.val ≠ x := fun he => ht.ne' ((hd.zero_iff _ _).mpr he)
    exact hb ⟨t.val,t.property,hn⟩ hlt
  · intro h ε hε
    obtain ⟨δ,hδ,hb⟩ := h ε hε
    exact ⟨δ,hδ,fun t ht => hb ⟨t.val,t.property.1⟩ (hd.pos _ _ t.property.2) ht⟩

abbrev DeletedPointLimit := @remark_3_1_2

theorem valueAtMember (hd : MetricLaws d) (hρ : MetricLaws ρ) {f : E → Y}
    (h : LimitTest d ρ E f x L) (hx : x ∈ E) : f ⟨x,hx⟩ = L := by
  by_contra hn
  obtain ⟨δ,hδ,hb⟩ := h _ (hρ.pos _ _ hn)
  exact lt_irrefl _ (hb ⟨x,hx⟩ (by simpa only [hd.self] using hδ))

theorem exercise_3_1_1 (hd : MetricLaws d) (hρ : MetricLaws ρ) (f : E → Y)
    (hx : x ∈ E) (ha : x ∈ ClosureOf d (E \ {x})) :
    ((∃ L, LimitIn d ρ E f x L) ↔
      LimitIn d ρ (E \ {x}) (deletedRestriction f x) x (f ⟨x,hx⟩)) ∧
    (∀ L, LimitIn d ρ E f x L → L = f ⟨x,hx⟩) := by
  have hv : ∀ L, LimitIn d ρ E f x L → L = f ⟨x,hx⟩ :=
    fun _ h => (valueAtMember hd hρ h.2 hx).symm
  refine ⟨?_,hv⟩
  rw [remark_3_1_2 hd]
  constructor
  · rintro ⟨L,h⟩
    rw [← hv L h]
    refine ⟨ha,fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hb⟩ := h.2 ε hε
    exact ⟨δ,hδ,fun t _ => hb t⟩
  · rintro ⟨_,h⟩
    refine ⟨f ⟨x,hx⟩,(proposition_1_2_15_h hd _).2.2.1 hx, fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hb⟩ := h ε hε
    refine ⟨δ,hδ,fun t ht => ?_⟩
    by_cases he : t.val = x
    · have he' : t = ⟨x,hx⟩ := Subtype.ext he
      rwa [he',hρ.self]
    exact hb t (hd.pos _ _ he) ht

abbrev FullLimitFromDeletedLimit := @exercise_3_1_1

def remark_3_1_4 (d : X → X → ℝ) (ρ : Y → Y → ℝ) (f : X → Y) (x : X) (L : Y) : Prop :=
  LimitIn d ρ univ (fun t => f t.val) x L

abbrev WholeSpaceLimit := @remark_3_1_4

theorem p054_l19 (hd : MetricLaws d) (ρ : Y → Y → ℝ) (f : X → Y) (x : X) :
    ContinuousAtIn d ρ f x ↔ WholeSpaceLimit d ρ f x (f x) := by
  constructor
  · intro h
    refine ⟨(proposition_1_2_15_h hd _).2.2.1 (mem_univ x),fun ε hε => ?_⟩
    obtain ⟨δ,hδ,hb⟩ := h ε hε
    exact ⟨δ,hδ,fun t => hb t.val⟩
  · intro h ε hε
    obtain ⟨δ,hδ,hb⟩ := h.2 ε hε
    exact ⟨δ,hδ,fun y => hb ⟨y,mem_univ _⟩⟩

abbrev ContinuityByLimit := @p054_l19

theorem p054_l23 (hd : MetricLaws d) (ρ : Y → Y → ℝ) (f : X → Y) :
    ContinuousIn d ρ f ↔ ∀ x, WholeSpaceLimit d ρ f x (f x) :=
  forall_congr' (p054_l19 hd ρ f)

abbrev GlobalContinuityByLimits := @p054_l23

theorem example_3_1_3 : WholeSpaceLimit RealDistance RealDistance (fun t => t ^ 2 - 4) 1 (-3) := by
  have h : Continuous (fun t : ℝ => t ^ 2 - 4) := (continuous_id.pow 2).sub continuous_const
  have ht := (p054_l19 example_1_1_4 RealDistance _ 1).mp (continuousAtBridge.mpr h.continuousAt)
  norm_num at ht
  exact ht

abbrev QuadraticLimit := example_3_1_3

theorem remark_3_1_7 (hn : x ∉ ClosureOf d E) (ρ : Y → Y → ℝ) (f : E → Y) :
    x ∈ ExteriorOf d E ∧ ∀ L, LimitTest d ρ E f x L := by
  have he : x ∈ ExteriorOf d E := by rw [exteriorBridge]; exact hn
  refine ⟨he,fun L ε _ => ?_⟩
  obtain ⟨δ,hδ,hm⟩ := he
  refine ⟨δ,hδ,fun t ht => False.elim ?_⟩
  exact Set.notMem_empty _ (hm ▸ (show t.val ∈ OpenBall d x δ ∩ E from ⟨ht,t.property⟩))

abbrev VacuousOutsideClosure := @remark_3_1_7

theorem remark_3_1_8 :
    WholeSpaceLimit RealDistance RealDistance id 0 0 ∧
    ¬ WholeSpaceLimit RealDistance discreteDistance id 0 0 := by
  refine ⟨(p054_l19 example_1_1_4 _ id 0).mp (continuousAtBridge.mpr continuousAt_id), ?_⟩
  intro h
  obtain ⟨δ,hδ,hb⟩ := (p054_l19 example_1_1_4 _ id 0).mpr h 1 zero_lt_one
  have ht := hb (δ / 2) (by simpa [RealDistance,p016_l14,abs_of_pos (half_pos hδ)] using half_lt_self hδ)
  simp [discreteDistance,(half_pos hδ).ne'] at ht

abbrev TargetMetricMatters := remark_3_1_8

end

end Tao.Analysis2.Chapter03
