import Tao.Analysis2.Chapter03.TopologicalLimits
import Tao.Analysis2.Chapter02.Arithmetic
import Tao.Analysis2.Chapter02.OrderTopology

/-! Exercises 3.1.4–6. Sequence, composite and arithmetic limits (PDF 56). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set Filter Topology
open scoped Classical

variable {X Y Z : Type*} {d : X → X → ℝ} {ρ : Y → Y → ℝ} {σ : Z → Z → ℝ}
  {E : Set X} {x : X}

def indexPoint (n : ℕ) : EReal := (n : ℝ)

def sequenceFunction (u : ℕ → Y) (t : range indexPoint) : Y := u t.property.choose

theorem sequenceFunction_apply (u : ℕ → Y) (n : ℕ) :
    sequenceFunction u ⟨indexPoint n,mem_range_self n⟩ = u n := by
  unfold sequenceFunction
  apply congrArg u
  have hi : Function.Injective indexPoint := fun _ _ h => Nat.cast_injective (EReal.coe_injective h)
  exact hi (Classical.choose_spec (mem_range_self (f := indexPoint) n))

theorem indexLimit : Tendsto indexPoint atTop (𝓝 ⊤) :=
  EReal.tendsto_coe_atTop.comp tendsto_natCast_atTop_atTop

theorem p056_l06 : (⊤ : EReal) ∈ TopologicalClosure (range indexPoint) := by
  intro U hu
  obtain ⟨n,hn⟩ := (indexLimit.eventually (hu.1.mem_nhds hu.2)).exists
  exact ⟨indexPoint n, hn, mem_range_self _⟩

abbrev InfinityAdherentToNaturals := p056_l06

theorem exercise_3_1_4 [TopologicalSpace Y] (u : ℕ → Y) (L : Y) :
    TopologicalLimitIn (range indexPoint) (sequenceFunction u) ⊤ L ↔ TopologicalLimit 0 u L := by
  constructor
  · intro h V hv
    obtain ⟨U,hu,hm⟩ := h.2 V hv
    obtain ⟨N,hN⟩ := eventually_atTop.mp (indexLimit.eventually (hu.1.mem_nhds hu.2))
    refine ⟨N,by omega,fun n hn => ?_⟩
    rw [← sequenceFunction_apply u n]
    exact hm _ (hN n hn)
  · intro h
    refine ⟨p056_l06,fun V hv => ?_⟩
    obtain ⟨N,_,hN⟩ := h V hv
    refine ⟨Ioi (indexPoint N),⟨isOpen_Ioi,EReal.coe_lt_top _⟩,?_⟩
    rintro ⟨_,⟨n,rfl⟩⟩ hn
    have hl : N < n := by exact_mod_cast EReal.coe_lt_coe_iff.mp hn
    rw [sequenceFunction_apply]
    exact hN n hl.le

abbrev SequenceLimitAtInfinity := @exercise_3_1_4

theorem exercise_3_1_5 {f : E → Y} {g : Y → Z} {y : Y} {z : Z}
    (hf : LimitIn d ρ E f x y)
    (hg : LimitIn ρ σ (range f) (fun t => g t.val) y z) :
    LimitIn d σ E (g ∘ f) x z := by
  refine ⟨hf.1,fun ε hε => ?_⟩
  obtain ⟨η,hη,hb⟩ := hg.2 ε hε
  obtain ⟨δ,hδ,hc⟩ := hf.2 η hη
  exact ⟨δ,hδ,fun t ht => hb ⟨f t,mem_range_self t⟩ (hc t ht)⟩

abbrev CompositeLimit := @exercise_3_1_5

abbrev includePoint (x : X) (t : E) : ↥(insert x E) := ⟨t.val,Or.inr t.property⟩

theorem restrictedLimit (ha : x ∈ ClosureOf d E) {G : ↥(insert x E) → ℝ}
    (hc : ContinuousAtIn (fun a b => d a.val b.val) RealDistance G (addedPoint E x)) :
    LimitIn d RealDistance E (fun t => G (includePoint x t)) x (G (addedPoint E x)) := by
  refine ⟨ha,fun ε hε => ?_⟩
  obtain ⟨δ,hδ,hb⟩ := hc ε hε
  exact ⟨δ,hδ,fun t ht => hb (includePoint x t) ht⟩

theorem exercise_3_1_6 (hd : MetricLaws d) {f g : E → ℝ} {L M : ℝ}
    (hf : LimitIn d RealDistance E f x L) (hg : LimitIn d RealDistance E g x M) (c : ℝ) :
    LimitIn d RealDistance E (fun t => f t + g t) x (L + M) ∧
    LimitIn d RealDistance E (fun t => f t - g t) x (L - M) ∧
    LimitIn d RealDistance E (fun t => max (f t) (g t)) x (max L M) ∧
    LimitIn d RealDistance E (fun t => min (f t) (g t)) x (min L M) ∧
    LimitIn d RealDistance E (fun t => f t * g t) x (L * M) ∧
    LimitIn d RealDistance E (fun t => c * f t) x (c * L) ∧
    ((∀ t, g t ≠ 0) → M ≠ 0 → LimitIn d RealDistance E (fun t => f t / g t) x (L / M)) := by
  obtain ⟨hc,he⟩ := (proposition_3_1_5 hd example_1_1_4 f hf.1 L).2.2.mp hf
  obtain ⟨hk,ht⟩ := (proposition_3_1_5 hd example_1_1_4 g hg.1 M).2.2.mp hg
  have heq (t : E) : extendedValue f x L (includePoint x t) = f t :=
    extendedValue_agrees f x L he t
  have htq (t : E) : extendedValue g x M (includePoint x t) = g t :=
    extendedValue_agrees g x M ht t
  have hm := example_1_1_5 hd (insert x E)
  obtain ⟨ha,hs,hp,hmax,hmin,hc'⟩ := corollary_2_2_3_a hm hc hk c
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 ha
  · simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 hs
  · simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 hmax
  · simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 hmin
  · simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 hp
  · simpa only [heq,extendedValue_self] using restrictedLimit hf.1 hc'
  · intro hn hM
    have hne : ∀ t, extendedValue g x M t ≠ 0 := by
      intro t
      unfold extendedValue
      split
      · exact hM
      · exact hn _
    have hv := corollary_2_2_3_a_div_corrected hm hc hk hne
    simpa only [heq,htq,extendedValue_self] using restrictedLimit hf.1 hv

abbrev ArithmeticLimits := @exercise_3_1_6

end

end Tao.Analysis2.Chapter03
