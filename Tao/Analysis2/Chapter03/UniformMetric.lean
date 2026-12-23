import Tao.Analysis2.Chapter03.UniformBounds

/-! §3.4. The uniform distance on the set of bounded functions (PDF 63–64). -/

namespace Tao.Analysis2.Chapter03

noncomputable section

open Chapter01 Chapter02 Set
open scoped Classical

variable {X Y : Type*} {ρ : Y → Y → ℝ}

def definition_3_4_2_space (X : Type*) (ρ : Y → Y → ℝ) : Set (X → Y) :=
  {f | BoundedRangeIn ρ f}

abbrev BoundedFunctions := @definition_3_4_2_space

def distances (ρ : Y → Y → ℝ) (f g : ↥(BoundedFunctions X ρ)) : Set ℝ :=
  range fun x => ρ (f.val x) (g.val x)

def definition_3_4_2 (ρ : Y → Y → ℝ) (f g : ↥(BoundedFunctions X ρ)) : ℝ :=
  if Nonempty X then sSup (distances ρ f g) else 0

abbrev UniformDistance := @definition_3_4_2

theorem p063_l20 (hρ : MetricLaws ρ) (f g : ↥(BoundedFunctions X ρ)) :
    BddAbove (distances ρ f g) := by
  rcases isEmpty_or_nonempty X with h|hx
  · exact ⟨0,by rintro _ ⟨x,rfl⟩; exact (h.false x).elim⟩
  obtain ⟨x⟩ := hx
  obtain ⟨R,_,hf⟩ := f.property (f.val x)
  obtain ⟨S,_,hg⟩ := g.property (f.val x)
  refine ⟨R+S,?_⟩
  rintro _ ⟨t,rfl⟩
  have ha : ρ (f.val t) (f.val x) < R := hf (mem_range_self t)
  have hb : ρ (g.val t) (f.val x) < S := hg (mem_range_self t)
  rw [hρ.symm] at hb
  exact (hρ.triangle _ (f.val x) _).trans (add_le_add ha.le hb.le)

abbrev FiniteUniformDistance := @p063_l20

theorem valueDistanceLe (hρ : MetricLaws ρ) (f g : ↥(BoundedFunctions X ρ)) (x : X) :
    ρ (f.val x) (g.val x) ≤ UniformDistance ρ f g := by
  rw [UniformDistance,definition_3_4_2,if_pos (show Nonempty X from ⟨x⟩)]
  exact le_csSup (p063_l20 hρ f g) (mem_range_self x)

theorem uniformDistanceLe {f g : ↥(BoundedFunctions X ρ)} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x, ρ (f.val x) (g.val x) ≤ r) : UniformDistance ρ f g ≤ r := by
  unfold UniformDistance definition_3_4_2
  split
  · rename_i hx
    obtain ⟨x⟩ := hx
    exact csSup_le (show (distances ρ f g).Nonempty from ⟨_,mem_range_self x⟩) (by rintro _ ⟨x,rfl⟩; exact h x)
  · exact hr

theorem uniformDistanceNonneg (hρ : MetricLaws ρ) (f g : ↥(BoundedFunctions X ρ)) :
    0 ≤ UniformDistance ρ f g := by
  by_cases h : Nonempty X
  · obtain ⟨x⟩ := h
    exact (hρ.nonneg ..).trans (valueDistanceLe hρ f g x)
  · simp [UniformDistance,definition_3_4_2,h]

theorem exercise_3_4_1 (X : Type*) (hρ : MetricLaws ρ) :
    MetricLaws (UniformDistance (X := X) ρ) := by
  have rev (f g : ↥(BoundedFunctions X ρ)) : UniformDistance ρ f g ≤ UniformDistance ρ g f :=
    uniformDistanceLe (uniformDistanceNonneg hρ g f) fun x => by
      rw [hρ.symm]
      exact valueDistanceLe hρ g f x
  refine ⟨uniformDistanceNonneg hρ,fun f => le_antisymm ?_ (uniformDistanceNonneg hρ _ _),
    fun f g hne => ?_,fun f g => le_antisymm (rev f g) (rev g f),fun f g u => ?_⟩
  · exact uniformDistanceLe le_rfl fun x => (hρ.self _).le
  · by_contra! h
    apply hne
    apply Subtype.ext
    exact funext fun x => (hρ.zero_iff ..).mp
      (le_antisymm ((valueDistanceLe hρ f g x).trans h) (hρ.nonneg ..))
  · refine uniformDistanceLe (add_nonneg (uniformDistanceNonneg hρ ..)
      (uniformDistanceNonneg hρ ..)) fun x => ?_
    exact (hρ.triangle _ (g.val x) _).trans
      (add_le_add (valueDistanceLe hρ f g x) (valueDistanceLe hρ g u x))

abbrev UniformMetricLaws := @exercise_3_4_1

def segmentDilation (a : ℝ) : ↥(BoundedFunctions Chapter01.UnitSegment RealDistance) :=
  ⟨fun x => a * (x : ℝ),(p061_l26_corrected example_1_1_4).mp
    (show BoundedMapIn RealDistance (fun x : Chapter01.UnitSegment => a * (x : ℝ)) from
      ⟨0,|a|+1,by positivity,fun x => by
        change |a * (x : ℝ) - 0| < |a| + 1
        rw [sub_zero,abs_mul,abs_of_nonneg x.property.1]
        exact (mul_le_of_le_one_right (abs_nonneg a) x.property.2).trans_lt (by linarith)⟩)
      |>.2⟩

theorem example_3_4_3 :
    UniformDistance RealDistance (segmentDilation 2) (segmentDilation 3) = 1 := by
  apply le_antisymm
  · refine uniformDistanceLe zero_le_one fun x => ?_
    change |2 * (x : ℝ) - 3 * x| ≤ 1
    rw [show 2 * (x : ℝ) - 3 * x = -x.val by ring,abs_neg,abs_of_nonneg x.property.1]
    exact x.property.2
  · have h := valueDistanceLe example_1_1_4 (segmentDilation 2) (segmentDilation 3) rightEnd
    apply le_trans _ h
    change 1 ≤ |2 * (1 : ℝ) - 3 * 1|
    norm_num

abbrev DistanceBetweenDilations := example_3_4_3

theorem proposition_3_4_4 (hρ : MetricLaws ρ) (F : ℕ → ↥(BoundedFunctions X ρ))
    (f : ↥(BoundedFunctions X ρ)) :
    ConvergesIn (UniformDistance ρ) 1 F f ↔ UniformLimitIn ρ (fun n => (F n).val) f.val := by
  rw [(p053_l03 (exercise_3_4_1 X hρ) F f).2]
  constructor
  · intro h ε hε
    obtain ⟨N,hN,hb⟩ := h ε hε
    exact ⟨N,hN,fun n hn x => (valueDistanceLe hρ (F n) f x).trans_lt (hb n hn)⟩
  · intro h ε hε
    obtain ⟨N,hN,hb⟩ := h _ (half_pos hε)
    refine ⟨N,hN,fun n hn => ?_⟩
    exact (uniformDistanceLe (half_pos hε).le fun x => (hb n hn x).le).trans_lt (half_lt_self hε)

abbrev UniformDistanceConvergence := @proposition_3_4_4
abbrev exercise_3_4_2 := @proposition_3_4_4
abbrev VerifyUniformDistanceConvergence := @exercise_3_4_2

end

end Tao.Analysis2.Chapter03
