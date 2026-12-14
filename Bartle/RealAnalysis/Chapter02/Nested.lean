import Bartle.RealAnalysis.Chapter02.Intervals
import Bartle.RealAnalysis.Chapter02.Archimedes

/-! §2.5. Position zero in a family of intervals denotes its first interval. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem p057_l61 (I : ℕ → Set ℝ) : Antitone I ↔ ∀ n, I (n+1) ⊆ I n :=
  ⟨fun h _ => h (Nat.le_succ _),antitone_nat_of_succ_le⟩

theorem figure_2_5_1 (I : ℕ → Set ℝ) (h : Antitone I) :
    I 4 ⊆ I 3 ∧ I 3 ⊆ I 2 ∧ I 2 ⊆ I 1 ∧ I 1 ⊆ I 0 :=
  ⟨h (by decide),h (by decide),h (by decide),h (by decide)⟩

theorem p058_l20 : Antitone (fun n : ℕ => Icc (0 : ℝ) (1/(n+1))) ∧
    ∀ n : ℕ, (0 : ℝ) ∈ Icc (0 : ℝ) (1/(n+1)) :=
  ⟨fun _ _ k => Icc_subset_Icc le_rfl
    (one_div_le_one_div_of_le (by positivity) (by gcongr)),fun _ => ⟨le_rfl,by positivity⟩⟩

theorem exercise_2_5_7 : (⋂ n : ℕ, Icc (0 : ℝ) (1/(n+1))) = {0} := by
  ext x
  rw [mem_iInter,mem_singleton_iff]
  refine ⟨fun h => ?_,fun e => e.symm ▸ p058_l20.2⟩
  apply theorem_2_1_9 x (h 0).1
  intro ε he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt he
  exact (h n).2.trans_lt hn

theorem p058_l26 : Antitone (fun n : ℕ => Ioo (0 : ℝ) (1/(n+1))) :=
  fun _ _ _ => Ioo_subset_Ioo le_rfl (one_div_le_one_div_of_le (by positivity) (by gcongr))

theorem hint_2_5_8 (x : ℝ) : (0 < x → ∃ n : ℕ, 1/(n+1 : ℝ) < x) ∧
    (x ≤ 0 → x ∉ Ioo (0 : ℝ) 1) :=
  ⟨fun h => exists_nat_one_div_lt h,fun h k => k.1.not_ge h⟩

theorem exercise_2_5_8 : (⋂ n : ℕ, Ioo (0 : ℝ) (1/(n+1))) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  rw [mem_iInter] at hx
  obtain ⟨n,hn⟩ := (hint_2_5_8 x).1 (hx 0).1
  exact hn.not_ge (hx n).2.le

theorem p058_l29 : Antitone (fun n : ℕ => Ioi (n+1 : ℝ)) :=
  fun _ _ h => Ioi_subset_Ioi (by gcongr)

theorem exercise_2_5_9 : (⋂ n : ℕ, Ioi (n+1 : ℝ)) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x h
  obtain ⟨n,_,hn⟩ := property_2_4_3 x
  have k : (n : ℝ)+1 < x := mem_iInter.mp h n
  linarith

section Chains
variable (a b : ℕ → ℝ) (h : ∀ n, a n ≤ b n)
  (k : Antitone fun n => Icc (a n) (b n))
include h k

theorem exercise_2_5_6 : Monotone a ∧ Antitone b :=
  ⟨fun _ _ e => ((exercise_2_5_1 _ _ _ _ (h _)).mp (k e)).1,
   fun _ _ e => ((exercise_2_5_1 _ _ _ _ (h _)).mp (k e)).2⟩

theorem figure_2_5_2 (i j : ℕ) (e : i < j) : a i ≤ a j ∧ a j ≤ b j ∧ b j ≤ b i :=
  ⟨(exercise_2_5_6 a b h k).1 e.le,h j,(exercise_2_5_6 a b h k).2 e.le⟩

theorem hint_2_5_10 (i j : ℕ) : a i ≤ b j := by
  obtain ⟨l,u⟩ := exercise_2_5_6 a b h k
  rcases le_total i j with e|e
  · exact (l e).trans (h j)
  · exact (h i).trans (u e)

theorem theorem_2_5_2 : ∃ ξ, IsLUB (range a) ξ ∧ ∀ n, ξ ∈ Icc (a n) (b n) := by
  have hb (j : ℕ) : b j ∈ upperBounds (range a) := by
    rintro _ ⟨i,rfl⟩; exact hint_2_5_10 a b h k i j
  obtain ⟨ξ,hξ⟩ := property_2_3_6 _ (range_nonempty a) ⟨_,hb 0⟩
  exact ⟨ξ,hξ,fun n => ⟨hξ.1 (mem_range_self n),hξ.2 (hb n)⟩⟩

theorem exercise_2_5_10 : sInf (range b) ∈ ⋂ n, Icc (a n) (b n) ∧
    (⋂ n, Icc (a n) (b n)) = Icc (sSup (range a)) (sInf (range b)) := by
  obtain ⟨ξ,hξ,t⟩ := theorem_2_5_2 a b h k
  have l : ξ ∈ lowerBounds (range b) := by rintro _ ⟨i,rfl⟩; exact (t i).2
  have u := isGLB_csInf (range_nonempty b) ⟨ξ,l⟩
  rw [hξ.csSup_eq (range_nonempty _)]
  have e : (⋂ n, Icc (a n) (b n)) = Icc ξ (sInf (range b)) := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx
      exact ⟨hξ.2 (by rintro _ ⟨i,rfl⟩; exact (hx i).1),
        u.2 (by rintro _ ⟨i,rfl⟩; exact (hx i).2)⟩
    · exact fun hx i => ⟨(t i).1.trans hx.1,hx.2.trans (u.1 (mem_range_self i))⟩
  exact ⟨by rw [e]; exact ⟨u.2 l,le_rfl⟩,e⟩

theorem theorem_2_5_3 (hl : IsGLB (range fun n => b n-a n) 0) :
    ∃! x, ∀ n, x ∈ Icc (a n) (b n) := by
  obtain ⟨ξ,_,t⟩ := theorem_2_5_2 a b h k
  refine ⟨ξ,t,?_⟩
  intro x hx
  have d : |x-ξ| ≤ 0 := hl.2 (by
    rintro _ ⟨n,rfl⟩
    exact abs_le.mpr ⟨by linarith [(hx n).1,(t n).2],by linarith [(hx n).2,(t n).1]⟩)
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm d (abs_nonneg _)))

theorem p059_l11 (hl : IsGLB (range fun n => b n-a n) 0) : sSup (range a) = sInf (range b) := by
  obtain ⟨ξ,hξ,t⟩ := theorem_2_5_2 a b h k
  rw [hξ.csSup_eq (range_nonempty _)]
  exact (theorem_2_5_3 a b h k hl).unique t (mem_iInter.mp (exercise_2_5_10 a b h k).1)

end Chains

def avoid (x : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | n+1 =>
    let l := (avoid x n).1
    let r := (avoid x n).2
    if x n ≤ (l+r)/2 then ((l+3*r)/4,r) else (l,(3*l+r)/4)

theorem p059_l35 (x : ℕ → ℝ) (n : ℕ) :
    (avoid x n).1 < (avoid x n).2 ∧
    Icc (avoid x (n+1)).1 (avoid x (n+1)).2 ⊆ Icc (avoid x n).1 (avoid x n).2 ∧
    x n ∉ Icc (avoid x (n+1)).1 (avoid x (n+1)).2 := by
  have h (m : ℕ) : (avoid x m).1 < (avoid x m).2 := by
    induction m with
    | zero => norm_num [avoid]
    | succ m ih => simp only [avoid]; split <;> simp only <;> linarith
  have hn := h n
  refine ⟨hn,?_,?_⟩
  · simp only [avoid]; split <;> apply Icc_subset_Icc <;> simp only <;> linarith
  · simp only [avoid,mem_Icc]; split <;> simp only <;> rintro ⟨l,r⟩ <;> linarith

theorem p059_l31 : ¬ (Icc (0 : ℝ) 1).Countable := by
  intro hc
  obtain ⟨x,hx⟩ := hc.exists_eq_range ⟨0,by simp⟩
  obtain ⟨ξ,_,hξ⟩ := theorem_2_5_2 (fun n => (avoid x n).1) (fun n => (avoid x n).2)
    (fun n => (p059_l35 x n).1.le) (antitone_nat_of_succ_le fun n => (p059_l35 x n).2.1)
  have hm : ξ ∈ Icc (0 : ℝ) 1 := hξ 0
  rw [hx] at hm
  obtain ⟨n,rfl⟩ := hm
  exact (p059_l35 x n).2.2 (hξ (n+1))

theorem theorem_2_5_4 : ¬ Countable ℝ := by
  intro hc
  exact p059_l31 (to_countable _)

theorem p059_l50 : ¬ {x : ℝ | Irrational x}.Countable := by
  intro h
  apply theorem_2_5_4
  apply countable_univ_iff.mp
  apply ((countable_range ((↑) : ℚ → ℝ)).union h).mono
  intro x _
  exact em (x ∈ range ((↑) : ℚ → ℝ))

abbrev NestedIntervals := @p057_l61
abbrev NestedFive := @figure_2_5_1
abbrev ClosedReciprocalNesting := @p058_l20
abbrev ClosedReciprocalIntersection := @exercise_2_5_7
abbrev OpenReciprocalNesting := @p058_l26
abbrev ExcludeFromOpenReciprocals := @hint_2_5_8
abbrev OpenReciprocalIntersection := @exercise_2_5_8
abbrev EscapingRays := @p058_l29
abbrev RayIntersection := @exercise_2_5_9
abbrev EndpointOrders := @exercise_2_5_6
abbrev InnerOuterEndpoints := @figure_2_5_2
abbrev CrossEndpoints := @hint_2_5_10
abbrev NestedPoint := @theorem_2_5_2
abbrev NestedIntersection := @exercise_2_5_10
abbrev ShrinkingIntervals := @theorem_2_5_3
abbrev MeetingEndpoints := @p059_l11
abbrev AvoidSuccessiveEntries := @p059_l35
abbrev CantorByIntervals := @p059_l31
abbrev UncountableLine := @theorem_2_5_4
abbrev UncountableIrrationals := @p059_l50

end

end Bartle.RealAnalysis.Chapter02
