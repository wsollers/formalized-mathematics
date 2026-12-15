import Zorich.MathematicalAnalysis1.Chapter02.Intervals

namespace Zorich.MathematicalAnalysis1.Chapter02
noncomputable section
open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

-- 95:13-14 claim LimitPointsForceArchimedes | If the natural casts were bounded, a half-unit neighborhood would have to contain infinitely many.
theorem p095_l13 (h : BW K) : Archimedean K := by
  apply archimedean_iff_nat_lt.mpr
  intro x
  by_contra! t
  obtain ⟨p,k⟩ := h (range (Nat.cast : ℕ → K))
    ⟨x,by rintro _ ⟨n,rfl⟩; exact t n⟩ ⟨0,by rintro _ ⟨n,rfl⟩; exact Nat.cast_nonneg n⟩
    (infinite_range_of_injective Nat.cast_injective)
  apply k (p-1/2) (p+1/2) (by linarith) (by linarith)
  apply Set.Subsingleton.finite
  rintro _ ⟨a,⟨n,rfl⟩⟩ _ ⟨b,⟨m,rfl⟩⟩
  rcases lt_trichotomy n m with u|u|u
  · have e : (n : K)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt u
    linarith [a.1,b.2]
  · rw [u]
  · have e : (m : K)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt u
    linarith [a.2,b.1]

private lemma limitToNested (h : BW K) : CC K := by
  classical
  intro a b g t
  have c := crossBounds a b g fun i j => (le_total j i).imp (fun e => t e) (fun e => t e)
  have m : Monotone a := fun i j k => (t k (left_mem_Icc.mpr (g j))).1
  rcases (range a).finite_or_infinite with f|f
  · obtain ⟨x,hx,q⟩ := f.toFinset.exists_max_image id
      ⟨a 0,f.mem_toFinset.mpr (mem_range_self 0)⟩
    obtain ⟨i,rfl⟩ := f.mem_toFinset.mp hx
    exact ⟨a i,fun j => ⟨q _ (f.mem_toFinset.mpr (mem_range_self j)),c i j⟩⟩
  obtain ⟨p,k⟩ := h (range a) ⟨b 0,by rintro _ ⟨n,rfl⟩; exact c n 0⟩
    ⟨a 0,by rintro _ ⟨n,rfl⟩; exact m (Nat.zero_le n)⟩ f
  refine ⟨p,fun n => ⟨?_,?_⟩⟩
  · by_contra! e
    apply k (p-1) (a n) (by linarith) e
    apply ((finite_Iio n).image a).subset
    rintro _ ⟨hx,⟨i,rfl⟩⟩
    exact ⟨i,lt_of_not_ge (fun r => hx.2.not_ge (m r)),rfl⟩
  · by_contra! e
    obtain ⟨_,hy,⟨i,rfl⟩⟩ := (k (b n) (p+1) e (by linarith)).nonempty
    exact hy.1.not_ge (c i n)

private lemma nestedToSep [Archimedean K] (h : CC K) : definition_2_1_1 K := by
  classical
  apply (exercise_2_2_15_b K).mpr
  rintro S ⟨x,hx⟩ ⟨y,hy⟩
  let halfStep (z : K × K) :=
    let w := (z.1+z.2)/2
    if w ∈ upperBounds S then (z.1,w) else (w,z.2)
  let z : ℕ → K × K := fun n => halfStep^[n] (x,y)
  have next (n : ℕ) : z (n+1) = halfStep (z n) := Function.iterate_succ_apply' _ _ _
  have inv (n : ℕ) : (z n).1 ∈ lowerBounds (upperBounds S) ∧ (z n).2 ∈ upperBounds S := by
    induction n with
    | zero => exact ⟨fun _ h => h hx,hy⟩
    | succ n ih =>
      rw [next]
      dsimp [halfStep]
      split
      · exact ⟨ih.1,by assumption⟩
      · rename_i e
        refine ⟨?_,ih.2⟩
        intro u hu
        exact le_of_not_ge fun k => e fun _ hs => (hu hs).trans k
  have le (n : ℕ) : (z n).1 ≤ (z n).2 := (inv n).1 (inv n).2
  have sub : Antitone fun n => Icc (z n).1 (z n).2 := by
    apply antitone_nat_of_succ_le
    intro n
    rw [next]
    dsimp [halfStep]
    split <;> apply Icc_subset_Icc <;> dsimp <;> linarith [le n]
  have width (n : ℕ) : (z n).2-(z n).1 = (y-x)*(1/2)^n := by
    induction n with
    | zero => change y-x = _; simp
    | succ n ih =>
      rw [pow_succ,← mul_assoc,← ih,next]
      dsimp [halfStep]
      split <;> dsimp <;> ring
  have small (ε : K) (e : 0 < ε) : ∃ n, (z n).2-(z n).1 < ε := by
    rcases (hy hx).eq_or_lt with r|r
    · exact ⟨0,by rw [width,r]; simpa using e⟩
    obtain ⟨n,k⟩ := exists_pow_lt_of_lt_one (div_pos e (sub_pos.mpr r))
      (by norm_num : (1/2 : K) < 1)
    exact ⟨n,by rw [width,mul_comm]; exact (lt_div_iff₀ (sub_pos.mpr r)).mp k⟩
  obtain ⟨p,hp⟩ := h (fun n => (z n).1) (fun n => (z n).2) le sub
  refine ⟨p,?_,?_⟩
  · intro s hs
    by_contra! e
    obtain ⟨n,k⟩ := small _ (sub_pos.mpr e)
    linarith [(hp n).1,(inv n).2 hs]
  · intro u hu
    by_contra! e
    obtain ⟨n,k⟩ := small _ (sub_pos.mpr e)
    linarith [(hp n).2,(inv n).1 hu]

-- 95:8-12 exercise FiniteCoverEquivalence | Separation gives compactness in the order topology. A finite cover forces the limit-point property.
theorem exercise_2_3_4_b (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    definition_2_1_1 K ↔ HB K := by
  constructor
  · intro h
    letI := completeOrder K h
    letI : TopologicalSpace K := Preorder.topology K
    letI : OrderTopology K := ⟨rfl⟩
    exact compactCover
  · intro h
    letI := p095_l13 (coverToLimit h)
    exact nestedToSep (limitToNested (coverToLimit h))

-- 95:8-14 exercise LimitPointEquivalence | The limit-point property entails both unbounded integers and the nested system principle.
theorem exercise_2_3_4_a (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    definition_2_1_1 K ↔ BW K := by
  refine ⟨fun h => coverToLimit ((exercise_2_3_4_b K).mp h),fun h => ?_⟩
  letI := p095_l13 h
  exact nestedToSep (limitToNested h)

-- 95:15-17 exercise NestedEquivalence | Archimedean bisection recovers the least-upper-bound principle from the closed interval principle.
theorem exercise_2_3_4_c (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    definition_2_1_1 K ↔ CC K ∧ Archimedean K := by
  refine ⟨fun h => ⟨nestedOfSep h,p095_l13 ((exercise_2_3_4_a K).mp h)⟩,?_⟩
  rintro ⟨h,a⟩
  letI := a
  exact nestedToSep h

-- 95:4-7 exercise RationalPrinciplesFail | The rational square-root cut refutes all three principles; the rational field already satisfies Archimedes.
theorem exercise_2_3_3 : ¬ CC ℚ ∧ ¬ HB ℚ ∧ ¬ BW ℚ := by
  have e := exercise_2_2_13.2.2.2
  exact ⟨fun h => e ((exercise_2_3_4_c ℚ).mpr ⟨h,inferInstance⟩),
    mt (exercise_2_3_4_b ℚ).mpr e,mt (exercise_2_3_4_a ℚ).mpr e⟩

-- 91:32-37 claim RealCompletenessPrinciples | The three real forms follow from the separation principle.
theorem p091_l32 : CC ℝ ∧ HB ℝ ∧ BW ℝ :=
  ⟨nestedOfSep completeness_2_1,compactCover,lemma_2_3_3⟩

abbrev LimitPointsForceArchimedes := @p095_l13
abbrev FiniteCoverEquivalence := @exercise_2_3_4_b
abbrev LimitPointEquivalence := @exercise_2_3_4_a
abbrev NestedEquivalence := @exercise_2_3_4_c
abbrev RationalPrinciplesFail := @exercise_2_3_3
abbrev RealCompletenessPrinciples := @p091_l32

end
end Zorich.MathematicalAnalysis1.Chapter02
