import Bartle.RealAnalysis.Chapter02.BoundExercises
import Mathlib.Analysis.Real.Hyperreal
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Set.Finite.Lemmas

/-! §2.4. The Archimedean principle, meshes and density. -/
namespace Bartle.RealAnalysis.Chapter02
noncomputable section
open Set

theorem p052_l20 : Nonempty (Field Hyperreal) ∧ IsStrictOrderedRing Hyperreal ∧
    ∃ u : Hyperreal, ∀ n : ℕ, (n : Hyperreal) < u :=
  ⟨⟨inferInstance⟩,inferInstance,Hyperreal.omega,fun n => by simpa using! Hyperreal.coe_lt_omega n⟩

theorem property_2_4_3 (x : ℝ) : ∃ n : ℕ, 0 < n ∧ x < n := by
  by_contra! h
  let S := ((↑) : ℕ → ℝ) '' Ioi 0
  have b : BddAbove S := by
    refine ⟨x,?_⟩
    rintro _ ⟨n,hn,rfl⟩; exact h n hn
  obtain ⟨u,hu⟩ := property_2_3_6 S ⟨_,1,Nat.one_pos,rfl⟩ b
  obtain ⟨_,⟨m,hm,rfl⟩,k⟩ := (lt_isLUB_iff hu).mp (show u-1 < u by linarith)
  have j : ((m+1 : ℕ) : ℝ) ≤ u := hu.1 ⟨m+1,Nat.succ_pos _,rfl⟩
  push_cast at j
  linarith

theorem p052_l26 : ¬ BddAbove (((↑) : ℕ → ℝ) '' Ioi 0) := by
  rintro ⟨x,h⟩
  obtain ⟨n,hn,k⟩ := property_2_4_3 x
  exact k.not_ge (h ⟨n,hn,rfl⟩)

theorem corollary_2_4_5 (t : ℝ) (ht : 0 < t) : ∃ n : ℕ, 0 < n ∧ 0 < 1/(n : ℝ) ∧ 1/(n : ℝ) < t := by
  obtain ⟨n,hn,h⟩ := property_2_4_3 (1/t)
  exact ⟨n,hn,by positivity,by simpa using one_div_lt_one_div_of_lt (one_div_pos.mpr ht) h⟩

theorem corollary_2_4_4 : IsGLB exercise_2_3_3_set 0 := by
  obtain ⟨l,hl,h⟩ := exercise_2_3_3.2
  have e : l = 0 := theorem_2_1_9 l h (by
    intro ε he
    obtain ⟨n,hn,_,k⟩ := corollary_2_4_5 ε he
    exact (hl.1 ⟨n,hn,rfl⟩).trans_lt k)
  exact e ▸ hl

theorem corollary_2_4_6 (y : ℝ) (hy : 0 < y) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ)-1 ≤ y ∧ y < n := by
  have h := property_2_4_3 y
  obtain ⟨hn,hk⟩ := Nat.find_spec h
  refine ⟨_,hn,?_,hk⟩
  by_contra! e
  have h' : y < ((Nat.find h-1 : ℕ) : ℝ) := by rw [Nat.cast_sub hn,Nat.cast_one]; exact e
  have k := Nat.find_min' h (show 0 < Nat.find h-1 ∧ y < ((Nat.find h-1 : ℕ) : ℝ) from
    ⟨by exact_mod_cast hy.trans h',h'⟩)
  omega

theorem hint_2_4_1 (n : ℕ) (hn : 0 < n) (ε : ℝ) :
    1-1/(n : ℝ) < 1 ∧ (1-ε < 1-1/(n : ℝ) ↔ 1/(n : ℝ) < ε) :=
  ⟨sub_lt_self _ (by positivity),by constructor <;> intro <;> linarith⟩

theorem exercise_2_4_1 : IsLUB ((fun n : ℕ => 1-1/(n : ℝ)) '' Ioi 0) 1 := by
  apply (lemma_2_3_3 _ _).mpr
  constructor
  · rintro _ ⟨n,_,rfl⟩; exact sub_le_self _ (by positivity)
  · intro v hv
    obtain ⟨n,hn,_,k⟩ := corollary_2_4_5 _ (sub_pos.mpr hv)
    exact ⟨_,⟨n,hn,rfl⟩,by linarith⟩

theorem exercise_2_4_2 :
    let S := image2 (· - ·) exercise_2_3_3_set exercise_2_3_3_set
    IsGLB S (-1) ∧ IsLUB S 1 := by
  have h := exercise_2_3_3.1
  have k := corollary_2_4_4
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro _ ⟨x,hx,y,hy,rfl⟩; linarith [h.2 hy,k.1 hx]
  · intro l hl
    have e : l+1 ≤ 0 := k.2 (by
      intro x hx
      linarith [show l ≤ x-1 from hl ⟨x,hx,1,h.1,rfl⟩])
    linarith
  · rintro _ ⟨x,hx,y,hy,rfl⟩; linarith [h.2 hx,k.1 hy]
  · intro u hu
    have e : 1-u ≤ 0 := k.2 (by
      intro x hx
      linarith [show 1-x ≤ u from hu ⟨1,h.1,x,hx,rfl⟩])
    linarith

theorem exercise_2_4_3 (S : Set ℝ) (u : ℝ)
    (h : ∀ n : ℕ, 0 < n → u-1/n ∉ upperBounds S)
    (k : ∀ n : ℕ, 0 < n → u+1/n ∈ upperBounds S) : IsLUB S u := by
  constructor
  · intro x hx
    by_contra! e
    obtain ⟨n,hn,_,he⟩ := corollary_2_4_5 _ (sub_pos.mpr e)
    linarith [k n hn hx]
  · intro v hv
    by_contra! e
    obtain ⟨n,hn,_,he⟩ := corollary_2_4_5 _ (sub_pos.mpr e)
    exact h n hn (fun _ hx => (hv hx).trans (by linarith))

theorem exercise_2_4_12 (x : ℝ) : ∃! n : ℤ, (n : ℝ)-1 ≤ x ∧ x < n := by
  refine ⟨⌊x⌋+1,?_,?_⟩
  · push_cast
    exact ⟨by linarith [Int.floor_le x],Int.lt_floor_add_one x⟩
  · rintro n ⟨h,k⟩
    have hn : ⌊x⌋ = n-1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
    omega

theorem hint_2_4_13 (n : ℕ) (hn : 0 < n) :
    (n : ℝ) < 2^n ∧ 1/(2 : ℝ)^n < 1/n := by
  have h : (n : ℝ) < 2^n := by
    have t := example_2_1_13_c 1 (by norm_num) n
    norm_num at t
    linarith
  exact ⟨h,one_div_lt_one_div_of_lt (by positivity) h⟩

theorem exercise_2_4_13 (y : ℝ) (hy : 0 < y) : ∃ n : ℕ, 0 < n ∧ 1/(2 : ℝ)^n < y := by
  obtain ⟨n,hn,_,h⟩ := corollary_2_4_5 y hy
  exact ⟨n,hn,(hint_2_4_13 n hn).2.trans h⟩

theorem p054_l47 (x y : ℝ) (hx : 0 < x) (h : x < y) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ x < (m : ℝ)/n ∧ (m : ℝ)/n < y := by
  obtain ⟨n,hn,_,k⟩ := corollary_2_4_5 _ (sub_pos.mpr h)
  have hp : (0 : ℝ) < n := by positivity
  obtain ⟨m,hm,l,u⟩ := corollary_2_4_6 (x*n) (mul_pos hx hp)
  rw [div_lt_iff₀ hp] at k
  exact ⟨m,n,hm,hn,(lt_div_iff₀ hp).mpr u,(div_lt_iff₀ hp).mpr (by nlinarith)⟩

theorem theorem_2_4_8 (x y : ℝ) (h : x < y) : ∃ q : ℚ, x < q ∧ (q : ℝ) < y := by
  obtain ⟨k,_,hk⟩ := property_2_4_3 (-x)
  obtain ⟨m,n,_,_,hl,hu⟩ := p054_l47 (x+k) (y+k) (by linarith) (by linarith)
  refine ⟨(m : ℚ)/n-k,?_⟩
  push_cast
  constructor <;> linarith

theorem hint_2_4_17 (x y : ℝ) (h : x < y) : (x < 0 → 0 < y → (0 : ℝ) ∈ Ioo x y) ∧
    (y < 0 → ∃ q : ℚ, (q : ℝ) ∈ Ioo (-y) (-x) ∧ (-(q : ℝ)) ∈ Ioo x y) := by
  refine ⟨fun a b => ⟨a,b⟩,fun _ => ?_⟩
  obtain ⟨q,l,u⟩ := theorem_2_4_8 (-y) (-x) (by linarith)
  exact ⟨q,⟨l,u⟩,by constructor <;> linarith⟩

theorem exercise_2_4_17 (x y : ℝ) (h : x < y) : ∃ q : ℚ, (q : ℝ) ∈ Ioo x y :=
  theorem_2_4_8 x y h

theorem exercise_2_4_18 (x y u : ℝ) (hu : 0 < u) (h : x < y) :
    ∃ r : ℚ, x < r*u ∧ r*u < y := by
  obtain ⟨r,l,k⟩ := theorem_2_4_8 (x/u) (y/u) (div_lt_div_of_pos_right h hu)
  exact ⟨r,(div_lt_iff₀ hu).mp l,(lt_div_iff₀ hu).mp k⟩

theorem p054_l36 : (range ((↑) : ℚ → ℝ)).Countable ∧ ¬ {x | Irrational x}.Countable := by
  have h := countable_range ((↑) : ℚ → ℝ)
  refine ⟨h,fun k => not_countable_univ (α := ℝ) ?_⟩
  exact (h.union k).mono fun x _ => em (x ∈ range ((↑) : ℚ → ℝ))

theorem p054_l40 (x y : ℝ) (h : x < y) : {q : ℚ | x < q ∧ (q : ℝ) < y}.Infinite := by
  intro hf
  obtain ⟨q,hq,hmax⟩ := Set.exists_max_image _ (fun q : ℚ => (q : ℝ)) hf (theorem_2_4_8 x y h)
  obtain ⟨r,k,l⟩ := theorem_2_4_8 _ _ hq.2
  exact k.not_ge (hmax r ⟨hq.1.trans k,l⟩)

theorem corollary_2_4_9 (x y : ℝ) (h : x < y) : ∃ z : ℝ, Irrational z ∧ x < z ∧ z < y := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs := div_lt_div_of_pos_right h hp
  obtain ⟨q,l,u⟩ := theorem_2_4_8 _ _ hs
  have e : ∃ r : ℚ, r ≠ 0 ∧ x/Real.sqrt 2 < r ∧ (r : ℝ) < y/Real.sqrt 2 := by
    by_cases k : q = 0
    · obtain ⟨r,t,v⟩ := theorem_2_4_8 _ _ u
      exact ⟨r,fun he => t.ne (by rw [k,he]),l.trans t,v⟩
    exact ⟨q,k,l,u⟩
  obtain ⟨r,hr,lo,hi⟩ := e
  exact ⟨r*Real.sqrt 2,irrational_ratCast_mul_iff.mpr ⟨hr,irrational_sqrt_two⟩,
    (div_lt_iff₀ hp).mp lo,(lt_div_iff₀ hp).mp hi⟩

abbrev OrderedFieldObstruction := @p052_l20
abbrev ArchimedeanProperty := @property_2_4_3
abbrev NaturalsUnbounded := @p052_l26
abbrev SmallReciprocal := @corollary_2_4_5
abbrev ReciprocalInfimum := @corollary_2_4_4
abbrev FirstNaturalAbove := @corollary_2_4_6
abbrev ReciprocalTolerance := @hint_2_4_1
abbrev ApproachOne := @exercise_2_4_1
abbrev ReciprocalDifferences := @exercise_2_4_2
abbrev ReciprocalConverse := @exercise_2_4_3
abbrev UniqueIntegerAbove := @exercise_2_4_12
abbrev DyadicComparison := @hint_2_4_13
abbrev SmallDyadic := @exercise_2_4_13
abbrev PositiveMesh := @p054_l47
abbrev RationalDensity := @theorem_2_4_8
abbrev DensitySignCases := @hint_2_4_17
abbrev DensityWithoutPositivity := @exercise_2_4_17
abbrev ScaledRationalDensity := @exercise_2_4_18
abbrev MoreIrrationals := @p054_l36
abbrev InfinitelyManyRationals := @p054_l40
abbrev IrrationalDensity := @corollary_2_4_9

end

end Bartle.RealAnalysis.Chapter02
