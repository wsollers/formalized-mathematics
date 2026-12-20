import Trench.IntroductionToRealAnalysis.Chapter01.IntervalGeometry
import Mathlib.Analysis.SpecificLimits.Basic

/-! §1.3. Accumulation inside and outside a set. -/

namespace Trench.IntroductionToRealAnalysis.Chapter01

noncomputable section
open Set Filter Topology

theorem denseLimits {S : Set ℝ} (h : Dense S) : derivedSet S = univ := by
  apply eq_univ_of_forall
  intro x
  apply (definition_1_3_4_a S x).mpr
  intro U hu
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨y,hy,l,u⟩ := h.exists_between ha
  exact ⟨y,⟨hs ⟨l,u.trans hb⟩,hy⟩,u.ne⟩

theorem twoDenseSides {S : Set ℝ} (h : Dense S) (k : Dense Sᶜ) :
    profile S univ univ univ ∅ ∅ ∧ interior S = ∅ ∧ ¬IsOpen S ∧ ¬IsClosed S := by
  have c := dense_iff_closure_eq.mp h
  have b := dense_iff_closure_eq.mp k
  have d := denseLimits h
  have i : interior S = ∅ := by rw [interior_eq_compl_closure_compl,b,compl_univ]
  refine ⟨⟨d,?_,c,?_,?_⟩,i,fun o => ?_,fun f => ?_⟩
  · rw [frontier_eq_closure_inter_closure,c,b,inter_univ]
  · simp [isolated,d]
  · change interior Sᶜ = _
    rw [interior_compl,c,compl_univ]
  · rw [o.interior_eq] at i
    rw [i,closure_empty] at c
    exact empty_ne_univ c
  · rw [f.closure_eq] at c
    rw [c,compl_univ,closure_empty] at b
    exact empty_ne_univ b

theorem example_1_3_9 :
    profile RatPoints univ univ univ ∅ ∅ ∧ interior RatPoints = ∅ ∧
    ¬IsOpen RatPoints ∧ ¬IsClosed RatPoints :=
  twoDenseSides theorem_1_1_6 theorem_1_1_7
abbrev RationalProfile := example_1_3_9

def reciprocal (n : ℕ) : ℝ := 1 / ((n : ℝ)+1)
abbrev reciprocals := range reciprocal

def slot (n : ℕ) := Ioo (1 / ((n : ℝ)+1+1/2)) (1 / ((n : ℝ)+1-1/2))

theorem reciprocalPos (n : ℕ) : 0 < reciprocal n := by unfold reciprocal; positivity

theorem inSlot (m n : ℕ) : reciprocal m ∈ slot n ↔ m = n := by
  have u : 0 < (n : ℝ)+1-1/2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simp only [slot,reciprocal,mem_Ioo,one_div_lt_one_div (by positivity : 0 < (n : ℝ)+1+1/2)
    (by positivity : 0 < (m : ℝ)+1), one_div_lt_one_div (by positivity : 0 < (m : ℝ)+1) u]
  constructor
  · rintro ⟨l,r⟩
    rcases lt_trichotomy m n with a|a|a
    · have : (m : ℝ)+1 ≤ n := by exact_mod_cast (show m+1 ≤ n by omega)
      linarith
    · exact a
    · have : (n : ℝ)+1 ≤ m := by exact_mod_cast (show n+1 ≤ m by omega)
      linarith
  · rintro rfl; constructor <;> linarith

theorem missingZero : (0 : ℝ) ∉ reciprocals := by
  rintro ⟨n,hn⟩
  exact (reciprocalPos n).ne' hn

theorem reciprocalLimits : derivedSet reciprocals = {0} := by
  have t : Tendsto reciprocal atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have c : IsClosed (insert (0 : ℝ) reciprocals) := t.isCompact_insert_range.isClosed
  ext x
  constructor
  · intro hx
    have h := closure_minimal (subset_insert (0 : ℝ) reciprocals) c
      (derivedSet_subset_closure _ hx)
    rcases h with e|⟨n,rfl⟩
    · exact e
    · have m : slot n ∈ 𝓝 (reciprocal n) :=
        isOpen_Ioo.mem_nhds ((inSlot n n).mpr rfl)
      obtain ⟨_,⟨hu,⟨k,rfl⟩⟩,hne⟩ := (definition_1_3_4_a ..).mp hx _ m
      exact (hne (congrArg reciprocal ((inSlot k n).mp hu))).elim
  · rintro rfl
    apply (definition_1_3_4_a ..).mpr
    intro U hu
    obtain ⟨n,hn⟩ := (t.eventually hu).exists
    exact ⟨reciprocal n,⟨hn,⟨n,rfl⟩⟩,(reciprocalPos n).ne'⟩

theorem exercise_1_3_11_d :
    let K := insert (0 : ℝ) reciprocals
    profile reciprocals {0} K K reciprocals Kᶜ := by
  intro K
  have c : closure reciprocals = K := by
    rw [closure_eq_self_union_derivedSet,reciprocalLimits]; ext x; simp [K,or_comm]
  have i : interior reciprocals = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have d := interior_limit reciprocals hx
    rw [reciprocalLimits,mem_singleton_iff] at d
    exact missingZero (d ▸ interior_subset hx)
  refine ⟨reciprocalLimits,?_,c,?_,?_⟩
  · simp [frontier,c,i]
  · ext x
    simp only [isolated,reciprocalLimits,Set.mem_sdiff,mem_singleton_iff]
    exact ⟨And.left,fun hx => ⟨hx,fun e => missingZero (e ▸ hx)⟩⟩
  · change interior reciprocalsᶜ = _
    rw [interior_compl,c]
abbrev ReciprocalProfile := exercise_1_3_11_d

theorem exercise_1_3_15 :
    (∀ S : Set ℝ, derivedSet S = ∅ → isolated S = S) ∧
    ¬∀ S : Set ℝ, isolated S = S → derivedSet S = ∅ := by
  refine ⟨fun S h => by simp [isolated,h],fun h => ?_⟩
  have k := h reciprocals exercise_1_3_11_d.2.2.2.1
  rw [reciprocalLimits] at k
  exact singleton_ne_empty _ k
abbrev DiscreteNeedNotBeClosed := exercise_1_3_15

theorem reciprocalNotClosed : ¬IsClosed reciprocals := by
  intro h
  exact missingZero ((corollary_1_3_6 _).mp h (by simp [reciprocalLimits]))

theorem exercise_1_3_20_a : ¬IsClosed (isolated reciprocals) := by
  rw [exercise_1_3_11_d.2.2.2.1]; exact reciprocalNotClosed
abbrev NonclosedIsolatedLocus := exercise_1_3_20_a

theorem exercise_1_3_20_b :
    IsOpen (∅ : Set ℝ) ∧ ¬∃ x ∈ (∅ : Set ℝ), ∃ y ∈ (∅ : Set ℝ), x ≠ y := by simp
abbrev VacuousOpenSet := exercise_1_3_20_b

theorem exercise_1_3_20_c :
    frontier (RatPoints ∪ RatPointsᶜ) ≠ frontier RatPoints ∪ frontier RatPointsᶜ := by
  simp [frontier_compl,example_1_3_9.1.2.1, Set.empty_ne_univ]
abbrev UnionLosesBoundary := exercise_1_3_20_c

theorem exercise_1_3_20_d :
    frontier (RatPoints ∩ RatPointsᶜ) ≠ frontier RatPoints ∩ frontier RatPointsᶜ := by
  simp [frontier_compl,example_1_3_9.1.2.1, Set.empty_ne_univ]
abbrev IntersectionLosesBoundary := exercise_1_3_20_d

theorem exercise_1_3_20_e :
    reciprocals.Nonempty ∧ BddAbove reciprocals ∧ BddBelow reciprocals ∧
    ¬IsGreatest (derivedSet reciprocals) (sSup reciprocals) := by
  have g : IsGreatest reciprocals 1 := by
    refine ⟨⟨0,by norm_num [reciprocal]⟩,?_⟩
    rintro _ ⟨n,rfl⟩
    exact (div_le_iff₀ (by positivity : 0 < (n : ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine ⟨⟨1,g.1⟩,⟨1,g.2⟩,⟨0,?_⟩,fun h => ?_⟩
  · rintro _ ⟨n,rfl⟩; exact (reciprocalPos n).le
  · have hm := h.1
    rw [g.csSup_eq,reciprocalLimits] at hm
    norm_num at hm
abbrev MaximumNotALimit := exercise_1_3_20_e

theorem answer_1_3_20_e (S : Set ℝ) (h : sSup S ∈ isolated S) :
    ¬IsGreatest (derivedSet S) (sSup S) := fun g => h.2 g.1
abbrev AllIsolatedSupremaFail := answer_1_3_20_e

theorem exercise_1_3_20_f : frontier (frontier RatPoints) ≠ frontier RatPoints := by
  rw [example_1_3_9.1.2.1]; simp [Set.empty_ne_univ]
abbrev BoundaryNotIdempotent := exercise_1_3_20_f

theorem exercise_1_3_20_g : frontier (closure RatPoints) ≠ frontier RatPoints := by
  rw [example_1_3_9.1.2.2.1,example_1_3_9.1.2.1]; simp [Set.empty_ne_univ]
abbrev ClosureCanEraseBoundary := exercise_1_3_20_g

theorem exercise_1_3_20_h :
    interior (RatPoints ∪ RatPointsᶜ) ≠ interior RatPoints ∪ interior RatPointsᶜ := by
  rw [interior_compl,example_1_3_9.1.2.2.1,example_1_3_9.2.1]; simp
abbrev UnionGainsInterior := exercise_1_3_20_h

end

end Trench.IntroductionToRealAnalysis.Chapter01
