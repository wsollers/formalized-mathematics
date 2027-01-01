import Laures.ABasicCourseInTopology.Chapter04.CompactExercises
import Laures.ABasicCourseInTopology.Chapter04.MetricCompactness
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.Compactness.CountablyCompact

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter04
open Set Topology Filter
variable {ι : Type*} {F : ι → Type*} [∀ i, TopologicalSpace (F i)]

theorem exercise_4_1_70_forward [Countable ι] [∀ i, SeqCompactSpace (F i)] :
    SeqCompactSpace (∀ i, F i) := by
  classical
  constructor
  intro a _
  cases isEmpty_or_nonempty ι with
  | inl h =>
    exact ⟨a 0, mem_univ _, id, strictMono_id, tendsto_pi_nhds.mpr fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    choose limit thin mono conv using fun (n : ℕ) (φ : ℕ → ℕ) =>
      SeqCompactSpace.tendsto_subseq (fun k => a (φ k) (e n))
    let row : ℕ → ℕ → ℕ := Nat.rec id (fun n φ => φ ∘ thin n φ)
    have step (n k : ℕ) : row (n+1) k = row n (thin n (row n) k) := rfl
    have rm (n : ℕ) : StrictMono (row n) := by
      induction n with
      | zero => exact strictMono_id
      | succ n ih => exact ih.comp (mono n (row n))
    let d (n : ℕ) := row n n
    have dm : StrictMono d := strictMono_nat_of_lt_succ fun n => by
      change row n n < row (n+1) (n+1)
      rw [step]
      exact rm n ((Nat.lt_succ_self n).trans_le ((mono n (row n)).id_le _))
    have liftRow (n m : ℕ) (h : n ≤ m) (k : ℕ) :
        ∃ j ≥ k, row m k = row n j := by
      induction m, h using Nat.le_induction generalizing k with
      | base => exact ⟨k, le_rfl, rfl⟩
      | succ m _ ih =>
        obtain ⟨j, hj, heq⟩ := ih (thin m (row m) k)
        exact ⟨j, ((mono m (row m)).id_le _).trans hj, (step m k).trans heq⟩
    have lim (i : ι) : ∃ x, Tendsto (fun k => a (d k) i) atTop (𝓝 x) := by
      obtain ⟨n, rfl⟩ := he i
      refine ⟨limit n (row n), ?_⟩
      intro s hs
      obtain ⟨N, hN⟩ := eventually_atTop.1 ((conv n (row n)).eventually hs)
      apply eventually_atTop.2
      refine ⟨max (n + 1) N, fun m hm => ?_⟩
      obtain ⟨j, hj, hd⟩ := liftRow (n+1) m (le_of_max_le_left hm) m
      change a (row m m) (e n) ∈ s
      rw [hd, step]
      exact hN j ((le_of_max_le_right hm).trans hj)
    choose x hx using lim
    exact ⟨x, mem_univ _, d, dm, tendsto_pi_nhds.mpr hx⟩
abbrev CountableDiagonalSubsequence := @exercise_4_1_70_forward

-- `[∀ i, Nonempty (F i)]` added because of Errata Laures-008.
theorem exercise_4_1_70_converse_corrected [∀ i, Nonempty (F i)]
    [SeqCompactSpace (∀ i, F i)] (i : ι) : SeqCompactSpace (F i) := by
  have h := IsSeqCompact.range (continuous_apply (A := F) i).seqContinuous
  rw [(Function.surjective_eval (β := F) i).range_eq] at h
  exact ⟨h⟩
abbrev SequentiallyCompactFactors := @exercise_4_1_70_converse_corrected

-- `[∀ i, Nonempty (F i)]` added because of Errata Laures-008.
theorem exercise_4_1_75_factors_corrected [∀ i, Nonempty (F i)]
    [LocallyCompactSpace (∀ i, F i)] (i : ι) : LocallyCompactSpace (F i) := by
  have h : IsOpenQuotientMap (Function.eval i : (∀ j, F j) → F i) :=
    ⟨Function.surjective_eval i, continuous_apply i, isOpenMap_eval i⟩
  exact h.locallyCompactSpace
abbrev LocallyCompactFactors := @exercise_4_1_75_factors_corrected

-- `[Nonempty (∀ i, F i)]` added because of Errata Laures-008.
theorem exercise_4_1_75_cofinite_corrected [Nonempty (∀ i, F i)]
    [LocallyCompactSpace (∀ i, F i)] : {i | ¬ CompactSpace (F i)}.Finite := by
  classical
  obtain ⟨x⟩ := ‹Nonempty (∀ i, F i)›
  obtain ⟨K, hc, hx⟩ := exists_compact_mem_nhds x
  rw [nhds_pi, Filter.mem_pi'] at hx
  obtain ⟨I, U, hu, hK⟩ := hx
  refine I.finite_toSet.subset ?_
  intro i hi
  by_contra hn
  apply hi
  have hr : (fun y : ∀ j, F j => y i) '' K = univ := by
    apply eq_univ_of_univ_subset
    intro a _
    refine ⟨Function.update x i a, hK ?_, Function.update_self _ _ _⟩
    intro j hj
    have hne : j ≠ i := fun e => hn (e ▸ hj)
    rw [Function.update_of_ne hne]
    exact mem_of_mem_nhds (hu j)
  exact isCompact_univ_iff.mp (hr ▸ hc.image (continuous_apply i))
abbrev CofinitelyCompactFactors := @exercise_4_1_75_cofinite_corrected

def missingFactor (n : ℕ) := {q : ℚ // n ≠ 0}
instance (n : ℕ) : TopologicalSpace (missingFactor n) :=
  inferInstanceAs (TopologicalSpace {q : ℚ // n ≠ 0})
instance : IsEmpty (∀ n, missingFactor n) := ⟨fun x => (x 0).property rfl⟩

private def rationalFactor {n : ℕ} (hn : n ≠ 0) : missingFactor n ≃ₜ ℚ where
  toFun x := x.val
  invFun q := ⟨q, hn⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

theorem exercise_4_1_70_converse_counterexample :
    SeqCompactSpace (∀ n, missingFactor n) ∧ ¬ SeqCompactSpace (missingFactor 1) := by
  refine ⟨⟨fun {u} _ => isEmptyElim (u 0)⟩, ?_⟩
  intro h
  let e := rationalFactor (n := 1) one_ne_zero
  have hr := (IsSeqCompact.range e.continuous.seqContinuous).isCompact
  rw [e.surjective.range_eq] at hr
  exact noncompact_univ ℚ hr
abbrev EmptyProductSequentialFailure := exercise_4_1_70_converse_counterexample

theorem exercise_4_1_75_counterexample :
    LocallyCompactSpace (∀ n, missingFactor n) ∧
    ¬ LocallyCompactSpace (missingFactor 1) ∧ {n | ¬ CompactSpace (missingFactor n)}.Infinite := by
  refine ⟨⟨fun x => isEmptyElim x⟩, fun hl =>
    exercise_4_1_74 ((rationalFactor one_ne_zero).locallyCompactSpace_iff.mp hl), ?_⟩
  refine (Ioi_infinite (0 : ℕ)).mono ?_
  intro n hn hc
  have h := (rationalFactor (ne_of_gt hn)).compactSpace
  exact noncompact_univ ℚ h.isCompact_univ
abbrev EmptyProductLocalFailure := exercise_4_1_75_counterexample

end Laures.ABasicCourseInTopology.Chapter04
