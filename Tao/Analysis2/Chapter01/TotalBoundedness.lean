import Tao.Analysis2.Chapter01.CompactSets

/-! Exercises 1.5.10–11 (PDF 36–37). Nested infinite index sets and
a diagonal extraction, then the converse of the covering theorem. -/

namespace Tao.Analysis2.Chapter01

noncomputable section

open Set Filter Topology
open scoped Classical

variable {X : Type*} {d : X → X → ℝ}

def p036_l45 (d : X → X → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ F : Finset X, ∀ x, ∃ y ∈ F, d x y < ε

abbrev TotallyBoundedIn := @p036_l45

theorem totalBoundedBridge [MetricSpace X] :
    TotallyBoundedIn (dist : X → X → ℝ) ↔ TotallyBounded (univ : Set X) := by
  rw [Metric.totallyBounded_iff]
  constructor
  · intro h ε hε
    obtain ⟨F, hF⟩ := h ε hε
    refine ⟨F, F.finite_toSet, fun x _ => ?_⟩
    obtain ⟨y, hy, hxy⟩ := hF x
    exact mem_iUnion₂.mpr ⟨y, hy, hxy⟩
  · intro h ε hε
    obtain ⟨F, hf, hF⟩ := h ε hε
    refine ⟨hf.toFinset, fun x => ?_⟩
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.mp (hF (mem_univ x))
    exact ⟨y, hf.mem_toFinset.mpr hy, h⟩

theorem exercise_1_5_10_a (hd : MetricLaws d) (h : TotallyBoundedIn d) :
    BoundedIn d univ := by
  obtain ⟨F, hF⟩ := h 1 zero_lt_one
  have hb := (corollary_1_5_6 hd _ (theorem_1_5_10_c hd _ F.finite_toSet)).2
  intro x
  obtain ⟨r, hr, hball⟩ := hb x
  refine ⟨1 + r, by positivity, fun z _ => ?_⟩
  obtain ⟨y, hy, hzy⟩ := hF z
  have hyx : d y x < r := hball hy
  exact (hd.triangle z y x).trans_lt (add_lt_add hzy hyx)

abbrev TotallyBoundedImpliesBounded := @exercise_1_5_10_a

theorem exercise_1_5_10_b (hd : MetricLaws d) (hc : CompactIn d) :
    CompleteIn d ∧ TotallyBoundedIn d :=
  ⟨(proposition_1_5_5 hd hc).1, fun _ hε => p035_l11 hd hc hε⟩

abbrev CompactCompleteTotallyBounded := @exercise_1_5_10_b

abbrev RecurrentIndices := {S : Set ℕ // ∃ᶠ n in atTop, n ∈ S}

theorem exercise_1_5_10_c (hd : MetricLaws d) (hc : CompleteIn d) (ht : TotallyBoundedIn d) :
    CompactIn d := by
  intro u
  have step (k : ℕ) (S : RecurrentIndices) :
      ∃ T : RecurrentIndices, T.val ⊆ S.val ∧
        ∃ y, ∀ n ∈ T.val, d (u n) y < 1 / ((k : ℝ) + 1) := by
    obtain ⟨F, hF⟩ := ht (1 / ((k : ℝ) + 1)) (by positivity)
    have he : ∃ᶠ n in atTop, ∃ y ∈ F, n ∈ S.val ∧ d (u n) y < 1 / ((k : ℝ) + 1) := by
      apply S.property.mono
      intro n hn
      obtain ⟨y, hy, h⟩ := hF (u n)
      exact ⟨y, hy, hn, h⟩
    obtain ⟨y, _, hy⟩ := (frequently_exists_finset F).mp he
    exact ⟨⟨{n | n ∈ S.val ∧ d (u n) y < 1 / ((k : ℝ) + 1)}, hy⟩,
      fun _ h => h.1, y, fun _ h => h.2⟩
  choose shrink hsub hball using step
  let S : ℕ → RecurrentIndices := Nat.rec
    ⟨univ, (Eventually.of_forall fun _ => mem_univ _).frequently⟩ shrink
  have hanti : Antitone (fun k => (S k).val) :=
    antitone_nat_of_succ_le fun k => hsub k (S k)
  obtain ⟨φ, hφ, hm⟩ := extraction_forall_of_frequently (fun k => (S k).property)
  have hu : CauchyIn d (u ∘ φ) := by
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds (half_pos hε)))
    obtain ⟨y, hy⟩ := hball N (S N)
    have hnear (n : ℕ) (hn : n ≥ N + 1) : d (u (φ n)) y < ε / 2 :=
      (hy _ (hanti hn (hm n))).trans (hN N le_rfl)
    refine ⟨N + 1, fun j hj k hk => ?_⟩
    have h := hd.triangle (u (φ j)) y (u (φ k))
    rw [hd.symm y] at h
    exact h.trans_lt ((add_lt_add (hnear j hj) (hnear k hk)).trans_eq (add_halves ε))
  obtain ⟨x, hx⟩ := hc _ hu
  exact ⟨u ∘ φ, x, ⟨φ, hφ, fun _ => rfl⟩, hx⟩

abbrev CompleteTotallyBoundedCompact := @exercise_1_5_10_c

theorem exercise_1_5_11 (hd : MetricLaws d)
    (h : ∀ V : X → Set X, (∀ x, OpenIn d (V x)) → univ ⊆ ⋃ x, V x →
      ∃ F : Finset X, univ ⊆ ⋃ x ∈ F, V x) :
    CompactIn d := by
  rw [exercise_1_5_9]
  intro u
  by_contra! hno
  have hex : ∀ x : X, ∃ N : ℕ, ∃ r : ℝ, 0 < r ∧ ∀ n ≥ N, r < d (u n) x := by
    intro x
    have hx := hno x
    unfold LimitPoint definition_1_4_4 at hx
    push Not at hx
    exact hx
  choose N r hr htail using hex
  let V := fun x => OpenBall d x (r x)
  have ho : ∀ x, OpenIn d (V x) := fun x => (proposition_1_2_15_c hd x _ (hr x)).1
  have hcover : univ ⊆ ⋃ x, V x :=
    fun x _ => mem_iUnion.mpr ⟨x, (remark_1_2_4 hd x).2.1 _ (hr x)⟩
  obtain ⟨F, hF⟩ := h V ho hcover
  obtain ⟨x, hx, hm⟩ := mem_iUnion₂.mp (hF (mem_univ (u (F.sup N))))
  exact (htail x _ (Finset.le_sup (f := N) hx)).not_gt hm

abbrev FiniteSubcoverCompact := @exercise_1_5_11

universe u

theorem p035_l30 {A : Type u} {ρ : A → A → ℝ} (hd : MetricLaws ρ) :
    CompactIn ρ ↔ ∀ (ι : Type u) (V : ι → Set A), (∀ i, OpenIn ρ (V i)) →
      univ ⊆ ⋃ i, V i → ∃ F : Finset ι, univ ⊆ ⋃ i ∈ F, V i := by
  constructor
  · intro h ι V ho hc
    have hu : CompactSubset ρ univ := by
      apply (compactSubsetCriterion _ _).mpr
      intro a _
      obtain ⟨v, x, ⟨φ, hφ, hv⟩, hx⟩ := h a
      have he : v = a ∘ φ := funext hv
      exact ⟨x, mem_univ _, φ, hφ, he ▸ hx⟩
    exact theorem_1_5_8 hd hu V ho hc
  · exact fun h => exercise_1_5_11 hd (h A)

abbrev CompactIffFiniteSubcover := @p035_l30

end
end Tao.Analysis2.Chapter01
