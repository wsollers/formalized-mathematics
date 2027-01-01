import Wilansky.TopologyForAnalysis.Appendix.CompactTests

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology

private theorem continuousByCompactTests {I : Type*} (f : (I → ℝ) → ℝ)
    (test : ∀ K : Set (I → ℝ), IsClosed K → IsCompact K → ContinuousOn f K) : Continuous f := by
  classical
  have onCompact (K : Set (I → ℝ)) (compact : IsCompact K) : ContinuousOn f K :=
    test K compact.isClosed compact
  refine continuous_iff_continuousAt.mpr fun x => ?_
  by_contra bad
  obtain ⟨ε,pos,far⟩ : ∃ ε > 0, ¬ ∀ᶠ y in 𝓝 x, dist (f y) (f x) < ε := by
    by_contra h
    push Not at h
    exact bad (Metric.tendsto_nhds.mpr h)
  have step (n : ℕ) (F : Finset I) : ∃ G : Finset I, ∃ z : I → ℝ, F ⊆ G ∧
      (∀ i ∈ F, dist (z i) (x i) < 1 / ((n : ℝ) + 1)) ∧ (∀ i ∉ G, z i = x i) ∧
      ε / 2 ≤ dist (f z) (f x) := by
    have near : ∀ᶠ y in 𝓝 x, ∀ i ∈ F, dist (y i) (x i) < 1 / ((n : ℝ) + 1) :=
      (Filter.eventually_all_finset F).mpr fun i _ =>
        Metric.tendsto_nhds.mp ((continuous_apply i).tendsto x) _ (by positivity)
    obtain ⟨y,away,close⟩ : ∃ y, ¬ dist (f y) (f x) < ε ∧
        ∀ i ∈ F, dist (y i) (x i) < 1 / ((n : ℝ) + 1) := by
      by_contra h
      push Not at h
      exact far (near.mono fun y hy => by
        by_contra hit
        obtain ⟨i,hi,le⟩ := h y (not_lt.mp hit)
        exact (hy i hi).not_ge le)
    let cut : Finset I → I → ℝ := fun G i => if i ∈ G then y i else x i
    let box : Set (I → ℝ) := Set.pi univ fun i => uIcc (x i) (y i)
    have inBox (G) : cut G ∈ box := fun i _ => by
      by_cases h : i ∈ G <;> simp [cut,h]
    have limit : Tendsto cut atTop (𝓝 y) := tendsto_pi_nhds.mpr fun i =>
      tendsto_const_nhds.congr' ((eventually_ge_atTop {i}).mono fun G hG => by
        simp [cut,Finset.singleton_subset_iff.mp hG])
    have values := ((onCompact box (isCompact_univ_pi fun _ => isCompact_uIcc)) y
      (fun i _ => right_mem_uIcc)).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨limit,Eventually.of_forall inBox⟩)
    obtain ⟨G,small,larger⟩ := ((Metric.tendsto_nhds.mp values (ε/2) (half_pos pos)).and
      (eventually_ge_atTop F)).exists
    refine ⟨G,cut G,larger,fun i hi => ?_,fun i hi => by simp [cut,hi],?_⟩
    · simpa [cut,larger hi] using close i hi
    · have triangle := dist_triangle_left (f y) (f x) (f (cut G))
      change dist (f (cut G)) (f y) < ε/2 at small
      linarith [not_lt.mp away]
  choose G z larger close same apart using step
  let S : ℕ → Finset I := fun n => Nat.rec ∅ (fun n F => G n F) n
  have grow : Monotone S := monotone_nat_of_le_succ fun n => larger n (S n)
  let w : ℕ → I → ℝ := fun n => z n (S n)
  have limit : Tendsto w atTop (𝓝 x) := tendsto_pi_nhds.mpr fun i => by
    by_cases h : ∃ m, i ∈ S m
    · obtain ⟨m,hm⟩ := h
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
        ((eventually_ge_atTop m).mono fun n hn => (close n (S n) i (grow hn hm)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat)
    · push Not at h
      exact tendsto_const_nhds.congr fun n => (same n (S n) i (h (n+1))).symm
  have values := ((onCompact _ limit.isCompact_insert_range) x (mem_insert _ _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨limit,Eventually.of_forall fun n =>
      mem_insert_of_mem _ (mem_range_self n)⟩)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp values (ε/2) (half_pos pos)).exists
  exact (apart n (S n)).not_gt hn

private theorem uncountablePowerNotCoherent {I : Type*} [Uncountable I] : ¬ CompactlyCoherentSpace (I → ℝ) := by
  classical
  intro coherent
  let A : ℕ → Set (I → ℝ) := fun n => {f | (∀ i, f i = 0 ∨ f i = (n : ℝ) + 1) ∧
    ∀ s : Finset I, s.card = n + 1 → ∃ i ∈ s, f i = (n : ℝ) + 1}
  have closed (n) : IsClosed (A n) := by
    have level (i : I) (c : ℝ) : IsClosed {f : I → ℝ | f i = c} :=
      isClosed_eq (continuous_apply i) continuous_const
    have equal : A n = (⋂ i, ({f : I → ℝ | f i = 0} ∪ {f | f i = (n : ℝ) + 1})) ∩
        ⋂ s : {s : Finset I // s.card = n + 1}, ⋃ i ∈ s.val, {f : I → ℝ | f i = (n : ℝ) + 1} := by
      ext f
      simp [A]
    rw [equal]
    exact (isClosed_iInter fun i => (level i _).union (level i _)).inter
      (isClosed_iInter fun s => isClosed_biUnion_finset fun i _ => level i _)
  have whole : IsClosed (⋃ n, A n) := by
    refine (CompactlyCoherentSpace.isClosed_iff _).mpr fun K compact => ?_
    have bounds (i : I) : ∃ N : ℕ, ∀ f ∈ K, f i ≤ N := by
      obtain ⟨b,hb⟩ := (compact.image (continuous_apply i)).bddAbove
      obtain ⟨N,hN⟩ := exists_nat_ge b
      exact ⟨N,fun f hf => (hb (mem_image_of_mem _ hf)).trans hN⟩
    choose N bound using bounds
    obtain ⟨m,many⟩ : ∃ m, {i | N i ≤ m}.Infinite := by
      by_contra h
      push Not at h
      refine not_countable (α := I) (countable_univ_iff.mp ?_)
      refine (countable_iUnion fun m => (h m).countable).mono fun i _ =>
        mem_iUnion.mpr ⟨N i,le_refl (N i)⟩
    have equal : (Subtype.val ⁻¹' (⋃ n, A n) : Set K) = ⋃ n ∈ Finset.range m, (Subtype.val ⁻¹' A n : Set K) := by
      ext f
      simp only [mem_preimage,mem_iUnion,Finset.mem_range,exists_prop]
      refine ⟨fun ⟨n,hn⟩ => ⟨n,?_,hn⟩,fun ⟨n,_,hn⟩ => ⟨n,hn⟩⟩
      by_contra large
      obtain ⟨s,inside,size⟩ := many.exists_subset_card_eq (n+1)
      obtain ⟨i,hi,eq⟩ := hn.2 s size
      have upper := bound i f f.property
      have below : (N i : ℝ) ≤ n := by
        exact_mod_cast (show N i ≤ m from inside hi).trans (not_lt.mp large)
      linarith
    rw [equal]
    exact isClosed_biUnion_finset fun n _ => (closed n).preimage continuous_subtype_val
  have member : (0 : I → ℝ) ∈ ⋃ n, A n := by
    refine whole.closure_subset_iff.mpr Subset.rfl (mem_closure_iff_nhds.mpr fun U near => ?_)
    obtain ⟨F,t,ht,sub⟩ := (isOpen_pi_iff.mp isOpen_interior 0 (mem_interior_iff_mem_nhds.mpr near))
    let g : I → ℝ := fun i => if i ∈ F then 0 else (F.card : ℝ) + 1
    refine ⟨g,interior_subset (sub fun i hi => ?_),mem_iUnion.mpr ⟨F.card,fun i => ?_,fun s size => ?_⟩⟩
    · simpa [g,show i ∈ F from hi] using (ht i hi).2
    · by_cases h : i ∈ F <;> simp [g,h]
    · obtain ⟨i,hi,out⟩ := Finset.exists_mem_notMem_of_card_lt_card (show F.card < s.card by omega)
      exact ⟨i,hi,by simp [g,out]⟩
  obtain ⟨n,_,all⟩ := mem_iUnion.mp member
  obtain ⟨s,size⟩ := Infinite.exists_subset_card_eq I (n+1)
  obtain ⟨i,_,eq⟩ := all s size
  have : (0 : ℝ) = (n : ℝ) + 1 := eq
  linarith [Nat.cast_nonneg (α := ℝ) n]

-- Real-valued test functions: added because of Errata Wilansky-098.
theorem p365_l17_corrected : ∃ (X : Type) (_ : TopologicalSpace X), T2Space X ∧
    (∀ f : X → ℝ, (∀ K : Set X, IsClosed K → IsCompact K → ContinuousOn f K) → Continuous f) ∧
      ¬ CompactlyCoherentSpace X :=
  ⟨ℝ → ℝ,inferInstance,inferInstance,continuousByCompactTests,uncountablePowerNotCoherent⟩
abbrev RealCompactTestsDoNotForceCompactCoherence := p365_l17_corrected

end Wilansky.TopologyForAnalysis.Appendix
