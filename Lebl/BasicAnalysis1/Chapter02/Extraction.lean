import Lebl.BasicAnalysis1.Chapter02.Envelopes

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter02
open Filter Set
open scoped Topology
variable {x : Sequence} {a : ℝ}

private def Box (x : Sequence) :=
  {p : ℝ × ℝ // p.1 < p.2 ∧ ∃ᶠ i in atTop, x i ∈ Icc p.1 p.2}

private theorem bisect (p : Box x) :
    ∃ q : Box x, p.val.1 ≤ q.val.1 ∧ q.val.2 ≤ p.val.2 ∧
      q.val.2 - q.val.1 = (p.val.2-p.val.1)/2 := by
  let c := (p.val.1+p.val.2)/2
  have g := p.property.1
  have h : ∃ᶠ i in atTop, x i ∈ Icc p.val.1 c ∨ x i ∈ Icc c p.val.2 :=
    p.property.2.mono fun i hi => (le_total (x i) c).imp (fun e => ⟨hi.1,e⟩) (fun e => ⟨e,hi.2⟩)
  rcases frequently_or_distrib.mp h with l|r
  · exact ⟨⟨(p.val.1,c),by dsimp [c]; linarith,l⟩,le_rfl,by dsimp [c]; linarith,by dsimp [c]; ring⟩
  · exact ⟨⟨(c,p.val.2),by dsimp [c]; linarith,r⟩,by dsimp [c]; linarith,le_rfl,by dsimp [c]; ring⟩

theorem p078_l24 (h : bounded x) :
    ∃ l u : Sequence, ∃ φ : ℕ → ℕ, ∃ a, Monotone l ∧ Antitone u ∧ StrictMono φ ∧
      (∀ i, x (φ i) ∈ Icc (l i) (u i) ∧ u i - l i = (u 0-l 0)/2^i) ∧
      Lim l a ∧ Lim u a ∧ Lim (x ∘ φ) a := by
  obtain ⟨B,hB⟩ := h
  have p : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let b : Box x := ⟨(-B-1,B+1),by dsimp; linarith, Frequently.of_forall fun i => by
    have := abs_le.mp (hB i); constructor <;> dsimp <;> linarith⟩
  choose F hF using (bisect (x := x))
  let s : ℕ → Box x := Nat.rec b (fun _ q => F q)
  let l : Sequence := fun i => (s i).val.1
  let u : Sequence := fun i => (s i).val.2
  have m : Monotone l := monotone_nat_of_le_succ fun i => (hF (s i)).1
  have n : Antitone u := antitone_nat_of_succ_le fun i => (hF (s i)).2.1
  have d (i : ℕ) : u i-l i = (u 0-l 0)/2^i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e : u (i+1)-l (i+1) = (u i-l i)/2 := (hF (s i)).2.2
      rw [e,ih,pow_succ]; ring
  have step (i k : ℕ) := frequently_atTop'.mp (s i).property.2 k
  choose f hf using step
  let φ : ℕ → ℕ := Nat.rec 0 (fun i k => f (i+1) k)
  have j : StrictMono φ := strictMono_nat_of_lt_succ fun i => (hf (i+1) (φ i)).1
  have k (i) : x (φ i) ∈ Icc (l i) (u i) := by
    cases i with
    | zero =>
      change x 0 ∈ Icc (-B-1) (B+1)
      have := abs_le.mp (hB 0); constructor <;> linarith
    | succ i => exact (hf (i+1) (φ i)).2
  have t := tendsto_atTop_ciSup m ⟨u 0,by
    rintro _ ⟨i,rfl⟩; exact ((k i).1.trans (k i).2).trans (n (Nat.zero_le i))⟩
  have v : Lim (fun i => u i-l i) 0 := by
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
      (by norm_num)).const_mul (u 0-l 0)
    rw [mul_zero] at t
    exact t.congr' (Eventually.of_forall fun i => by
      dsimp only
      rw [d i, div_eq_mul_inv, inv_pow])
  have w : Lim u (⨆ i, l i) := by simpa using v.add t
  exact ⟨l,u,φ,_,m,n,j,fun i => ⟨k i,d i⟩,t,w,lemma_2_2_1 t w
    (fun i => (k i).1) (fun i => (k i).2)⟩
abbrev NestedHalvesProof := @p078_l24

theorem p081_l105 (S : Set ℝ) :
    AccPt a (𝓟 S) ↔ ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, y ≠ a ∧ y ∈ Ioo (a-ε) (a+ε) := by
  rw [accPt_iff_nhds]
  constructor
  · intro h ε e
    obtain ⟨y,⟨u,v⟩,g⟩ := h _ (Ioo_mem_nhds (sub_lt_self a e) (lt_add_of_pos_right a e))
    exact ⟨y,v,g,u⟩
  · intro h U hu
    obtain ⟨ε,e,b⟩ := Metric.mem_nhds_iff.mp hu
    obtain ⟨y,v,g,l,r⟩ := h ε e
    exact ⟨y,⟨b (by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith),v⟩,g⟩
abbrev ClusterPointByIntervals := @p081_l105

theorem p081_l106 : (AccPt a (𝓟 (range reciprocal)) ↔ a = 0) ∧ 0 ∉ range reciprocal := by
  refine ⟨⟨?_,?_⟩,p052_l19⟩
  · intro h
    by_contra e
    obtain ⟨U,V,hu,hv,ha,hz,d⟩ := t2_separation e
    obtain ⟨M,hM⟩ := eventually_atTop.mp (example_2_1_4.eventually_mem (hv.mem_nhds hz))
    have c := (((finite_Iio M).image reciprocal).sdiff (t := {a})).isClosed
    obtain ⟨y,⟨⟨yu,yn⟩,i,rfl⟩,ne⟩ := accPt_iff_nhds.mp h _
      (inter_mem (hu.mem_nhds ha) (c.isOpen_compl.mem_nhds (by simp)))
    rcases lt_or_ge i M with k|k
    · exact yn ⟨⟨i,k,rfl⟩,ne⟩
    · exact Set.disjoint_left.mp d yu (hM i k)
  · rintro rfl
    apply (p081_l105 _).mpr
    intro ε e
    obtain ⟨M,hM⟩ := p052_l17 example_2_1_4 e
    exact ⟨_,mem_range_self M,(one_div_pos.mpr (idxPos M)).ne',hM M le_rfl⟩
abbrev UniqueReciprocalCluster := @p081_l106

theorem p081_l109 {S : Set ℝ} (s : S.Infinite) :
    ∃ x : Sequence, Function.Injective x ∧ ∀ i, x i ∈ S :=
  ⟨fun i => s.natEmbedding S i,Subtype.val_injective.comp (s.natEmbedding S).injective,
    fun i => (s.natEmbedding S i).property⟩
abbrev DistinctInfiniteSample := @p081_l109

theorem exercise_2_3_9 {S : Set ℝ} (s : S.Infinite) (h : BddAbove S) (g : BddBelow S) :
    ∃ a, AccPt a (𝓟 S) := by
  obtain ⟨x,j,m⟩ := p081_l109 s
  have r : range x ⊆ S := range_subset_iff.mpr m
  obtain ⟨a,φ,k,t⟩ := theorem_2_3_8 (p051_l14.mpr ⟨h.mono r,g.mono r⟩)
  refine ⟨a,accPt_iff_nhds.mpr fun U hu => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (t.eventually_mem hu)
  by_cases e : x (φ N) = a
  · exact ⟨_,⟨hN (N+1) (by omega),m _⟩,fun f =>
      (k (Nat.lt_succ_self N)).ne (j (e.trans f.symm))⟩
  · exact ⟨_,⟨hN N le_rfl,m _⟩,e⟩
abbrev BoundedInfiniteSetClusters := @exercise_2_3_9

def p081_l113 (x : Sequence) (i : ℕ) := ∀ j ≥ i, x j ≤ x i
abbrev PeakIndex := p081_l113
theorem exercise_2_3_10_a (x : Sequence) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ monoSeq (x ∘ φ) := by
  by_cases h : ∃ᶠ n in atTop, PeakIndex x n
  · obtain ⟨φ,m,t⟩ := extraction_of_frequently_atTop h
    exact ⟨φ,m,.inr fun i j hij => t i _ (m.monotone hij)⟩
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp h)
    have step (i : ℕ) : ∃ j > i, x (N+i) < x (N+j) := by
      have c := hN (N+i) (by omega)
      unfold PeakIndex p081_l113 at c; push Not at c
      obtain ⟨j,hj,u⟩ := c
      have : j ≠ N+i := by rintro rfl; exact lt_irrefl _ u
      exact ⟨j-N,by omega,by rwa [Nat.add_sub_of_le (by omega : N ≤ j)]⟩
    choose F hF using step
    let u : ℕ → ℕ := Nat.rec 0 (fun _ => F)
    exact ⟨fun i => N+u i,strictMono_nat_of_lt_succ fun i =>
      Nat.add_lt_add_left (hF (u i)).1 N,.inl (monotone_nat_of_le_succ fun i => (hF (u i)).2.le)⟩
abbrev PeakDichotomy := exercise_2_3_10_a

theorem exercise_2_3_10_b (h : bounded x) : ∃ a, sublimit x a := by
  obtain ⟨φ,m,g⟩ := exercise_2_3_10_a x
  obtain ⟨a,t⟩ := (theorem_2_1_10 g).1.mp (subBound h φ)
  exact ⟨a,φ,m,t⟩
abbrev MonotoneExtractionProof := @exercise_2_3_10_b

def repeatedLimit (x : Sequence) (a : ℝ) :=
  ∀ φ : ℕ → ℕ, StrictMono φ → sublimit (x ∘ φ) a
theorem exercise_2_3_11_a (h : repeatedLimit x a) : bounded x := by
  by_contra g
  have step (n : ℕ) : ∃ i ≥ n, idx n < |x i| := by
    by_contra! hn
    have b : (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) (fun i => |x i|) :=
      ⟨idx n,eventually_atTop.2 ⟨n,hn⟩⟩
    obtain ⟨B,hB⟩ := b.bddAbove_range
    exact g ⟨B,fun i => hB (mem_range_self i)⟩
  choose f hf using step
  obtain ⟨φ,m,n⟩ := strictMono_subseq_of_id_le (fun i => (hf i).1)
  obtain ⟨ψ,k,t⟩ := h _ n
  obtain ⟨B,hB⟩ := proposition_2_1_7 ⟨_,t⟩
  obtain ⟨i,hi⟩ := ((idxTop.comp (m.comp k).tendsto_atTop).eventually (eventually_gt_atTop B)).exists
  exact (hB i).not_gt (hi.trans (hf _).2)
abbrev RepeatedLimitBounds := @exercise_2_3_11_a

theorem exercise_2_3_11_b (h : repeatedLimit x a) : Lim x a := by
  apply (proposition_2_3_7 (exercise_2_3_11_a h)).mpr
  rintro b ⟨φ,m,t⟩
  obtain ⟨ψ,k,u⟩ := h φ m
  exact tendsto_nhds_unique (t.comp k.tendsto_atTop) u
abbrev RepeatedLimitConvergence := @exercise_2_3_11_b

end Lebl.BasicAnalysis1.Chapter02
