import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Collars
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Set Metric Filter Complex OnePoint Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology Classical
variable {K U V W : Set ℂ}

theorem p161_l29 (o : IsOpen U) (a : IsCompact K) (s : K ⊆ U) :
    ∃ r > (0:ℝ), ∃ Z : Finset ℂ, let L := ⋃ z ∈ Z, closedBall z r
      K ⊆ L ∧ L ⊆ U ∧ IsCompact L ∧ (pieces L).Finite ∧
      ∀ D ∈ pieces L, D.Nontrivial := by
  obtain ⟨r,h,b⟩ := a.exists_cthickening_subset_open o s
  obtain ⟨T,t⟩ := a.elim_finite_subcover (fun z : K => ball z.val r)
    (fun _ => isOpen_ball) (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self h⟩)
  let Z := T.image Subtype.val
  let L := ⋃ z ∈ Z, closedBall z r
  refine ⟨r,h,Z,fun x hx => ?_,?_,Z.finite_toSet.isCompact_biUnion
    (fun _ _ => isCompact_closedBall ..),?_,?_⟩
  · obtain ⟨z,hz,j⟩ := mem_iUnion₂.mp (t hx)
    exact mem_iUnion₂.mpr ⟨z.val,Finset.mem_image_of_mem _ hz,ball_subset_closedBall j⟩
  · intro x hx
    obtain ⟨z,hz,j⟩ := mem_iUnion₂.mp hx
    obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hz
    exact b (mem_cthickening_of_dist_le _ _ _ _ w.property (mem_closedBall.mp j))
  · apply finiteCovered (Z.finite_toSet.image (fun z => closedBall z r))
    · rintro _ ⟨_,_,rfl⟩; exact (convex_closedBall ..).isPreconnected
    rw [Set.sUnion_image]; rfl
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,j⟩ := mem_iUnion₂.mp hx
  have m := (convex_closedBall z r).isPreconnected.subset_connectedComponentIn j
    (show closedBall z r ⊆ L from fun _ hw => mem_iUnion₂.mpr ⟨z,hz,hw⟩)
  obtain ⟨w,hw,k⟩ := ((eventually_mem_set.mpr
    (show ball z r ∈ 𝓝[≠] z from mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z h))).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)).exists
  exact ⟨w,m (ball_subset_closedBall hw),z,m (mem_closedBall_self h.le),k⟩
abbrev FiniteDiscEnlargement := @p161_l29

private lemma separateGroups (a : IsCompact K) (b : IsCompact V) (d : Disjoint K V)
    (o : IsOpen U) (s : K ∪ V ⊆ U) :
    ∃ A B, IsOpen A ∧ IsOpen B ∧ K ⊆ A ∧ V ⊆ B ∧ A ∪ B ⊆ U ∧ Disjoint A B := by
  obtain ⟨A,B,u,v,h,k,l⟩ := normal_separation a.isClosed b.isClosed d
  exact ⟨A ∩ U,B ∩ U,u.inter o,v.inter o,fun _ j => ⟨h j,s (.inl j)⟩,
    fun _ j => ⟨k j,s (.inr j)⟩,union_subset inter_subset_right inter_subset_right,
    l.mono inter_subset_left inter_subset_left⟩

theorem p161_l36 {T : Set (Set ℂ)} (t : T.Finite)
    (a : ∀ D ∈ T, IsCompact D ∧ D.Nonempty ∧ D ⊆ U)
    (d : T.Pairwise Disjoint) (o : IsOpen U) :
    ∃ W : Set ℂ → Set ℂ, (∀ D ∈ T, IsOpen (W D) ∧ D ⊆ W D ∧ W D ⊆ U) ∧
      T.Pairwise (fun D E => Disjoint (W D) (W E)) := by
  let W (D : Set ℂ) := U ∩ ⋂ E ∈ T \ {D}, {x | infDist x D < infDist x E}
  refine ⟨W,fun D h => ⟨o.inter ((t.subset sdiff_subset).isOpen_biInter
    fun _ _ => isOpen_lt (continuous_infDist_pt _) (continuous_infDist_pt _)),?_,inter_subset_left⟩,?_⟩
  · intro x hx
    refine ⟨(a D h).2.2 hx,mem_iInter₂.mpr fun E j => ?_⟩
    change infDist x D < infDist x E
    rw [infDist_zero_of_mem hx]
    exact ((a E j.1).1.isClosed.notMem_iff_infDist_pos (a E j.1).2.1).mp
      (Set.disjoint_left.mp (d h j.1 (Ne.symm j.2)) hx)
  intro D h E k n
  exact Set.disjoint_left.mpr fun x u v =>
    (show infDist x D < infDist x E from mem_iInter₂.mp u.2 E ⟨k,n.symm⟩).not_ge
      (show infDist x E < infDist x D from mem_iInter₂.mp v.2 D ⟨h,n⟩).le
abbrev SeparateAllCompactComponents := @p161_l36

theorem p161_l39 {A B : Set ℂ} (d : Disjoint A B) (s : A ∪ B ⊆ U)
    (m : K ⊆ A) (n : V ⊆ B) (a : surrounds A K W) (b : surrounds B V W) :
    surrounds U (K ∪ V) W := by
  obtain ⟨C,c,j,l,y⟩ := a
  obtain ⟨D,e,k,r,t⟩ := b
  have h := Set.disjoint_left.mp d
  unfold Chain definition_3_1_9 at C D
  refine ⟨C ++ D,⟨appendCycle c.1 e.1,fun z hz => ?_⟩,?_,fun z hz => ?_,fun z hz => ?_⟩
  · rw [traceAdd] at hz
    rw [windAdd]
    by_cases q : z ∈ A
    · rw [r _ (h q),add_zero]; exact c.2 _ (fun u => hz (.inl u))
    rw [l _ q,zero_add]; exact e.2 _ (fun u => hz (.inr u))
  · rw [traceAdd]
    exact union_subset (fun _ u => ⟨s (.inl (j u).1),fun v =>
      v.elim (j u).2 (fun w => h (j u).1 (n w))⟩) (fun _ u =>
        ⟨s (.inr (k u).1),fun v => v.elim (fun w => h (m w) (k u).1) (k u).2⟩)
  · rw [windAdd,l _ (fun q => hz (s (.inl q))),r _ (fun q => hz (s (.inr q))),add_zero]
  rcases hz with u|u
  · exact ⟨by rw [traceAdd]; exact fun v => v.elim (y u).1 (fun w => h (m u) (k w).1),
      by rw [windAdd,(y u).2,r z (h (m u)),add_zero]⟩
  exact ⟨by rw [traceAdd]; exact fun v => v.elim (fun w => h (j w).1 (n u)) (t u).1,
    by rw [windAdd,l _ (fun w => h w (n u)),(t u).2,zero_add]⟩
abbrev CombineSeparatedCycles := @p161_l39

private lemma finiteSurround (T : Set (Set ℂ)) (t : T.Finite)
    (h : ∀ B ∈ T, IsCompact B ∧ IsConnected B ∧ B.Nontrivial)
    (d : ∀ A ∈ T, ∀ B ∈ T, A ≠ B → Disjoint A B)
    (o : IsOpen U) (s : ⋃₀ T ⊆ U) (m : U \ ⋃₀ T ⊆ W) :
    surrounds U (⋃₀ T) W := by
  induction T, t using Set.Finite.induction_on generalizing U with
  | empty =>
    refine ⟨[],⟨⟨[],fun _ _ => rfl,by simp⟩,fun _ _ => .inl ?_⟩,
      by simp [trace],fun _ _ => ?_,by simp⟩ <;> simp [Winding,definition_4_1_1,Along,p058_l90]
  | @insert B T n t ih =>
    rw [sUnion_insert] at s m ⊢
    have D : Disjoint B (⋃₀ T) := by
      apply Set.disjoint_left.mpr
      intro x hx u
      obtain ⟨A,a,b⟩ := mem_sUnion.mp u
      exact Set.disjoint_left.mp (d B (.inl rfl) A (.inr a) (fun e => n (e.symm ▸ a))) hx b
    obtain ⟨a,c,j⟩ := h B (.inl rfl)
    obtain ⟨X,Y,p,q,i,k,l,r⟩ := separateGroups a
      (t.isCompact_sUnion fun _ u => (h _ (.inr u)).1) D o s
    apply p161_l39 r l i k
    · apply p163_l16 p a i c j
      exact fun _ u => m ⟨l (.inl u.1),fun v => v.elim u.2
        (fun w => Set.disjoint_left.mp r u.1 (k w))⟩
    apply ih (fun _ u => h _ (.inr u)) (fun _ u _ v => d _ (.inr u) _ (.inr v)) q k
    exact fun _ u => m ⟨l (.inr u.1),fun v => v.elim
      (fun w => Set.disjoint_left.mp r (i w) u.1) u.2⟩

theorem lemma_6_3_7 (o : IsOpen U) (a : IsCompact K) (s : K ⊆ U)
    (w : U \ K ⊆ W) : surrounds U K W := by
  obtain ⟨r,_,Z,b,k,c,t,n⟩ := p161_l29 o a s
  let L := ⋃ z ∈ Z, closedBall z r
  have e : ⋃₀ pieces L = L := by
    apply Subset.antisymm
    · apply sUnion_subset_iff.mpr
      rintro _ ⟨x,_,rfl⟩; exact connectedComponentIn_subset _ _
    exact fun x hx => mem_sUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_connectedComponentIn hx⟩
  have H : ∀ B ∈ pieces L, IsCompact B ∧ IsConnected B ∧ B.Nontrivial := by
    rintro _ ⟨x,hx,rfl⟩
    letI := isCompact_iff_compactSpace.mp c
    refine ⟨?_,isConnected_connectedComponentIn_iff.mpr hx,n _ (mem_image_of_mem _ hx)⟩
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have D : ∀ A ∈ pieces L, ∀ B ∈ pieces L, A ≠ B → Disjoint A B := by
    rintro _ ⟨x,_,rfl⟩ _ ⟨y,_,rfl⟩ j
    exact Set.disjoint_left.mpr fun _ i l => j
      ((connectedComponentIn_eq i).trans (connectedComponentIn_eq l).symm)
  have h := finiteSurround _ t H D o (e.symm ▸ k)
    (show U \ ⋃₀ pieces L ⊆ W by rw [e]; exact fun _ j => w ⟨j.1,fun q => j.2 (b q)⟩)
  rw [e] at h
  obtain ⟨A,i,j,l,y⟩ := h
  exact ⟨A,i,fun _ u => ⟨(j u).1,fun q => (j u).2 (b q)⟩,l,b.trans y⟩
abbrev CompactSurroundingCycle := @lemma_6_3_7

theorem exercise_6_3_15 (o : IsOpen U) (a : IsCompact K) (s : K ⊆ U) {δ : ℝ} (h : 0 < δ) :
    ∃ A : Chain (U \ K), UnitCycle A ∧ NullIn A U ∧ K ⊆ Filled A ∧
      ∀ z ∈ trace A, ∃ w ∈ K, ‖z-w‖ < δ := by
  obtain ⟨A,i,j,l,y⟩ := lemma_6_3_7 (o.inter (isOpen_thickening (δ := δ) (E := K))) a
    (fun z hz => ⟨s hz,mem_thickening_iff.mpr ⟨z,hz,by simpa⟩⟩)
    (show (U ∩ thickening δ K) \ K ⊆ U \ K from fun _ q => ⟨q.1.1,q.2⟩)
  exact ⟨A,i,fun z hz => l _ (fun t => hz t.1),y,fun _ u =>
    by simpa [dist_eq_norm] using mem_thickening_iff.mp (j u).1.2⟩
abbrev ArbitrarilyCloseCycle := @exercise_6_3_15

theorem exercise_6_3_14 {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} (u : PlaneDomain U)
    (d : ∀ n, Holomorphic (F n) U) (l : CompactLimit F f U) (n : ¬EqOn f 0 U)
    (c : IsCompact K) (s : K ⊆ V) (o : IsOpen V) (m : V ⊆ U) :
    ∃ W, IsOpen W ∧ K ⊆ W ∧ W ⊆ V ∧ ∃ N : ℕ, ∀ i ≥ N, count (F i) W = count f W ∧
      (W \ Good (F i)).Finite ∧ (W \ Good f).Finite := by
  have D := limitHolo u.1 d l
  let Y := {z ∈ V | z ∈ K ∨ f z ≠ 0}
  have O : IsOpen Y := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    by_cases e : f z = 0
    · obtain ⟨k,t⟩ := (p122_l05 u.1 u.2.isPreconnected D).resolve_left n z (m hz.1) e
      filter_upwards [o.eventually_mem hz.1,eventually_nhdsWithin_iff.mp (zeroGerm t)] with w hw j
      by_cases b : w = z
      · subst w; exact hz
      exact ⟨hw,.inr (j b)⟩
    filter_upwards [o.eventually_mem hz.1,(D _ (m hz.1)).continuousAt.eventually_ne e] with w hw j
    exact ⟨hw,.inr j⟩
  obtain ⟨A,i,j,t,k⟩ := lemma_6_3_7 O c (fun _ z => ⟨s z,.inl z⟩)
    (show Y \ K ⊆ U from fun _ h => m h.1.1)
  have h : NullIn A U := fun _ q => t _ (fun w => q (m w.1))
  have a : ∀ z ∈ trace A, f z ≠ 0 := fun _ q => (j q).1.2.resolve_left (j q).2
  have fin {g} (b : Holomorphic g U) (v : ∀ z ∈ trace A, g z ≠ 0) :
      (Filled A \ Good g).Finite :=
    (exercise_5_4_1 i.1 h (withoutPoles u.1 b) (goodTrace u.1 b v)).subset
      fun _ w => ⟨fun r => zero_ne_one (r.2.symm.trans w.1.2),w.2⟩
  refine ⟨Filled A,filledOpen i.1,k,fun z hz => ?_,eventually_atTop.mp ?_⟩
  · by_contra b
    exact zero_ne_one ((t z (fun w => b w.1)).symm.trans hz.2)
  exact (theorem_5_4_6 u.1 d l i h a).mono fun i v => ⟨v.1,fin (d i) v.2,fin D a⟩
abbrev StableLocalZeroCount := @exercise_6_3_14

theorem exercise_6_3_13 :
    ∃ (K : Set ℂ) (p : ℂ), IsCompact K ∧ p ∈ K ∧ connectedComponentIn K p = {p} ∧
      (∀ W ∈ 𝓝 p, ∃ z ∈ K \ {p}, z ∈ W) ∧
      ∀ A : Chain Kᶜ, Cycle A → Winding A p = 1 → ∃ z ∈ K \ {p}, Winding A z = 1 := by
  let f := fun n : ℕ => ((1/((n:ℝ)+1):ℝ):ℂ)
  let L := insert (0:ℂ) (range f)
  have t : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).ofReal
  have m : (0:ℂ) ∈ L := .inl rfl
  have j (n) : f n ∈ L \ {0} := ⟨.inr (mem_range_self n),by
    change f n ≠ 0; unfold f; apply Complex.ofReal_ne_zero.mpr; positivity⟩
  refine ⟨L,0,t.isCompact_insert_range,m,?_,fun _ h => ?_,fun A a e => ?_⟩
  · exact Subset.antisymm (fun x hx => countableConstant isPreconnected_connectedComponentIn
      (continuousOn_id (α := ℂ)) ((countable_range f).insert 0)
      (connectedComponentIn_subset L 0) hx (mem_connectedComponentIn m))
      (singleton_subset_iff.mpr (mem_connectedComponentIn m))
  · obtain ⟨n,k⟩ := (t.eventually (eventually_mem_set.mpr h)).exists
    exact ⟨_,j n,k⟩
  obtain ⟨i,k⟩ := (t.eventually (indexLocal a (show (0:ℂ) ∉ trace A from
    fun h => traceSubset A h m))).exists
  exact ⟨_,j i,k.2.trans e⟩
abbrev AccumulatingSingletonComponents := exercise_6_3_13

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
