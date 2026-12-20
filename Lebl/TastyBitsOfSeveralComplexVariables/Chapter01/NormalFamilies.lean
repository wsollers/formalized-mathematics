import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Boundary
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.Metrizable.ContinuousMap

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Filter Metric Set Function Complex Topology
open scoped Topology
variable {n k m : ℕ} {A : Set (Space n)} {B : Set (Space k)} {V : Set (Space m)}

lemma normalSubsequence {H E : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {A : Set H} (ha : IsOpen A) (F : ℕ → H → E) (hd : ∀ i, DifferentiableOn ℂ (F i) A)
    {M : ℝ} (hb : ∀ i, ∀ x ∈ A, ‖F i x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : H → E), StrictMono φ ∧
      TendstoLocallyUniformlyOn (F ∘ φ) g atTop A := by
  classical
  letI := ha.locallyCompactSpace
  let f (i : ℕ) : C(A, E) := ⟨fun x => F i x, (hd i).continuousOn.restrict⟩
  have he : Equicontinuous (fun g : ↥(range f) => (g.val : A → E)) := by
    intro x
    obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ha.mem_nhds x.property)
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    have ht : Tendsto (fun y : A => (M+M)/r * dist y.val x.val) (𝓝 x) (𝓝 0) := by
      simpa using ((continuous_subtype_val.continuousAt (x := x)).tendsto.dist
        (tendsto_const_nhds (x := x.val))).const_mul ((M+M)/r)
    filter_upwards [ht.eventually (gt_mem_nhds hε),
      continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds x.val hr)]
      with y hy hy'
    rintro ⟨_, i, rfl⟩
    rw [dist_comm]
    refine (dist_le_div_mul_dist_of_mapsTo_ball ((hd i).mono hs) ?_ hy').trans_lt hy
    intro z hz
    rw [mem_closedBall, dist_eq_norm_sub]
    exact norm_sub_le_of_le (hb i _ (hs hz)) (hb i _ x.property)
  have hclosed : IsClosedEmbedding (ContinuousMap.toUniformOnFunIsCompact
      (α := A) (β := E)) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOf_continuous CompactlyCoherentSpace.isCoherentWith
  have hcomp : IsCompact (closure (range f)) := by
    refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
      (𝔖 := {K : Set A | IsCompact K}) (F := fun g : C(A, E) => (g : A → E))
      (fun _ h => h) hclosed (fun K _ => he.equicontinuousOn K) ?_
    intro _ _ x _
    refine ⟨closedBall 0 M, isCompact_closedBall _ _, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact mem_closedBall_zero_iff.mpr (hb i _ x.property)
  obtain ⟨g, _, φ, hφ, ht⟩ := hcomp.tendsto_subseq (x := f) fun i =>
    subset_closure (mem_range_self i)
  refine ⟨φ, fun x => if hx : x ∈ A then g ⟨x,hx⟩ else 0, hφ, ?_⟩
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa [f, comp_def] using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp ht

theorem exercise_1_2_15 (ha : IsOpen A) (F : ℕ → Space n → ℂ)
    (hd : ∀ i, definition_1_1_2 A (F i)) {M : ℝ} (hb : ∀ i, ∀ x ∈ A, ‖F i x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : Space n → ℂ), StrictMono φ ∧ definition_1_1_2 A g ∧
      ∀ K ⊆ A, IsCompact K → TendstoUniformlyOn (F ∘ φ) g atTop K := by
  obtain ⟨φ, g, hφ, ht⟩ := normalSubsequence ha F (fun i => joint ha (hd i)) hb
  exact ⟨φ, g, hφ, holo_limit ha ht (fun i => hd (φ i)),
    (tendstoLocallyUniformlyOn_iff_forall_isCompact ha).mp ht⟩
abbrev Montel := @exercise_1_2_15

theorem p035_l56 (ha : IsOpen A) (F : ℕ → Space n → Space m)
    (hd : ∀ i, DifferentiableOn ℂ (F i) A) {M : ℝ} (hb : ∀ i, ∀ x ∈ A, ‖F i x‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (g : Space n → Space m), StrictMono φ ∧ DifferentiableOn ℂ g A ∧
      TendstoLocallyUniformlyOn (F ∘ φ) g atTop A := by
  obtain ⟨φ, g, hφ, ht⟩ := normalSubsequence ha F hd hb
  refine ⟨φ, g, hφ, (map_iff ha).mp (fun j => ?_), ht⟩
  exact holo_limit ha ((ContinuousLinearMap.proj j : Space m →L[ℂ] ℂ).uniformContinuous
    |>.comp_tendstoLocallyUniformlyOn ht) (fun i => (map_iff ha).mpr (hd (φ i)) j)
abbrev VectorMontel := @p035_l56

def discFree (V : Set (Space m)) :=
  ∀ g, definition_1_4_5 g → ¬ MapsTo g Chapter00.UnitDisc V

private lemma disc_rigid (ha : Chapter00.p006_l08 A) (hn : discFree (frontier V))
    {g : Space n → Space m} (hg : DifferentiableOn ℂ g A)
    (hm : MapsTo g A (frontier V)) {x y} (hx : x ∈ A) (hy : y ∈ A) : g y = g x := by
  obtain ⟨r, hr, hs⟩ := Metric.mem_nhds_iff.mp (ha.1.mem_nhds hx)
  have he : g =ᶠ[𝓝 x] (fun _ => g x) := by
    filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz
    let L := fun t : ℂ => x + (2*t) • (z-x)
    have hL : MapsTo L Chapter00.UnitDisc A := by
      intro t ht
      apply hs
      rw [mem_ball, dist_eq_norm_sub, show L t - x = (2*t) • (z-x) by simp [L],
        norm_smul, norm_mul]
      have ht' : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
      norm_num
      nlinarith [mem_ball_iff_norm.mp hz, norm_nonneg (z-x)]
    by_contra h
    refine hn (g ∘ L) ⟨hg.comp (by unfold L; fun_prop) hL,
      1/2, by norm_num [Chapter00.p009_l21.1], 0, mem_ball_self one_pos, ?_⟩ (hm.comp hL)
    simpa [L, show (2:ℂ)*(1/2) = 1 by norm_num] using h
  funext j
  exact p025_l23 ha ((map_iff ha.1).mpr hg j) (of_joint ha.1 (differentiableOn_const (g x j)))
    hx (he.mono fun _ e => congrFun e j) hy

private lemma frontier_exists [NeZero n] (ha : Chapter00.p006_l08 A)
    (hb : Bornology.IsBounded A) : (frontier A).Nonempty :=
  nonempty_frontier_iff.mpr ⟨ha.2.nonempty, fun e => hb.isCompact_closure.ne_univ
    (by rw [e, closure_univ])⟩

-- A nonzero difference between two slices would attain its maximum away
-- from the boundary. Work on a closed superlevel set, not boundary values of F.
private lemma boundary_vanish [NeZero k] (hb : Chapter00.p006_l08 B)
    (hB : Bornology.IsBounded B) {h : Space k → ℂ} (hd : definition_1_1_2 B h)
    (ht : ∀ s : ℕ → Space k, (∀ i, s i ∈ B) → ∀ b ∈ frontier B, Tendsto s atTop (𝓝 b) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (h ∘ s ∘ φ) atTop (𝓝 0)) : EqOn h 0 B := by
  intro z hz
  change h z = 0
  by_contra hne
  let K := {w ∈ B | ‖h z‖ ≤ ‖h w‖}
  have hs : closure K ⊆ B := by
    intro b hbk
    by_contra he
    have hbd : b ∈ frontier B :=
      ⟨closure_mono (show K ⊆ B from fun _ h => h.1) hbk, fun e => he (interior_subset e)⟩
    obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hbk
    obtain ⟨φ, _, hφ⟩ := ht s (fun i => (hs i).1) b hbd hlim
    have hh := ge_of_tendsto hφ.norm (Eventually.of_forall fun i => (hs (φ i)).2)
    simpa [hne] using hh
  have hc := (hB.subset (show K ⊆ B from fun _ h => h.1)).isCompact_closure
  have hz' : z ∈ closure K := subset_closure ⟨hz, le_rfl⟩
  obtain ⟨x, hx, hm⟩ := hc.exists_isMaxOn ⟨z, hz'⟩ ((p015_l90 hb.1 hd).mono hs).norm
  have hmax : IsLocalMax (norm ∘ h) x := by
    filter_upwards [hb.1.mem_nhds (hs hx)] with y hy
    rcases le_total ‖h z‖ ‖h y‖ with e | e
    · exact hm (subset_closure ⟨hy, e⟩)
    · exact e.trans (hm hz')
  have eq := theorem_1_2_8 hb hd (hs hx) hmax
  obtain ⟨b, hbd⟩ := frontier_exists hb hB
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.mp hbd.1
  obtain ⟨φ, _, hφ⟩ := ht s hs b hbd hlim
  exact hne ((eq z hz).trans (tendsto_nhds_unique
    (tendsto_const_nhds.congr (fun i => (eq _ (hs (φ i))).symm)) hφ))

lemma product_slices [NeZero k] (ha : Chapter00.p006_l08 A) (hb : Chapter00.p006_l08 B)
    (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hv : IsOpen V) (hV : Bornology.IsBounded V) (hn : discFree (frontier V))
    {F : Space n × Space k → Space m} (hd : DifferentiableOn ℂ F (A ×ˢ B))
    (hp : properOn (A ×ˢ B) V F) {x y z} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ B) :
    F (y,z) = F (x,z) := by
  have bdy := (lemma_1_4_7 (ha.1.prod hb.1) hv (hA.prod hB) hp.1 hp.2.1).mp hp
  obtain ⟨M, hm⟩ := hV.subset_closedBall 0
  have hd' (x) (hx : x ∈ A) (j : Fin m) : DifferentiableOn ℂ (fun z => F (x,z) j) B :=
    differentiableOn_pi.mp (hd.comp (f := fun z => (x,z)) (by fun_prop)
      (fun _ hz => ⟨hx,hz⟩)) j
  funext j
  apply sub_eq_zero.mp
  refine boundary_vanish hb hB (of_joint hb.1 ((hd' _ hy j).sub (hd' _ hx j))) ?_ hz
  intro s hs b hbd ht
  let G (i : ℕ) (x : Space n) := F (x,s i)
  obtain ⟨φ, g, hφ, hg, hlim⟩ := p035_l56 ha.1 G
    (fun i => hd.comp (f := fun x => (x,s i)) (by fun_prop) (fun _ hx => ⟨hx,hs i⟩))
    (M := M) (fun i _ hw => mem_closedBall_zero_iff.mp (hm (hp.2.1 ⟨hw,hs i⟩)))
  have mg : MapsTo g A (frontier V) := by
    intro w hw
    exact bdy (fun i => (w,s i)) (fun i => ⟨hw,hs i⟩) (w,b)
      (by rw [frontier_prod_eq]; exact Or.inl ⟨subset_closure hw,hbd⟩)
      (tendsto_const_nhds.prodMk_nhds ht) φ hφ _ (hlim.tendsto_at hw)
  refine ⟨φ, hφ, ?_⟩
  have h := ((continuous_apply j).continuousAt.tendsto.comp (hlim.tendsto_at hy)).sub
    ((continuous_apply j).continuousAt.tendsto.comp (hlim.tendsto_at hx))
  rw [disc_rigid ha hn hg mg hx hy, sub_self] at h
  exact h

theorem theorem_1_4_8 [NeZero n] [NeZero k] (ha : Chapter00.p006_l08 A)
    (hb : Chapter00.p006_l08 B) (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hv : IsOpen V) (hV : Bornology.IsBounded V) (hn : discFree (frontier V))
    {F : Space n × Space k → Space m} (hd : DifferentiableOn ℂ F (A ×ˢ B)) :
    ¬ properOn (A ×ˢ B) V F := by
  intro hp
  obtain ⟨x, hx⟩ := ha.2.nonempty
  obtain ⟨z, hz⟩ := hb.2.nonempty
  have hk := hp.2.2 {F (x,z)} (singleton_subset_iff.mpr (hp.2.1 ⟨hx,hz⟩)) isCompact_singleton
  have e : Prod.fst '' ((A ×ˢ B) ∩ F ⁻¹' {F (x,z)}) = A := by
    refine Subset.antisymm (by rintro _ ⟨w, hw, rfl⟩; exact hw.1.1) fun y hy => ?_
    exact ⟨(y,z), ⟨⟨hy,hz⟩, product_slices ha hb hA hB hv hV hn hd hp hx hy hz⟩, rfl⟩
  have hc : IsCompact A := e ▸ hk.image continuous_fst
  exact (frontier_exists ha hA).ne_empty
    (isClopen_iff_frontier_eq_empty.mp ⟨hc.isClosed,ha.1⟩)
abbrev NoProperMapFromProduct := @theorem_1_4_8

theorem exercise_1_4_5 [NeZero n] [NeZero k] (ha : Chapter00.p006_l08 A)
    (hb : Chapter00.p006_l08 B) (hA : Bornology.IsBounded A) (hB : Bornology.IsBounded B)
    (hv : Chapter00.p006_l08 V) (hV : Bornology.IsBounded V) (hn : discFree (frontier V)) :
    ¬ ∃ F : Space n × Space k → Space m, DifferentiableOn ℂ F (A ×ˢ B) ∧
      properOn (A ×ˢ B) V F := by
  rintro ⟨F,hd,hp⟩
  exact theorem_1_4_8 ha hb hA hB hv.1 hV hn hd hp
abbrev ProductDomainObstruction := @exercise_1_4_5

theorem theorem_1_4_4 {F : Space 2 → Space 2} (hf : definition_1_3_4 (UnitPolydisc 2) F) :
    ¬ properOn (UnitPolydisc 2) (UnitBall 2) F := by
  intro hp
  let L := fun p : Space 1 × Space 1 => ![p.1 0, p.2 0]
  let R := fun p : Space 2 => ((fun _ : Fin 1 => p 0), (fun _ : Fin 1 => p 1))
  let D := UnitPolydisc 1
  have hD := (p039_l08 1).2.2.1.1
  have hB := (p039_l08 1).2.2.2
  have hL : MapsTo L (D ×ˢ D) (UnitPolydisc 2) := by
    intro p h
    exact p013_l32.mpr (by
      simp [Fin.forall_fin_two, L, p013_l32.mp h.1 0, p013_l32.mp h.2 0])
  have hR : MapsTo R (UnitPolydisc 2) (D ×ˢ D) :=
    fun _ h => ⟨p013_l32.mpr fun _ => p013_l32.mp h 0,
      p013_l32.mpr fun _ => p013_l32.mp h 1⟩
  have hd : DifferentiableOn ℂ (F ∘ L) (D ×ˢ D) :=
    ((map_iff isOpen_ball).mp hf).comp
      (differentiableOn_pi.mpr fun i => by fin_cases i <;> simp [L] <;> fun_prop) hL
  refine theorem_1_4_8 hD hD hB hB (p039_l08 2).1.1.1 (p039_l08 2).2.1
    (fun g hg hm => proposition_1_4_6 hg fun _ h => p034_l16.mp (hm h)) hd
    ⟨hd.continuousOn, hp.2.1.comp hL, ?_⟩
  intro K hK hk
  have e : (D ×ˢ D) ∩ (F ∘ L) ⁻¹' K = R '' (UnitPolydisc 2 ∩ F ⁻¹' K) := by
    refine Subset.antisymm (fun p h => ⟨L p, ⟨hL h.1,h.2⟩, ?_⟩) ?_
    · ext i <;> fin_cases i <;> rfl
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨hR hp.1, by simpa [comp_apply, show L (R p) = p by funext j; fin_cases j <;> rfl]
        using (show F p ∈ K from hp.2)⟩
  rw [e]
  exact (hp.2.2 K hK hk).image (by unfold R; fun_prop)
abbrev Rothstein := @theorem_1_4_4

theorem p033_l27 {U V : Set (Space n)} (hu : IsOpen U) (hv : IsOpen V)
    {F G : Space n → Space n} (h : definition_1_4_1 U V F G) : properOn U V F := by
  refine ⟨((map_iff hu).mp h.1).continuousOn,h.2.2.1,fun K hK hk => ?_⟩
  obtain ⟨_,hg,hm,hm',hl,hr⟩ := h
  have e : U ∩ F ⁻¹' K = G '' K := by
    refine Subset.antisymm (fun x hx => ⟨F x,hx.2,hl hx.1⟩) ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hm' (hK hx),show F (G x) ∈ K by rw [hr (hK hx)]; exact hx⟩
  rw [e]
  exact hk.image_of_continuousOn (((map_iff hv).mp hg).continuousOn.mono hK)
abbrev ProperBiholomorphisms := @p033_l27

theorem p033_l03 (hn : 2 ≤ n) : ¬ p032_l27 (UnitPolydisc n) (UnitBall n) := by
  cases n with
  | zero => omega
  | succ k =>
    haveI : NeZero k := ⟨by omega⟩
    rintro ⟨hu,hv,F,G,h⟩
    have hp := p033_l27 hu.1 hv.1 h
    let L (p : Space 1 × Space k) : Space (k+1) := Fin.cons (p.1 0) p.2
    let R (x : Space (k+1)) : Space 1 × Space k := (fun _ => x 0,x ∘ Fin.succ)
    have hL : MapsTo L (UnitPolydisc 1 ×ˢ UnitPolydisc k) (UnitPolydisc (k+1)) := by
      intro x hx
      refine p013_l32.mpr ?_
      intro i; cases i using Fin.cases with
      | zero => exact p013_l32.mp hx.1 0
      | succ j => exact p013_l32.mp hx.2 j
    have hR : MapsTo R (UnitPolydisc (k+1)) (UnitPolydisc 1 ×ˢ UnitPolydisc k) :=
      fun _ hx => ⟨p013_l32.mpr fun _ => p013_l32.mp hx 0,
        p013_l32.mpr fun i => p013_l32.mp hx i.succ⟩
    have hdL : Differentiable ℂ L := by
      apply differentiable_pi.mpr
      intro i; cases i using Fin.cases <;> simp [L] <;> fun_prop
    have hd := ((map_iff hu.1).mp h.1).comp hdL.differentiableOn hL
    refine theorem_1_4_8 (p039_l08 1).2.2.1.1 (p039_l08 k).2.2.1.1
      (p039_l08 1).2.2.2 (p039_l08 k).2.2.2 hv.1 (p039_l08 _).2.1
      (fun g hg hm => proposition_1_4_6 hg fun _ h => p034_l16.mp (hm h)) hd
      ⟨hd.continuousOn,hp.2.1.comp hL,?_⟩
    intro K hK hk
    have e : (UnitPolydisc 1 ×ˢ UnitPolydisc k) ∩ (F ∘ L) ⁻¹' K =
        R '' (UnitPolydisc (k+1) ∩ F ⁻¹' K) := by
      refine Subset.antisymm (fun x hx => ⟨L x,⟨hL hx.1,hx.2⟩,?_⟩) ?_
      · apply Prod.ext
        · funext j; fin_cases j; rfl
        · funext j; simp [L,R]
      · rintro _ ⟨x,hx,rfl⟩
        have he : L (R x) = x := by funext j; cases j using Fin.cases <;> simp [L,R]
        exact ⟨hR hx.1,show F (L (R x)) ∈ K by rw [he]; exact hx.2⟩
    rw [e]
    exact (hp.2.2 K hK hk).image (by unfold R comp; fun_prop)
abbrev BallPolydiscInequivalence := @p033_l03

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
