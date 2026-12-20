import Lebl.BasicAnalysis1.Chapter03.Limits

noncomputable section
namespace Lebl.BasicAnalysis1.Chapter03
open Filter Set Real
open scoped Topology
variable {S A B : Set ℝ} {c d L : ℝ} {f g : ℝ → ℝ}

theorem exercise_3_1_1_a (hc : 0 ≤ c) : Cluster (Ici 0) c ∧ Limit (Ici 0) sqrt c √c := by
  refine ⟨clusterMono (A := Ioo 0 (c+1)) (fun _ h => h.1.le)
    (clusterIoo (by linarith) ⟨hc,by linarith⟩),?_⟩
  exact continuous_sqrt.continuousWithinAt
abbrev RootLimitFromDomain := @exercise_3_1_1_a
theorem exercise_3_1_1_b (c : ℝ) : Limit univ (fun x => x^2+x+1) c (c^2+c+1) :=
  ((example_3_1_5 c).add (tendsto_id.mono_left nhdsWithin_le_nhds)).add tendsto_const_nhds
abbrev QuadraticLimit := exercise_3_1_1_b
theorem exercise_3_1_1_c : Limit univ (fun x => x^2 * cos (1/x)) 0 0 :=
  damp (u := fun x => x^2) (by simpa using example_3_1_5 0) fun _ => abs_cos_le_one _
abbrev QuadraticDamping := exercise_3_1_1_c
theorem exercise_3_1_1_d : Diverges univ (fun x => sin (1/x)*cos (1/x)) 0 := by
  rintro ⟨l,t⟩
  have r (a : ℝ) (ha : 0 < a) : sin a * cos a = l := by
    apply readPhase ha t
    intro n
    simp [sample,one_div,sin_add_nat_mul_two_pi,cos_add_nat_mul_two_pi]
  have q := (r π pi_pos).trans (r (π/4) (by positivity)).symm
  rw [sin_pi,zero_mul,sin_pi_div_four,cos_pi_div_four] at q
  exact (show 0 < √2/2 * (√2/2) by positivity).ne q
abbrev OscillatoryProduct := exercise_3_1_1_d
theorem exercise_3_1_1_e : Limit univ (fun x => sin x * cos (1/x)) 0 0 :=
  damp (u := sin) (by simpa using (continuous_sin.continuousWithinAt
    (s := univ \ {0}) (x := 0)).tendsto) fun _ => abs_cos_le_one _
abbrev SineDamping := exercise_3_1_1_e

abbrev exercise_3_1_2 := @corollary_3_1_10
abbrev BoundsViaConstants := @exercise_3_1_2
abbrev exercise_3_1_3 := @corollary_3_1_11
abbrev TrappedLimit := @exercise_3_1_3
abbrev exercise_3_1_4 := @corollary_3_1_12
abbrev FourLimitOperations := @exercise_3_1_4
theorem exercise_3_1_5 (s : A ⊆ S) (a : Cluster A c) : Cluster S c := clusterMono s a
abbrev LargerDomainCluster := @exercise_3_1_5
theorem exercise_3_1_6 (s : A ⊆ S) (_ : Cluster A c) (_ : Cluster S c)
    (t : Limit S f c L) : Limit A f c L :=
  t.mono_left (nhdsWithin_mono _ (fun _ h => ⟨s h.1,h.2⟩))
abbrev SmallerDomainLimit := @exercise_3_1_6

def jump (x : ℝ) := if x < 0 then (1 : ℝ) else 0
theorem jumpSides (s : Ioo (-1) 1 ⊆ S) :
    SideLimit .left S jump 0 1 ∧ SideLimit .right S jump 0 0 ∧ Diverges S jump 0 := by
  have l : Cluster (S ∩ Iio 0) 0 :=
    clusterMono (A := Ioo (-1) 0) (fun _ hx => ⟨s ⟨hx.1,hx.2.trans zero_lt_one⟩,hx.2⟩)
      (clusterIoo (by norm_num) (by constructor <;> norm_num))
  have r : Cluster (S ∩ Ioi 0) 0 :=
    clusterMono (A := Ioo 0 1) (fun _ hx => ⟨s ⟨lt_trans (by norm_num) hx.1,hx.2⟩,hx.1⟩)
      (p113_l20.mpr ⟨le_rfl,zero_le_one⟩)
  have u : Limit (S ∩ Iio 0) jump 0 1 :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx =>
      (if_pos (show x < 0 from hx.1.2)).symm)
  have v : Limit (S ∩ Ioi 0) jump 0 0 :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun x hx =>
      (if_neg (not_lt_of_ge (show 0 < x from hx.1.2).le)).symm)
  refine ⟨⟨l,u⟩,⟨r,v⟩,?_⟩
  rintro ⟨L,t⟩
  obtain ⟨i,j⟩ := (proposition_3_1_17 l r).2.mp t
  exact one_ne_zero ((proposition_3_1_4 l u i.2).trans (proposition_3_1_4 r j.2 v))
theorem p119_l67 : SideLimit .left univ jump 0 1 ∧ SideLimit .right univ jump 0 0 ∧
    Diverges univ jump 0 := jumpSides (subset_univ _)
abbrev JumpSidesDisagree := p119_l67

theorem exercise_3_1_7 : Cluster (Icc 0 1) 0 ∧ Limit (Icc 0 1) jump 0 0 ∧
    Diverges (Icc (-1) 1) jump 0 ∧
    ∀ α : ℝ, 0 < α → (Icc 0 1 \ {0}) ∩ Ioo (-α) α ≠
      (Icc (-1) 1 \ {0}) ∩ Ioo (-α) α := by
  refine ⟨clusterMono Ioo_subset_Icc_self (p113_l20.mpr ⟨le_rfl,zero_le_one⟩),
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun _ hx =>
      (if_neg (not_lt_of_ge hx.1.1)).symm), (jumpSides Ioo_subset_Icc_self).2.2,?_⟩
  intro α e h
  obtain ⟨x,l,r⟩ := exists_between (max_lt (show (-1 : ℝ) < 0 by norm_num) (neg_lt_zero.mpr e))
  have m : x ∈ (Icc (-1) 1 \ {0}) ∩ Ioo (-α) α :=
    ⟨⟨⟨(le_max_left ..).trans l.le,r.le.trans zero_le_one⟩,r.ne⟩,
      (le_max_right ..).trans_lt l,r.trans e⟩
  rw [← h] at m
  exact r.not_ge m.1.1.1
abbrev RestrictedJump := exercise_3_1_7
abbrev p119_l45 := @exercise_3_1_6
abbrev RestrictionImplication := @p119_l45
abbrev p119_l54 := exercise_3_1_7
abbrev OneSidedRestrictionCounterexample := p119_l54
theorem exercise_3_1_8 : ∃ f g, Diverges univ f 0 ∧ Diverges univ g 0 ∧
    Limit univ (fun x => f x + g x) 0 0 := by
  refine ⟨jump,fun x => -jump x,p119_l67.2.2,?_,by simpa [Limit] using
    (tendsto_const_nhds (x := (0 : ℝ)) (f := punct univ 0))⟩
  rintro ⟨L,h⟩
  exact p119_l67.2.2 ⟨-L,by simpa using h.neg⟩
abbrev CancelDivergentSummands := exercise_3_1_8

theorem fillCenter (t : Limit B g d L) (eq : d ∈ B → g d = L) :
    Tendsto g (𝓝[B] d) (𝓝 L) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε e => ?_
  obtain ⟨δ,r,h⟩ := Metric.tendsto_nhdsWithin_nhds.mp t ε e
  refine ⟨δ,r,fun x hx v => ?_⟩
  by_cases k : x = d
  · subst x; rwa [eq hx,dist_self]
  exact h ⟨hx,k⟩ v
theorem exercise_3_1_9 (_ : Cluster A c) (_ : Cluster B d) (m : MapsTo f A B)
    (u : Limit A f c d) (v : Limit B g d L) (q : d ∈ B → g d = L) :
    Limit A (g ∘ f) c L :=
  (fillCenter v q).comp (tendsto_nhdsWithin_iff.mpr
    ⟨u,eventually_mem_nhdsWithin.mono fun _ hx => m hx.1⟩)
abbrev ComposeThroughCenter := @exercise_3_1_9

def weave (u v : ℕ → ℝ) (n : ℕ) := if n%2 = 0 then u (n/2) else v (n/2)
theorem weaveTraces {u v : ℕ → ℝ} (h : Tendsto (f ∘ weave u v) atTop (𝓝 L)) :
    Tendsto (f ∘ u) atTop (𝓝 L) ∧ Tendsto (f ∘ v) atTop (𝓝 L) := by
  constructor
  · refine (h.comp Chapter02.oddsStrict.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    simp [Function.comp,weave,Chapter02.odds]
  · refine (h.comp Chapter02.evensStrict.tendsto_atTop).congr' (Eventually.of_forall fun n => ?_)
    simp [Function.comp,weave,Chapter02.evens,show (2*n+1)/2 = n by omega]
theorem exercise_3_1_10 (h : ∀ u : ℕ → ℝ, ∃ L, Tendsto (f ∘ u) atTop (𝓝 L)) :
    ∀ x y, f x = f y := by
  intro x y
  obtain ⟨L,t⟩ := h (weave (fun _ => x) (fun _ => y))
  obtain ⟨u,v⟩ := weaveTraces t
  exact (tendsto_nhds_unique tendsto_const_nhds u).trans
    (tendsto_nhds_unique v tendsto_const_nhds)
abbrev AllImagesConvergeImpliesConstant := @exercise_3_1_10

theorem exercise_3_1_11 (hc : Cluster S c)
    (h : ∀ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) → Tendsto u atTop (𝓝 c) →
      ∃ L, Tendsto (f ∘ u) atTop (𝓝 L)) : ∃ L, Limit S f c L := by
  obtain ⟨u,hu,tu⟩ := proposition_3_1_2.mp hc
  obtain ⟨L,t⟩ := h u hu tu
  refine ⟨L,(lemma_3_1_7 hc).mpr fun v hv tv => ?_⟩
  have tw : Tendsto (weave u v) atTop (𝓝 c) := by
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨N,k⟩ := eventually_atTop.mp ((tu.eventually_mem hU).and (tv.eventually_mem hU))
    exact eventually_atTop.mpr ⟨2*N,fun n hn => by
      have z := k (n/2) (by omega)
      unfold weave; split; exact z.1; exact z.2⟩
  obtain ⟨M,m⟩ := h (weave u v) (fun n => by unfold weave; split; apply hu; apply hv) tw
  obtain ⟨i,j⟩ := weaveTraces m
  rw [tendsto_nhds_unique t i]
  exact j
abbrev UnspecifiedSequenceLimits := @exercise_3_1_11
abbrev exercise_3_1_12 := @proposition_3_1_17
abbrev TwoSidedCriterion := @exercise_3_1_12
theorem exercise_3_1_13 (hc : Cluster S c) (b : ∃ K, ∀ x ∈ S, |f x| ≤ K) :
    ∃ u : ℕ → ℝ, (∀ n, u n ∈ S \ {c}) ∧ Tendsto u atTop (𝓝 c) ∧
      ∃ L, Tendsto (f ∘ u) atTop (𝓝 L) := by
  obtain ⟨u,hu,tu⟩ := proposition_3_1_2.mp hc
  obtain ⟨K,hK⟩ := b
  obtain ⟨L,φ,m,t⟩ := Chapter02.theorem_2_3_8 (x := f ∘ u) ⟨K,fun n => hK _ (hu n).1⟩
  exact ⟨u ∘ φ,fun _ => hu _,tu.comp m.tendsto_atTop,L,t⟩
abbrev ConvergingImageSample := @exercise_3_1_13

theorem exercise_3_1_14 : ∃ f g : ℝ → ℝ, MapsTo f univ univ ∧ Limit univ f 0 0 ∧
    Limit univ g 0 0 ∧ g 0 ≠ 0 ∧ (∀ x, f x = 0) ∧ ¬Limit univ (g ∘ f) 0 0 := by
  refine ⟨fun _ => 0,resetOrigin,fun _ _ => trivial,tendsto_const_nhds,
    (p114_l15 (g := id) (fun _ hx => if_neg hx.2)).mpr
      (tendsto_id.mono_left nhdsWithin_le_nhds),by simp [resetOrigin],fun _ => rfl,?_⟩
  intro t
  have z := proposition_3_1_4 (clusterReal 0) t (show Limit univ (resetOrigin ∘ fun _ => 0) 0 1
    from by simpa [Function.comp_def,resetOrigin,Limit] using
      (tendsto_const_nhds (x := (1 : ℝ)) (f := punct univ 0)))
  exact zero_ne_one z
abbrev CompositionCenterCounterexample := exercise_3_1_14
abbrev p120_l50 := exercise_3_1_14
abbrev RepeatedCenterHint := p120_l50
theorem exercise_3_1_15 (h : ¬Cluster S c) (f : ℝ → ℝ) (L : ℝ) : Limit S f c L := by
  have b : punct S c = ⊥ := by
    by_contra ne
    exact h (accPt_principal_iff_nhdsWithin.mpr ⟨ne⟩)
  simp [Limit,b]
abbrev VacuousPuncture := @exercise_3_1_15
abbrev exercise_3_1_16_a := @corollary_3_1_13
abbrev AbsoluteValuePreservesLimits := @exercise_3_1_16_a
theorem exercise_3_1_16_b : ∃ f, Limit univ (fun x => |f x|) 0 1 ∧ Diverges univ f 0 := by
  refine ⟨fun x => 2*jump x-1,tendsto_const_nhds.congr' (Eventually.of_forall fun x => ?_),?_⟩
  · dsimp only [jump]; split <;> norm_num
  · rintro ⟨L,t⟩
    refine p119_l67.2.2 ⟨(L+1)/2, ((t.add_const 1).div_const 2).congr'
      (Eventually.of_forall fun x => ?_)⟩
    ring
abbrev AbsoluteLimitOnly := exercise_3_1_16_b

end Lebl.BasicAnalysis1.Chapter03
