import Bartle.RealAnalysis.Chapter11.CompactExercises
import Mathlib.Topology.UniformSpace.HeineCantor

namespace Bartle.RealAnalysis.Chapter11
noncomputable section
open Set Topology Chapter04 Chapter05

variable {A K U V : Set ℝ} {c : ℝ} {f : ℝ → ℝ}

theorem lemma_11_3_1 (_ : c ∈ A) : ContinuousWithinAt f A c ↔
    ∀ U ∈ 𝓝 (f c), ∃ V ∈ 𝓝 c, ∀ x ∈ V ∩ A, f x ∈ U := by
  constructor
  · intro h U p
    obtain ⟨V,q,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp (h p)
    exact ⟨V,q,fun _ hx => s hx⟩
  · intro h U p
    obtain ⟨V,q,s⟩ := h U p
    exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨V,q,fun x hx => s x hx⟩

theorem p336_l18 : ((∀ x ∈ V ∩ A, f x ∈ U) ↔ f '' (V ∩ A) ⊆ U) ∧
    (f '' (V ∩ A) ⊆ U ↔ V ∩ A ⊆ f ⁻¹' U) :=
  ⟨by rw [Set.image_subset_iff]; rfl,image_subset_iff⟩

theorem theorem_11_3_2 : ContinuousOn f A ↔
    ∀ G, IsOpen G → ∃ H, IsOpen H ∧ H ∩ A = f ⁻¹' G ∩ A := by
  rw [continuousOn_iff']
  constructor <;> intro h G o <;> obtain ⟨H,p,e⟩ := h G o <;> exact ⟨H,p,e.symm⟩

theorem p336_l35_counterexample : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc 0 1) ∧
    IsOpen (univ : Set ℝ) ∧ (0:ℝ) ∈ Icc (0:ℝ) 1 ∧
    ¬ ∃ V : Set ℝ, IsOpen V ∧ 0 ∈ V ∧
        V ⊆ (fun _ : ℝ => (0:ℝ)) ⁻¹' univ ∩ Icc 0 1 := by
  refine ⟨continuousOn_const,isOpen_univ,by simp,?_⟩
  rintro ⟨V,o,h,s⟩
  obtain ⟨y,p,e⟩ := example_11_1_3_d.2 V (o.mem_nhds h)
  exact e (s p).2

theorem p336_l35_corrected (h : ContinuousOn f A) (hc : c ∈ A) (o : IsOpen U)
    (p : f c ∈ U) : ∃ V, IsOpen V ∧ c ∈ V ∧ V ∩ A ⊆ f ⁻¹' U ∩ A := by
  obtain ⟨V,m,e⟩ := theorem_11_3_2.mp h U o
  exact ⟨V,m,(show c ∈ V ∩ A by rw [e]; exact ⟨p,hc⟩).1,e.subset⟩

theorem corollary_11_3_3 : Continuous f ↔ ∀ G, IsOpen G → IsOpen (f ⁻¹' G) :=
  continuous_def

theorem p336_l50 :
    Continuous (fun x : ℝ => x^2+1) ∧ IsOpen (Ioo (-1:ℝ) 1) ∧
    (fun x : ℝ => x^2+1) '' Ioo (-1) 1 = Ico 1 2 ∧ ¬ IsOpen (Ico (1:ℝ) 2) := by
  refine ⟨by fun_prop,isOpen_Ioo,?_,fun h => ?_⟩
  · ext y
    constructor
    · rintro ⟨x,⟨l,r⟩,rfl⟩
      exact ⟨by nlinarith [sq_nonneg x],by nlinarith [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]⟩
    · rintro ⟨l,r⟩
      refine ⟨Real.sqrt (y-1),⟨by linarith [Real.sqrt_nonneg (y-1)],
        (Real.sqrt_lt' one_pos).mpr (by linarith)⟩,?_⟩
      dsimp only
      rw [Real.sq_sqrt (by linarith)]; ring
  · have e := h.interior_eq
    rw [interior_Ico] at e
    have := congrArg (fun s => (1:ℝ) ∈ s) e
    norm_num at this

theorem theorem_11_3_4 (k : IsCompact K) (h : ContinuousOn f K) :
    IsCompact (f '' K) := k.image_of_continuousOn h

theorem theorem_11_3_5_1 (k : IsCompact K) (h : ContinuousOn f K) : Bounded f K :=
  p141_l81.mpr (theorem_11_2_5.mp (theorem_11_3_4 k h)).2

theorem theorem_11_3_5_2 (k : IsCompact K) (e : K.Nonempty) (h : ContinuousOn f K) :
    (∃ a ∈ K, IsLeast (f '' K) (f a)) ∧ ∃ b ∈ K, IsGreatest (f '' K) (f b) := by
  obtain ⟨l,r⟩ := exercise_11_2_10 (theorem_11_3_4 k h) (e.image f)
  obtain ⟨a,ha,ea⟩ := l.1
  obtain ⟨b,hb,eb⟩ := r.1
  exact ⟨⟨a,ha,ea.symm ▸ l⟩,b,hb,eb.symm ▸ r⟩

theorem p337_l44_counterexample :
    let S := Icc (0:ℝ) 1 ∪ {2}
    IsCompact S ∧ ContinuousOn id S ∧ (id '' S).Infinite ∧ ¬ Accum (id '' S) (sSup (id '' S)) := by
  intro S
  rw [image_id]
  have e : IsGreatest S 2 := by
    refine ⟨Or.inr rfl,?_⟩
    rintro x (p|p)
    · linarith [p.2]
    · exact (mem_singleton_iff.mp p).le
  rw [e.csSup_eq]
  refine ⟨isCompact_Icc.union isCompact_singleton,continuousOn_id,
    (Icc_infinite zero_lt_one).mono subset_union_left,finiteNear (lt_mem_nhds (by norm_num : (1:ℝ)<2)) ?_⟩
  apply (finite_singleton (2:ℝ)).subset
  rintro x ⟨p,q|q⟩
  · exact ((not_lt_of_ge q.2) p).elim
  · exact q

theorem p337_l44_corrected (e : A.Nonempty) (b : BddAbove A) (p : sSup A ∉ A) :
    Accum A (sSup A) := by
  apply definition_4_1_1.mpr
  intro ε h
  obtain ⟨x,hx,q⟩ := exists_lt_of_lt_csSup e (sub_lt_self _ h)
  exact ⟨x,hx,fun eq => p (eq ▸ hx),by rw [abs_lt]; constructor <;> linarith [le_csSup b hx]⟩

theorem theorem_11_3_5_3 (k : IsCompact K) (h : ContinuousOn f K) :
    UniformContinuousOn f K := k.uniformContinuousOn_of_continuous h

theorem p337_l50 {ε : ℝ} (p : 0 < ε) (k : IsCompact K) (e : K.Nonempty)
    (h : ContinuousOn f K) : ∃ (s : Finset K) (d : K → ℝ) (δ : ℝ),
      s.Nonempty ∧ (∀ u, 0 < d u) ∧ IsLeast ((fun u => d u/2) '' (s : Set K)) δ ∧
      0 < δ ∧ (∀ x ∈ K, ∃ u ∈ s, |x-(u:ℝ)| < d u/2) ∧
      ∀ x ∈ K, ∀ y ∈ K, |x-y| < δ → |f x-f y| < ε := by
  classical
  choose d hd D using fun u : K =>
    (definition_5_1_1 u.property).mp (h _ u.property) _ (half_pos p)
  obtain ⟨s,hs⟩ := k.elim_finite_subcover (fun u : K => Metric.ball (u:ℝ) (d u/2))
    (fun _ => Metric.isOpen_ball) (fun x hx => mem_iUnion.mpr
      ⟨⟨x,hx⟩,Metric.mem_ball_self (half_pos (hd _))⟩)
  have E (x : ℝ) (hx : x ∈ K) : ∃ u ∈ s, |x-(u:ℝ)| < d u/2 := by
    simpa [Metric.mem_ball,Real.dist_eq] using hs hx
  obtain ⟨x,hx⟩ := e
  obtain ⟨u,hu,_⟩ := E x hx
  obtain ⟨v,hv,m⟩ := s.exists_min_image (fun u => d u/2) ⟨u,hu⟩
  refine ⟨s,d,d v/2,⟨u,hu⟩,hd,⟨⟨v,hv,rfl⟩,?_⟩,half_pos (hd v),E,?_⟩
  · rintro _ ⟨w,hw,rfl⟩; exact m w hw
  · intro a ha b hb l
    obtain ⟨w,hw,t⟩ := E a ha
    have A := D w a ha (t.trans (half_lt_self (hd w)))
    have B := D w b hb (by
      linarith [abs_sub_le b a (w:ℝ),abs_sub_comm b a,m w hw])
    linarith [abs_sub_le (f a) (f w) (f b),abs_sub_comm (f w) (f b)]

theorem theorem_11_3_6 (k : IsCompact K) (i : InjOn f K) (h : ContinuousOn f K) :
    ContinuousOn (Function.invFunOn f K) (f '' K) := by
  apply continuousOn_iff_isClosed.mpr
  intro F c
  refine ⟨f '' (K ∩ F),((k.inter_right c).image_of_continuousOn
    (h.mono inter_subset_left)).isClosed,?_⟩
  ext y
  by_cases m : y ∈ f '' K
  · obtain ⟨x,hx,rfl⟩ := m
    simp only [mem_inter_iff,mem_preimage,i.leftInvOn_invFunOn hx,
      mem_image_of_mem f hx,and_true]
    exact ⟨fun p => ⟨x,⟨hx,p⟩,rfl⟩,fun ⟨y,p,e⟩ => (i p.1 hx e) ▸ p.2⟩
  · simp [m]

abbrev PointNeighborhoodContinuity := @lemma_11_3_1
abbrev RelativeImageTests := @p336_l18
abbrev RelativeOpenPreimages := @theorem_11_3_2
abbrev SegmentRelativeWitness := @p336_l35_counterexample
abbrev RelativeOpenWitness := @p336_l35_corrected
abbrev GlobalOpenPreimages := @corollary_11_3_3
abbrev ShiftedSquareNotOpen := @p336_l50
abbrev PreserveCompactness := @theorem_11_3_4
abbrev CompactDomainBound := @theorem_11_3_5_1
abbrev CompactDomainExtrema := @theorem_11_3_5_2
abbrev IsolatedMaximum := @p337_l44_counterexample
abbrev MissingSupremumAccumulates := @p337_l44_corrected
abbrev CompactDomainUniformity := @theorem_11_3_5_3
abbrev FiniteHalfRadiusMinimum := @p337_l50
abbrev CompactContinuousInverse := @theorem_11_3_6

end
end Bartle.RealAnalysis.Chapter11
