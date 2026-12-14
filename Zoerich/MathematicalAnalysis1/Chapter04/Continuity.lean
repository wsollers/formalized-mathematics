import Zoerich.MathematicalAnalysis1.Chapter03.Oscillation
import Zoerich.MathematicalAnalysis1.Chapter02.Line
import Mathlib.Analysis.Oscillation
import Mathlib.Topology.ContinuousMap.Basic

namespace Zoerich.MathematicalAnalysis1.Chapter04
noncomputable section
open Filter Topology Set Chapter03
open scoped ENNReal
variable {E : Set ℝ} {a b : ℝ} {f : ℝ → ℝ}

-- 170:5-31 definition NeighborhoodContinuity | The image of a sufficiently small neighborhood lies in the prescribed one.
theorem definition_4_1_0 : ContinuousAt f a ↔
    ∀ V ∈ 𝓝 (f a), ∃ U ∈ 𝓝 a, f '' U ⊆ V := by
  simp only [ContinuousAt,tendsto_def,image_subset_iff]
  exact ⟨fun h V v => ⟨_,h V v,Subset.rfl⟩,
    fun h V v => let ⟨_,u,k⟩ := h V v; mem_of_superset u k⟩

-- 170:32-36 claim BallTargets | Positive target radii suffice.
theorem p170_l32 : ContinuousAt f a ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 a, ∀ x ∈ U, |f x - f a| < ε := by
  simp only [Metric.continuousAt_iff',Real.dist_eq]
  exact ⟨fun h ε p => ⟨_,h ε p,fun _ i => i⟩,
    fun h ε p => let ⟨_,u,k⟩ := h ε p; mem_of_superset u fun x i => k x i⟩

-- 170:37-171:7 claim SymmetricTest | Both neighborhoods may be replaced by balls, with strict inequalities.
theorem p170_l37 : ContinuousAt f a ↔ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x : ℝ, |x-a| < δ → |f x-f a| < ε := by
  simp only [Metric.continuousAt_iff,Real.dist_eq]

-- 170:44-52 claim InscribedTarget | Choose a ball inside the target and use the same source neighborhood.
theorem p170_l44 (h : ContinuousAt f a) {V : Set ℝ} (v : V ∈ 𝓝 (f a)) :
    ∃ ε : ℝ, 0 < ε ∧ Metric.ball (f a) ε ⊆ V ∧
      ∃ U ∈ 𝓝 a, f '' U ⊆ Metric.ball (f a) ε := by
  obtain ⟨ε,p,k⟩ := Metric.mem_nhds_iff.mp v
  exact ⟨ε,p,k,definition_4_1_0.mp h _ (Metric.ball_mem_nhds _ p)⟩

-- 171:11-34 definition RelativeContinuity | Intersect an ambient neighborhood with the actual domain.
theorem definition_4_1_1 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ V ∈ 𝓝 (f a), ∃ U ∈ 𝓝 a, f '' (U ∩ E) ⊆ V := by
  simp only [ContinuousWithinAt,tendsto_def,mem_nhdsWithin_iff_exists_mem_nhds_inter,
    image_subset_iff]

-- 171:72-72 notation RelativeIntervalBase | Literal open-interval neighborhoods intersected with E give the same test.
theorem p171_l72 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ V, Chapter02.definition_2_2_7 (f a) V →
      ∃ U, Chapter02.definition_2_2_7 a U ∧ f '' (E ∩ U) ⊆ V := by
  rw [definition_4_1_1 ha]
  constructor
  · rintro h _ ⟨l,r,rfl,i,j⟩
    obtain ⟨W,w,k⟩ := h _ (Ioo_mem_nhds i j)
    obtain ⟨s,t,u,v⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
    exact ⟨Ioo s t,⟨s,t,rfl,u.1,u.2⟩,fun _ ⟨x,hx,e⟩ => k ⟨x,⟨v hx.2,hx.1⟩,e⟩⟩
  intro h W w
  obtain ⟨l,r,i,j⟩ := mem_nhds_iff_exists_Ioo_subset.mp w
  obtain ⟨_,⟨s,t,rfl,u,v⟩,k⟩ := h _ ⟨l,r,rfl,i.1,i.2⟩
  exact ⟨_,Ioo_mem_nhds u v,fun _ ⟨x,hx,e⟩ => j (k ⟨x,⟨hx.2,hx.1⟩,e⟩)⟩

-- 171:35-45 claim RelativeBallTargets | Ball targets with relative source neighborhoods.
theorem p171_l35 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 a, ∀ x ∈ U ∩ E, |f x-f a| < ε := by
  simp only [Metric.continuousWithinAt_iff',Real.dist_eq,Filter.Eventually,
    mem_nhdsWithin_iff_exists_mem_nhds_inter,subset_def,mem_setOf_eq]

-- 171:46-56 claim RelativeEpsilonDelta | The test includes the center but no points outside E.
theorem p171_l46 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ E, |x-a| < δ → |f x-f a| < ε := by
  simp only [Metric.continuousWithinAt_iff,Real.dist_eq]

-- 171:58-62 claim IsolatedContinuity | In the isolated case the relative neighborhood can be a singleton.
theorem p171_l58 (ha : a ∈ E) (h : ¬ accum E a) :
    (∃ U ∈ 𝓝 a, U ∩ E = {a}) ∧ ContinuousWithinAt f E a := by
  have z : 𝓝[E \ {a}] a = ⊥ := not_neBot.mp h
  obtain ⟨U,u,s⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp
    (show (∅ : Set ℝ) ∈ 𝓝[E \ {a}] a by rw [z]; simp)
  refine ⟨⟨U,u,Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨mem_of_mem_nhds u,ha⟩)⟩,
    continuousWithinAt_of_not_accPt (by rwa [accPt_principal_iff_nhdsWithin])⟩
  rintro x ⟨i,j⟩
  by_contra k
  exact s ⟨i,j,k⟩

-- 171:63-172:13 claim DeletedTest | At an accumulation point the deleted limit must equal the assigned value.
theorem p171_l63 (ha : a ∈ E) (h : accum E a) :
    ContinuousWithinAt f E a ↔ Tendsto f (approach E a) (𝓝 (f a)) :=
  continuousWithinAt_sdiff_self.symm

-- 172:14-27 claim CommuteWithLimits | Preservation of all approaching arguments characterizes continuity.
theorem p172_l14 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ (F : Filter ℝ) (g : ℝ → ℝ), Tendsto g F (𝓝[E] a) → Tendsto (f ∘ g) F (𝓝 (f a)) :=
  ⟨fun h _ _ t => h.tendsto.comp t,fun h => h _ id tendsto_id⟩

-- 172:28-39 claim UndeletedBase | Relative balls are a base even at an isolated point.
theorem p172_l28 (ha : a ∈ E) :
    (𝓝[E] a).HasBasis (fun r : ℝ => 0 < r) (fun r => Metric.ball a r ∩ E) ∧
    (ContinuousWithinAt f E a ↔ Tendsto f (𝓝[E] a) (𝓝 (f a))) :=
  ⟨Metric.nhdsWithin_basis_ball,Iff.rfl⟩

-- 172:40-41 claim CenterForcesLimit | The constant argument at the center forces the limit.
theorem p172_l40 (ha : a ∈ E) (h : Tendsto f (𝓝[E] a) (𝓝 b)) : b = f a :=
  tendsto_nhds_unique (h.mono_left (pure_le_nhdsWithin ha))
    (show Tendsto f (pure a) (𝓝 (f a)) by rw [Tendsto,map_pure]; exact pure_le_nhds _)

-- 172:42-52 claim ExistenceTest | An unspecified limit over the undeleted base suffices.
theorem p172_l42 (ha : a ∈ E) :
    ContinuousWithinAt f E a ↔ ∃ b, Tendsto f (𝓝[E] a) (𝓝 b) := by
  refine ⟨fun h => ⟨_,h⟩,?_⟩
  rintro ⟨b,t⟩
  rwa [p172_l40 ha t] at t

abbrev width (f : ℝ → ℝ) (E : Set ℝ) (a r : ℝ) :=
  osc f (Metric.ball a r ∩ E)

lemma width_lower {r : ℝ} (p : 0 < r) : oscillationWithin f E a ≤ width f E a r :=
  biInf_le Metric.ediam (mem_map.mpr (Metric.mem_nhdsWithin_iff.mpr
    ⟨r,p,subset_preimage_image _ _⟩))

lemma width_small {ε : ℝ≥0∞} (p : oscillationWithin f E a < ε) :
    ∃ r : ℝ, 0 < r ∧ width f E a r < ε := by
  simp only [oscillationWithin,iInf_lt_iff] at p
  obtain ⟨S,u,v⟩ := p
  obtain ⟨r,t,k⟩ := Metric.mem_nhdsWithin_iff.mp (mem_map.mp u)
  exact ⟨r,t,(Metric.ediam_mono (image_subset_iff.mpr k)).trans_lt v⟩

-- 172:53-56 claim SmallOscillations | Every positive real tolerance admits a relative neighborhood of smaller oscillation.
theorem p172_l53 (ha : a ∈ E) : ContinuousWithinAt f E a ↔
    ∀ ε : ℝ, 0 < ε → ∃ U ∈ 𝓝 a, osc f (U ∩ E) < ENNReal.ofReal ε := by
  constructor
  · intro h ε p
    obtain ⟨r,q,s⟩ := width_small (h.oscillationWithin_eq_zero.trans_lt
      (ENNReal.ofReal_pos.mpr p))
    exact ⟨_,Metric.ball_mem_nhds a q,s⟩
  intro h
  apply Metric.continuousWithinAt_iff.mpr
  intro ε p
  obtain ⟨U,u,v⟩ := h ε p
  obtain ⟨r,q,s⟩ := Metric.mem_nhds_iff.mp u
  refine ⟨r,q,fun x hx t => ?_⟩
  have k := (Metric.edist_le_ediam_of_mem
    (mem_image_of_mem f (show x ∈ U ∩ E from ⟨s t,hx⟩))
    (mem_image_of_mem f (show a ∈ U ∩ E from ⟨mem_of_mem_nhds u,ha⟩))).trans_lt v
  rw [edist_dist] at k
  exact lt_of_not_ge fun z => k.not_ge (ENNReal.ofReal_le_ofReal z)

-- 172:57-60 definition PointOscillation | The point quantity is the infimum of target diameters over the image filter.
abbrev definition_4_1_2 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) := oscillationWithin f E a

-- 173:4-8 remark SingletonOscillation | A singleton as a set has zero oscillation regardless of point oscillation.
theorem p173_l04 : osc f {a} = 0 := by simp [osc]

-- 173:9-11 claim RadiusOrder | Inclusion of sets and then increase of radius can only increase diameter.
theorem p173_l09 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :
    Monotone (osc f) ∧ Monotone (width f E a) :=
  ⟨fun _ _ h => Metric.ediam_mono (image_mono h),
    fun _ _ h => Metric.ediam_mono (image_mono (inter_subset_inter_left E (Metric.ball_subset_ball h)))⟩

-- 172:57-173:14 claim RadiusLimit | The decreasing-radius limit exists even when all diameters are infinite.
theorem p172_l57 (f : ℝ → ℝ) (E : Set ℝ) (a : ℝ) :
    Tendsto (width f E a) (𝓝[>] 0) (𝓝 (definition_4_1_2 f E a)) := by
  apply tendsto_order.2
  constructor
  · intro b h
    filter_upwards [self_mem_nhdsWithin] with r hr using h.trans_le (width_lower hr)
  intro b h
  obtain ⟨r,p,t⟩ := width_small h
  filter_upwards [Ioo_mem_nhdsGT p] with s hs using
    ((p173_l09 f E a).2 hs.2.le).trans_lt t

-- 173:11-14 claim InfiniteAlternative | A finite limit fails exactly when every positive radius has infinite width.
theorem p173_l11 : definition_4_1_2 f E a = ∞ ↔ ∀ r : ℝ, 0 < r → width f E a r = ∞ := by
  refine ⟨fun h _ p => top_unique (h.symm.trans_le (width_lower p)),fun h => ?_⟩
  by_contra n
  obtain ⟨r,p,t⟩ := width_small (lt_top_iff_ne_top.mpr n)
  exact t.ne (h r p)

-- 173:15-22 claim ZeroOscillation | Vanishing point oscillation is necessary and sufficient.
theorem p173_l15 (ha : a ∈ E) :
    ContinuousWithinAt f E a ↔ definition_4_1_2 f E a = 0 :=
  (OscillationWithin.eq_zero_iff_continuousWithinAt f ha).symm

-- 173:23-24 definition ContinuousOnSet | Require relative continuity at every member.
abbrev definition_4_1_3 (f : ℝ → ℝ) (E : Set ℝ) := ContinuousOn f E

-- 173:25-26 notation ContinuousFamily | C(E) consists of continuous maps from the subtype.
abbrev p173_l25 (E : Set ℝ) := ContinuousMap E ℝ

abbrev NeighborhoodContinuity := @definition_4_1_0
abbrev BallTargets := @p170_l32
abbrev SymmetricTest := @p170_l37
abbrev InscribedTarget := @p170_l44
abbrev RelativeContinuity := @definition_4_1_1
abbrev RelativeIntervalBase := @p171_l72
abbrev RelativeBallTargets := @p171_l35
abbrev RelativeEpsilonDelta := @p171_l46
abbrev IsolatedContinuity := @p171_l58
abbrev DeletedTest := @p171_l63
abbrev CommuteWithLimits := @p172_l14
abbrev UndeletedBase := @p172_l28
abbrev CenterForcesLimit := @p172_l40
abbrev ExistenceTest := @p172_l42
abbrev SmallOscillations := @p172_l53
abbrev PointOscillation := @definition_4_1_2
abbrev SingletonOscillation := @p173_l04
abbrev RadiusOrder := @p173_l09
abbrev RadiusLimit := @p172_l57
abbrev InfiniteAlternative := @p173_l11
abbrev ZeroOscillation := @p173_l15
abbrev ContinuousOnSet := @definition_4_1_3
abbrev ContinuousFamily := @p173_l25

end
end Zoerich.MathematicalAnalysis1.Chapter04
