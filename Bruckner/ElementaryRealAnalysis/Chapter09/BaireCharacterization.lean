import Bruckner.ElementaryRealAnalysis.Chapter09.BaireContinuity
import Bruckner.ElementaryRealAnalysis.Chapter09.FunctionLimits
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Topology.EMetricSpace.Paracompact

/-! §9.8, pp. 589–590. The strict rays are subsets of the domain subtype.
The interval hypothesis is needed for category, not for constructing the
continuous approximants from the rays. -/

namespace Bruckner.ElementaryRealAnalysis.Chapter09

open Set Filter Chapter06
open scoped Topology

def p611_l10 (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∃ F : ℕ → ℝ → ℝ, (∀ n, ContinuousOn (F n) I) ∧ PointwiseLimitOn F f I

abbrev BaireOneOn := p611_l10

theorem exercise_9_8_4 {f : ℝ → ℝ} {I : Set ℝ} (hf : BaireOneOn f I) (a : ℝ) :
    IsFσ {x : I | a < f x} ∧ IsFσ {x : I | f x < a} := by
  obtain ⟨F, hc, ht⟩ := hf
  exact p610_l42_levels (G := fun n => I.restrict (F n)) (g := I.restrict f)
    (fun n => (hc n).restrict) (fun x => ht x x.property) a

abbrev BaireOneStrictRaysAreFSigma := @exercise_9_8_4

variable {I : Set ℝ} {f : ℝ → ℝ}

private theorem baireOneOfSubtype {G : ℕ → I → ℝ} (hc : ∀ n, Continuous (G n))
    (ht : ∀ x : I, Tendsto (fun n => G n x) atTop (𝓝 (f x))) : BaireOneOn f I := by
  let F (n : ℕ) := Function.extend (Subtype.val : I → ℝ) (G n) (fun _ => 0)
  have he (n : ℕ) : I.restrict (F n) = G n :=
    funext fun x => Subtype.val_injective.extend_apply (G n) (fun _ => 0) x
  refine ⟨F, fun n => continuousOn_iff_continuous_restrict.mpr ?_, ?_⟩
  · rw [he n]
    exact hc n
  · intro x hx
    refine (ht ⟨x, hx⟩).congr' (Eventually.of_forall fun n => ?_)
    exact congrFun (he n).symm ⟨x, hx⟩

private theorem nearbyClosedMembership {A : Set I} (hA : IsClosed A) (x : I) :
    ∀ᶠ y in 𝓝 x, y ∈ A → x ∈ A := by
  by_cases hx : x ∈ A
  · exact Eventually.of_forall fun _ _ => hx
  · filter_upwards [hA.isOpen_compl.mem_nhds hx] with y hy
    exact fun h => (hy h).elim

/-- At stage `n` enforce the first `n+1` pairs of closed certificates.
Near `x` no new certificate in this finite list can become active. Thus
the constant `f x` is a local selection; convexity allows gluing. -/
theorem p611_l08 :
    BaireOneOn f I ↔ ∀ a : ℝ, IsFσ {x : I | a < f x} ∧ IsFσ {x : I | f x < a} := by
  refine ⟨exercise_9_8_4, fun hr => ?_⟩
  choose A hA eA using fun q : ℚ => (definition_6_18_iff _).mp (hr q).1
  choose B hB eB using fun q : ℚ => (definition_6_18_iff _).mp (hr q).2
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
  let T (n : ℕ) (x : I) : Set ℝ := {r | ∀ k ∈ Iic n,
    (x ∈ A (e k).1 (e k).2 → ((e k).1 : ℝ) < r) ∧
    (x ∈ B (e k).1 (e k).2 → r < ((e k).1 : ℝ))}
  have hconv (n : ℕ) (x : I) : Convex ℝ (T n x) := by
    refine convex_iff_ordConnected.mpr (ordConnected_def.mpr ?_)
    intro r hlo s hhi t ht k hk
    exact ⟨fun ha => ((hlo k hk).1 ha).trans_le ht.1,
      fun hb => ht.2.trans_lt ((hhi k hk).2 hb)⟩
  have hloc (n : ℕ) (x : I) : ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ T n y := by
    refine ⟨f x, ?_⟩
    simp only [T, mem_setOf_eq]
    refine (eventually_all_finite (Set.finite_Iic n)).mpr fun k _ => ?_
    filter_upwards [nearbyClosedMembership (hA (e k).1 (e k).2) x,
      nearbyClosedMembership (hB (e k).1 (e k).2) x] with y ha hb
    constructor
    · intro hy
      change x ∈ {z : I | ((e k).1 : ℝ) < f z}
      rw [eA (e k).1]
      exact mem_iUnion.mpr ⟨(e k).2, ha hy⟩
    · intro hy
      change x ∈ {z : I | f z < ((e k).1 : ℝ)}
      rw [eB (e k).1]
      exact mem_iUnion.mpr ⟨(e k).2, hb hy⟩
  choose G hG using fun n =>
    exists_continuous_forall_mem_convex_of_local_const (hconv n) (hloc n)
  refine baireOneOfSubtype (G := fun n x => G n x) (fun n => (G n).continuous) ?_
  intro x
  refine tendsto_order.mpr ⟨fun r hr => ?_, fun s hs => ?_⟩
  · obtain ⟨q, hrq, hq⟩ := exists_rat_btwn hr
    have hx : x ∈ ⋃ i, A q i := by rw [← eA q]; exact hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := he (q, i)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h := (hG n x k hn).1
    rw [hk] at h
    exact hrq.trans (h hi)
  · obtain ⟨q, hq, hqs⟩ := exists_rat_btwn hs
    have hx : x ∈ ⋃ i, B q i := by rw [← eB q]; exact hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨k, hk⟩ := he (q, i)
    filter_upwards [eventually_ge_atTop k] with n hn
    have h := (hG n x k hn).2
    rw [hk] at h
    exact (h hi).trans hqs

abbrev BaireOneIffFSigmaStrictRays := @p611_l08

-- On a maximal open region one Fσ set separates the two levels. A
-- continuity point on the closed remainder would enlarge the region.
private theorem separateLevels
    (hc : ∀ P : Set ℝ, P ⊆ I → IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) →
      P.Nonempty → ∃ x ∈ P, ContinuousWithinAt f P x)
    {a b : ℝ} (hab : a < b) :
    ∃ S : Set I, IsFσ S ∧ {x : I | b < f x} ⊆ S ∧ S ⊆ {x : I | a < f x} := by
  let 𝒰 : Set (Set I) := {V | IsOpen V ∧ ∃ S : Set I, IsFσ S ∧
    S ⊆ {x : I | a < f x} ∧ ∀ x ∈ V, b < f x → x ∈ S}
  let U := ⋃₀ 𝒰
  have ho : IsOpen U := isOpen_sUnion fun V hV => hV.1
  obtain ⟨T, hT, hsub, he⟩ :=
    TopologicalSpace.isOpen_sUnion_countable 𝒰 (fun V hV => hV.1)
  letI : Countable T := hT.to_subtype
  choose E hE hlow hhigh using fun V : T => (hsub V.property).2
  let S := ⋃ V : T, E V
  have hS : IsFσ S := IsFσ.iUnion hE
  have hSA : S ⊆ {x : I | a < f x} := iUnion_subset hlow
  have hcover (x : I) (hx : x ∈ U) (hb : b < f x) : x ∈ S := by
    change x ∈ ⋃₀ 𝒰 at hx
    rw [← he] at hx
    obtain ⟨V, hV, hxV⟩ := mem_sUnion.mp hx
    exact mem_iUnion.mpr ⟨⟨V, hV⟩, hhigh ⟨V, hV⟩ x hxV hb⟩
  refine ⟨S, hS, ?_, hSA⟩
  intro w hw
  by_cases hwU : w ∈ U
  · exact hcover w hwU hw
  exfalso
  let P := (Subtype.val : I → ℝ) '' Uᶜ
  have hPI : P ⊆ I := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hP : IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) := by
    rw [show (Subtype.val : I → ℝ) ⁻¹' P = Uᶜ from preimage_image_eq _ Subtype.val_injective]
    exact ho.isClosed_compl
  obtain ⟨x, hx, hcx⟩ := hc P hPI hP ⟨w, w, hwU, rfl⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hr : ∃ R : Set ℝ, IsOpen R ∧ f y ∈ R ∧ (R ⊆ Ioi a ∨ R ⊆ Iio b) := by
    by_cases h : a < f y
    · exact ⟨Ioi a, isOpen_Ioi, h, Or.inl Subset.rfl⟩
    · exact ⟨Iio b, isOpen_Iio, (le_of_not_gt h).trans_lt hab, Or.inr Subset.rfl⟩
  obtain ⟨R, hR, hyR, hside⟩ := hr
  obtain ⟨W, hW, hyW, hWR⟩ := mem_nhdsWithin.mp
    (hcx.preimage_mem_nhdsWithin (hR.mem_nhds hyR))
  let V := (Subtype.val : I → ℝ) ⁻¹' W
  have hV : IsOpen V := hW.preimage continuous_subtype_val
  have hVR (z : I) (hz : z ∈ V) (hn : z ∉ U) : f z ∈ R :=
    hWR ⟨hz, z, hn, rfl⟩
  have hgood : V ∈ 𝒰 := by
    refine ⟨hV, ?_⟩
    rcases hside with h | h
    · refine ⟨S ∪ (V ∩ Uᶜ), ?_, ?_, ?_⟩
      · have hvσ : IsFσ V := hV.isClosed_compl.isGδ
        unfold IsFσ
        rw [compl_union]
        exact IsGδ.inter hS (IsFσ.inter hvσ (IsFσ.of_isClosed ho.isClosed_compl))
      · rintro z (hz | ⟨hz, hn⟩)
        · exact hSA hz
        · exact h (hVR z hz hn)
      · intro z hz hb
        by_cases hu : z ∈ U
        · exact Or.inl (hcover z hu hb)
        · exact Or.inr ⟨hz, hu⟩
    · refine ⟨S, hS, hSA, fun z hz hb => hcover z ?_ hb⟩
      by_contra hn
      exact hb.not_ge (le_of_lt (h (hVR z hz hn)))
  exact hy (mem_sUnion.mpr ⟨V, hgood, hyW⟩)

private theorem upperRayOfClosedContinuity
    (hc : ∀ P : Set ℝ, P ⊆ I → IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) →
      P.Nonempty → ∃ x ∈ P, ContinuousWithinAt f P x)
    (a : ℝ) : IsFσ {x : I | a < f x} := by
  choose S hS hleft hright using fun n : ℕ =>
    separateLevels hc (show a < a + 1 / ((n : ℝ) + 1) from lt_add_of_pos_right _ (by positivity))
  have he : {x : I | a < f x} = ⋃ n, S n := by
    refine Subset.antisymm ?_ (iUnion_subset hright)
    intro x hx
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (show a < f x from hx))
    exact mem_iUnion.mpr ⟨n, hleft n (show a + 1 / ((n : ℝ) + 1) < f x by linarith only [hn])⟩
  rw [he]
  exact IsFσ.iUnion hS

theorem p611_l06 (hI : I.OrdConnected) :
    BaireOneOn f I ↔ ∀ P : Set ℝ, P ⊆ I → IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) →
      Dense {x : P | ContinuousAt (P.restrict f) x} ∧
        IsGδ {x : P | ContinuousAt (P.restrict f) x} := by
  constructor
  · rintro ⟨F, hc, ht⟩ P hPI hP
    exact p611_l04 (G := fun n => I.restrict (F n)) (g := I.restrict f) hI
      (fun n => (hc n).restrict) (fun x => ht x x.property) hPI hP
  · intro h
    have hc : ∀ P : Set ℝ, P ⊆ I → IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) →
        P.Nonempty → ∃ x ∈ P, ContinuousWithinAt f P x := by
      intro P hPI hP hne
      letI : Nonempty P := hne.to_subtype
      obtain ⟨x, hx⟩ := (h P hPI hP).1.nonempty
      exact ⟨x, x.property, (continuousWithinAt_iff_continuousAt_restrict f x.property).mpr hx⟩
    apply p611_l08.mpr
    intro a
    refine ⟨upperRayOfClosedContinuity hc a, ?_⟩
    have hn : ∀ P : Set ℝ, P ⊆ I → IsClosed ((Subtype.val : I → ℝ) ⁻¹' P) →
        P.Nonempty → ∃ x ∈ P, ContinuousWithinAt (fun y => -f y) P x := by
      intro P hPI hP hne
      obtain ⟨x, hx, hcx⟩ := hc P hPI hP hne
      exact ⟨x, hx, hcx.neg⟩
    simpa only [neg_lt_neg_iff] using upperRayOfClosedContinuity hn (-a)

abbrev BaireOneIffDenseContinuityOnClosedSubsets := @p611_l06

-- A chord towards a fixed point of the interval gives a continuous
-- approximation to the derivative times the displacement to that point.
private theorem derivativeTimesDisplacement {D : ℝ → ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) {a : ℝ} (ha : a ∈ I) :
    BaireOneOn (fun x => D x * (a - x)) I := by
  let t (n : ℕ) := 1 / ((n : ℝ) + 1)
  have ht (n : ℕ) : t n ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by unfold t; positivity, ?_⟩
    simpa only [div_one] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1)
      (show (1 : ℝ) ≤ (n : ℝ) + 1 from le_add_of_nonneg_left (Nat.cast_nonneg n))
  have hz : Tendsto t atTop (𝓝[Ioc 0 1] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ht⟩
  have hc : ContinuousOn f I := fun x hx => (hd x hx).continuousWithinAt
  have hconv : Convex ℝ I := hI.convex
  refine ⟨fun n x => (f (AffineMap.lineMap x a (t n)) - f x) / t n, ?_, ?_⟩
  · intro n
    have hline : Continuous (fun x : ℝ => AffineMap.lineMap x a (t n)) := by
      simp only [AffineMap.lineMap_apply_ring]
      exact (continuous_const.mul continuous_id).add continuous_const
    have hmap : MapsTo (fun x : ℝ => AffineMap.lineMap x a (t n)) I I :=
      fun _ hx => hconv.lineMap_mem hx ha (Ioc_subset_Icc_self (ht n))
    exact ((hc.comp hline.continuousOn hmap).sub hc).div_const (t n)
  · intro x hx
    have hp : HasDerivWithinAt (f ∘ AffineMap.lineMap x a) (D x * (a - x))
        (Ioc 0 1) (0 : ℝ) :=
      (hd x hx).comp_of_eq 0 AffineMap.hasDerivWithinAt_lineMap
        (fun _ hu => hconv.lineMap_mem hx ha (Ioc_subset_Icc_self hu))
        (AffineMap.lineMap_apply_zero x a).symm
    have hl := (hasDerivWithinAt_iff_tendsto_slope'
      (show (0 : ℝ) ∉ Ioc 0 1 by simp)).mp hp
    refine (hl.comp hz).congr' (Eventually.of_forall fun n => ?_)
    simp only [Function.comp_apply, slope_def_field, AffineMap.lineMap_apply_zero, sub_zero]

/-- Two different anchors remove the variable displacement without
dividing by a quantity which can vanish at an endpoint. -/
theorem p611_l11 {D : ℝ → ℝ} (hI : I.OrdConnected)
    (hd : ∀ x ∈ I, HasDerivWithinAt f (D x) I x) : BaireOneOn D I := by
  rcases I.subsingleton_or_nontrivial with hs | hs
  · exact ⟨fun _ => D, fun _ => hs.continuousOn D, fun _ _ => tendsto_const_nhds⟩
  obtain ⟨a, ha, b, hb, hab⟩ := hs.exists_lt
  obtain ⟨A, hA, ha'⟩ := derivativeTimesDisplacement hI hd ha
  obtain ⟨B, hB, hb'⟩ := derivativeTimesDisplacement hI hd hb
  refine ⟨fun n x => (A n x - B n x) / (a - b),
    fun n => ((hA n).sub (hB n)).div_const (a - b), ?_⟩
  intro x hx
  have h := ((ha' x hx).sub (hb' x hx)).div_const (a - b)
  have he : (D x * (a - x) - D x * (b - x)) / (a - b) = D x := by
    apply (div_eq_iff (sub_ne_zero.mpr hab.ne)).mpr
    ring
  rw [he] at h
  exact h

abbrev DerivativesOnIntervalsAreBaireOne := @p611_l11

-- Fill in the gaps of the domain to obtain a real interval, then pull
-- its Fσ representation back to the original domain.
private theorem relativeIntervalFSigma {p : I → Prop}
    (h : ∀ x y z : I, x.val ≤ y.val → y.val ≤ z.val → p x → p z → p y) :
    IsFσ {x : I | p x} := by
  let J : Set ℝ := {r | ∃ x z : I, p x ∧ p z ∧ x.val ≤ r ∧ r ≤ z.val}
  have hj : J.OrdConnected := by
    refine ordConnected_def.mpr ?_
    rintro r ⟨x, _, hx, _, hxr, _⟩ s ⟨_, z, _, hz, _, hsz⟩ t ht
    exact ⟨x, z, hx, hz, hxr.trans ht.1, ht.2.trans hsz⟩
  have hJ : IsFσ J := by
    have hσ := exercise_6_6_5_d {J} (finite_singleton J) (by
      intro K hK
      rw [mem_singleton_iff] at hK
      rw [hK]
      exact hj)
    rwa [sUnion_singleton] at hσ
  have he : {x : I | p x} = (Subtype.val : I → ℝ) ⁻¹' J := by
    ext y
    constructor
    · intro hy
      exact ⟨y, y, hy, hy, le_rfl, le_rfl⟩
    · rintro ⟨x, z, hx, hz, hxy, hyz⟩
      exact h x y z hxy hyz hx hz
  rw [he]
  change IsGδ ((Subtype.val : I → ℝ) ⁻¹' Jᶜ)
  exact IsGδ.preimage continuous_subtype_val hJ

theorem p611_l12 (hf : Chapter05.MonotonicOn f I) : BaireOneOn f I := by
  apply p611_l08.mpr
  intro a
  constructor
  · refine relativeIntervalFSigma (I := I) (p := fun x => a < f x) ?_
    intro x y z hxy hyz hx hz
    rcases hf with h | h
    · exact hx.trans_le (h x.property y.property hxy)
    · exact hz.trans_le (h y.property z.property hyz)
  · refine relativeIntervalFSigma (I := I) (p := fun x => f x < a) ?_
    intro x y z hxy hyz hx hz
    rcases hf with h | h
    · exact (h y.property z.property hyz).trans_lt hz
    · exact (h x.property y.property hxy).trans_lt hx

abbrev MonotonicFunctionsAreBaireOne := @p611_l12

end Bruckner.ElementaryRealAnalysis.Chapter09
