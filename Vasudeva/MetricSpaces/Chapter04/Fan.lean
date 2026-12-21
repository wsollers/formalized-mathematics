import Vasudeva.MetricSpaces.Chapter04.Components

noncomputable section
namespace Vasudeva.MetricSpaces.Chapter04
open Set Filter Topology Chapter02

def arm (slope : ℝ) (domain : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ domain ∧ p.2 = p.1 * slope}
def spokes := ⋃ n : ℕ, arm (stepRadius n) (Icc 0 1)
def fan (base : Set ℝ) := spokes ∪ arm 0 base
def brokenFan (base : Set ℝ) := fan base \ {(0,0)}
def gradient (p : ℝ × ℝ) := p.2 / p.1

lemma connectedArm {D : Set ℝ} (connected : IsConnected D) (slope : ℝ) :
    IsConnected (arm slope D) := by
  have parametrization : arm slope D = (fun x => (x, x * slope)) '' D := by
    ext p
    constructor
    · exact fun member => ⟨p.1, member.1, Prod.ext rfl member.2.symm⟩
    · rintro ⟨x, member, rfl⟩; exact ⟨member, rfl⟩
  rw [parametrization]
  exact connected.image _ (by fun_prop)

theorem figure_4_3 (n : ℕ) :
    IsConnected (arm (stepRadius n) (Icc 0 1)) ∧
    (0,0) ∈ arm (stepRadius n) (Icc 0 1) ∧ (1,stepRadius n) ∈ arm (stepRadius n) (Icc 0 1) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, (x,x / ((n : ℝ)+1)) ∈ arm (stepRadius n) (Icc 0 1) := by
  refine ⟨connectedArm (isConnected_Icc zero_le_one) _, ⟨by norm_num, by simp⟩,
    ⟨by norm_num, by simp⟩, fun x member => ⟨member, ?_⟩⟩
  simp [stepRadius, div_eq_mul_inv]
abbrev FanSpokeCoordinates := figure_4_3

theorem p169_l23 : IsConnected spokes :=
  theorem_4_1_16_corrected (fun n => (figure_4_3 n).1)
    ⟨(0,0), mem_iInter.mpr fun n => (figure_4_3 n).2.1⟩
abbrev ConnectedSpokes := p169_l23

lemma alongSpokes (x : ℝ) :
    Tendsto (fun n => (x, x * stepRadius n)) atTop (𝓝 (x,0)) := by
  have heights : Tendsto (fun n => x * stepRadius n) atTop (𝓝 (x*0)) :=
    tendsto_const_nhds.mul radiusLimit
  rw [mul_zero] at heights
  exact tendsto_const_nhds.prodMk_nhds heights

theorem p169_l28 : closure spokes = fan (Ioc (0 : ℝ) 1) := by
  let draw := fun q : ℝ × ℝ => (q.1, q.1 * q.2)
  have compact : IsCompact (Icc (0 : ℝ) 1 ×ˢ reciprocalSet) :=
    isCompact_Icc.prod radiusLimit.isCompact_insert_range
  have closed : IsClosed (draw '' (Icc (0 : ℝ) 1 ×ˢ reciprocalSet)) :=
    (compact.image (by unfold draw; fun_prop)).isClosed
  apply Subset.antisymm
  · have covers : spokes ⊆ draw '' (Icc (0 : ℝ) 1 ×ˢ reciprocalSet) := by
      intro p member
      obtain ⟨n, onArm⟩ := mem_iUnion.mp member
      exact ⟨(p.1, stepRadius n), ⟨onArm.1, Or.inr ⟨n, rfl⟩⟩, Prod.ext rfl onArm.2.symm⟩
    intro p near
    obtain ⟨⟨x, slope⟩, ⟨rangeX, allowed⟩, rfl⟩ := closure_minimal covers closed near
    change slope = 0 ∨ slope ∈ range stepRadius at allowed
    rcases allowed with rfl | ⟨n, rfl⟩
    · rcases rangeX.1.eq_or_lt with atOrigin | positive
      · change (0 : ℝ) = x at atOrigin
        subst x
        exact .inl (mem_iUnion.mpr ⟨0, ⟨rangeX, by simp [draw]⟩⟩)
      · exact .inr ⟨⟨positive, rangeX.2⟩, rfl⟩
    · exact .inl (mem_iUnion.mpr ⟨n, ⟨rangeX, rfl⟩⟩)
  refine union_subset subset_closure ?_
  rintro ⟨x,y⟩ ⟨domain, height⟩
  change y = x * 0 at height
  rw [mul_zero] at height
  subst y
  exact mem_closure_of_tendsto (alongSpokes x) (Eventually.of_forall fun n =>
    mem_iUnion.mpr ⟨n, ⟨⟨domain.1.le, domain.2⟩, rfl⟩⟩)
abbrev SpokesClosureAddsAxis := p169_l28

lemma connectedFan {base : Set ℝ} (within : base ⊆ Ioc (0 : ℝ) 1) :
    IsConnected (fan base) := by
  apply theorem_4_1_13 p169_l23 subset_union_left
  rw [p169_l28]
  exact union_subset_union Subset.rfl (fun _ member => ⟨within member.1, member.2⟩)

theorem example_4_1_19_ii_connected : IsConnected (fan (Ioc (1/2 : ℝ) 1)) :=
  connectedFan (Ioc_subset_Ioc_left (by norm_num))
abbrev ConnectedHalfOpenFan := example_4_1_19_ii_connected

theorem p169_l25 :
    spokes ⊂ fan (Ioc (1/2 : ℝ) 1) ∧ fan (Ioc (1/2 : ℝ) 1) ⊂ closure spokes := by
  have missing {x : ℝ} (positive : 0 < x) : (x,0) ∉ spokes := by
    intro member
    obtain ⟨n, onRay⟩ := mem_iUnion.mp member
    exact (mul_pos positive (radiusPositive n)).ne onRay.2
  rw [p169_l28]
  have within : Ioc (1/2 : ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by norm_num)
  refine ⟨⟨subset_union_left, fun reverse => missing (x := 1) one_pos
    (reverse (.inr ⟨by norm_num, by norm_num⟩))⟩,
    ⟨union_subset_union Subset.rfl (fun _ member => ⟨within member.1, member.2⟩), ?_⟩⟩
  intro reverse
  have half : (1/2,0) ∈ fan (Ioc (0 : ℝ) 1) := .inr ⟨by norm_num, by norm_num⟩
  rcases reverse half with inclined | flat
  · exact missing (by norm_num) inclined
  exact lt_irrefl _ flat.1.1
abbrev StrictFanInclusions := p169_l25

variable {base : Set ℝ} {p : ℝ × ℝ}

lemma brokenDescription (within : base ⊆ Ioc (0 : ℝ) 1) :
    p ∈ brokenFan base ↔ p ∈ arm 0 base ∨ ∃ n, p ∈ arm (stepRadius n) (Ioc 0 1) := by
  constructor
  · rintro ⟨spoke | horizontal, notOrigin⟩
    · obtain ⟨n, member⟩ := mem_iUnion.mp spoke
      have positive : 0 < p.1 := member.1.1.lt_of_ne fun eq =>
        notOrigin (Prod.ext eq.symm (by rw [member.2, ← eq, zero_mul]))
      exact .inr ⟨n, ⟨positive, member.1.2⟩, member.2⟩
    · exact .inl horizontal
  · rintro (horizontal | ⟨n, member⟩)
    · exact ⟨.inr horizontal, fun eq => (within horizontal.1).1.ne'
        (congrArg Prod.fst (mem_singleton_iff.mp eq))⟩
    · exact ⟨.inl (mem_iUnion.mpr ⟨n, ⟨⟨member.1.1.le, member.1.2⟩, member.2⟩⟩),
        fun eq => member.1.1.ne' (congrArg Prod.fst (mem_singleton_iff.mp eq))⟩

lemma armGradient {D : Set ℝ} {slope : ℝ} (point : p ∈ arm slope D)
    (positive : 0 < p.1) : gradient p = slope := by
  unfold gradient
  rw [point.2, mul_comm, mul_div_cancel_right₀ _ positive.ne']

lemma brokenSlope (within : base ⊆ Ioc (0 : ℝ) 1) (point : p ∈ brokenFan base) :
    0 < p.1 ∧ gradient p ∈ reciprocalSet := by
  rcases (brokenDescription within).mp point with flat | ⟨n, inclined⟩
  · have positive := (within flat.1).1
    exact ⟨positive, .inl (armGradient flat positive)⟩
  exact ⟨inclined.1.1, .inr ⟨n, (armGradient inclined inclined.1.1).symm⟩⟩

lemma constantGradient {S : Set (ℝ × ℝ)} (within : base ⊆ Ioc (0 : ℝ) 1)
    (subset : S ⊆ brokenFan base) (together : IsPreconnected S) :
    (gradient '' S).Subsingleton := by
  apply reciprocalCountable.isTotallyDisconnected
  · rintro _ ⟨point, inside, rfl⟩
    exact (brokenSlope within (subset inside)).2
  exact together.image _ (continuous_snd.continuousOn.div continuous_fst.continuousOn
    fun _ inside => (brokenSlope within (subset inside)).1.ne')

theorem example_4_1_19_ii_puncture :
    ¬IsPreconnected (brokenFan (Ioc (1/2 : ℝ) 1)) := by
  have within : Ioc (1/2 : ℝ) 1 ⊆ Ioc 0 1 := Ioc_subset_Ioc_left (by norm_num)
  intro together
  have flat : (1,0) ∈ brokenFan (Ioc (1/2 : ℝ) 1) :=
    (brokenDescription within).mpr (.inl ⟨by norm_num, by norm_num⟩)
  have top : (1,1) ∈ brokenFan (Ioc (1/2 : ℝ) 1) :=
    (brokenDescription within).mpr (.inr ⟨0, ⟨by norm_num, by norm_num [stepRadius]⟩⟩)
  have impossible := constantGradient within Subset.rfl together
    (mem_image_of_mem gradient flat) (mem_image_of_mem gradient top)
  norm_num [gradient] at impossible
abbrev RemovingFanVertexDisconnects := example_4_1_19_ii_puncture

theorem example_4_1_19_ii_components (point : p ∈ brokenFan (Ioc (1/2 : ℝ) 1)) :
    connectedComponentIn (brokenFan (Ioc (1/2 : ℝ) 1)) p =
      if gradient p = 0 then arm 0 (Ioc (1/2) 1) else arm (gradient p) (Ioc 0 1) := by
  let base := Ioc (1/2 : ℝ) 1
  have within : base ⊆ Ioc (0 : ℝ) 1 := Ioc_subset_Ioc_left (by norm_num)
  let piece := fun q : ℝ × ℝ =>
    if gradient q = 0 then arm 0 base else arm (gradient q) (Ioc 0 1)
  have own (q : ℝ × ℝ) (member : q ∈ brokenFan base) :
      q ∈ piece q ∧ IsConnected (piece q) ∧ piece q ⊆ brokenFan base := by
    have positive := (brokenSlope within member).1
    rcases (brokenDescription within).mp member with flat | ⟨n, inclined⟩
    · simp only [piece, armGradient flat positive, if_true]
      exact ⟨flat, connectedArm (isConnected_Ioc (by norm_num)) _, fun _ inside =>
        (brokenDescription within).mpr (.inl inside)⟩
    · simp only [piece, armGradient inclined positive, if_neg (radiusPositive n).ne']
      exact ⟨inclined, connectedArm (isConnected_Ioc zero_lt_one) _, fun _ inside =>
        (brokenDescription within).mpr (.inr ⟨n, inside⟩)⟩
  obtain ⟨inside, connected, subset⟩ := own p point
  refine Subset.antisymm ?_ (connected.isPreconnected.subset_connectedComponentIn inside subset)
  intro q member
  have cover := connectedComponentIn_subset (brokenFan base) p
  have same := constantGradient within cover isPreconnected_connectedComponentIn
    (mem_image_of_mem gradient (mem_connectedComponentIn point)) (mem_image_of_mem gradient member)
  change q ∈ piece p
  have equal : piece p = piece q := by unfold piece; rw [same]
  rw [equal]
  exact (own q (cover member)).1
abbrev PuncturedFanComponents := @example_4_1_19_ii_components

end Vasudeva.MetricSpaces.Chapter04
