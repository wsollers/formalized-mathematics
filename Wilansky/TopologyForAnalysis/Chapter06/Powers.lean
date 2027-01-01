import Wilansky.TopologyForAnalysis.Chapter06.InfiniteProducts
import Wilansky.TopologyForAnalysis.Chapter06.Graphs
import Wilansky.TopologyForAnalysis.Chapter06.Gluing
import Wilansky.TopologyForAnalysis.Chapter04.Maps
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.DiscreteSubset
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter06
open Set Topology Filter Function TopologicalSpace Cardinal
open scoped Cardinal

theorem problem_6_4_201_a : IsNowhereDense cantorSet := by
  rw [IsNowhereDense,isClosed_cantorSet.closure_eq,eq_empty_iff_forall_notMem]
  intro x member
  obtain ⟨a,b,⟨left,right⟩,inside⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (mem_interior_iff_mem_nhds.mp member)
  let encode : Ioo a b → ℕ → Bool :=
    fun y => cantorSetHomeomorphNatToBool ⟨y.val,inside y.property⟩
  have continuous : Continuous encode :=
    cantorSetHomeomorphNatToBool.continuous.comp (continuous_subtype_val.subtype_mk _)
  haveI : PreconnectedSpace (Ioo a b) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have trivialImage := (isPreconnected_range continuous).subsingleton
  obtain ⟨y,lower,below⟩ := exists_between left
  have same : encode ⟨y,lower,below.trans right⟩ = encode ⟨x,left,right⟩ :=
    trivialImage (mem_range_self _) (mem_range_self _)
  exact below.ne (congrArg Subtype.val (cantorSetHomeomorphNatToBool.injective same))
abbrev CantorSetNowhereDense := problem_6_4_201_a
theorem problem_6_4_201_c : #cantorSet = 𝔠 := by
  rw [mk_congr cantorSetHomeomorphNatToBool.toEquiv,← power_def,mk_bool,mk_nat,two_power_aleph0]
abbrev CantorCardinality := problem_6_4_201_c

theorem problem_6_4_202_counterexample :
    ∃ A B : Set ℝ, IsNowhereDense A ∧ Perfect A ∧ Bornology.IsBounded A ∧
      IsNowhereDense B ∧ Perfect B ∧ Bornology.IsBounded B ∧ ¬ Nonempty (A ≃ₜ B) := by
  have emptyPerfect : Perfect (∅ : Set ℝ) :=
    ⟨isClosed_empty,fun _ absent => absent.elim⟩
  refine ⟨∅,cantorSet,by simp [IsNowhereDense],emptyPerfect,by simp,
    problem_6_4_201_a,problem_6_4_201_b,?_,?_⟩
  · exact (isCompact_Icc.isBounded.subset cantorSet_subset_unitInterval)
  rintro ⟨e⟩
  exact (e.symm (problem_6_4_103 fun _ => false)).property.elim
abbrev PerfectEmptySetNotCantorSet := problem_6_4_202_counterexample

private structure GapCell (S : Set ℝ) where
  left : ℝ
  right : ℝ
  outsideLeft : left ∉ S
  outsideRight : right ∉ S
  occupied : (S ∩ Ioo left right).Nonempty

private theorem splitCell {S : Set ℝ} (thin : IsNowhereDense S) (perfect : Perfect S)
    (bounded : Bornology.IsBounded S) (cell : GapCell S) :
    ∃ c, c ∈ Ioo cell.left cell.right ∧ c ∉ S ∧ (S ∩ Ioo cell.left c).Nonempty ∧
      (S ∩ Ioo c cell.right).Nonempty ∧ ∀ D : ℝ,
      (∀ x ∈ S ∩ Ioo cell.left cell.right, ∀ y ∈ S ∩ Ioo cell.left cell.right, y - x ≤ D) →
      (∀ x ∈ S ∩ Ioo cell.left c, ∀ y ∈ S ∩ Ioo cell.left c, y - x ≤ 2/3 * D) ∧
      (∀ x ∈ S ∩ Ioo c cell.right, ∀ y ∈ S ∩ Ioo c cell.right, y - x ≤ 2/3 * D) := by
  have whole : S ∩ Ioo cell.left cell.right = S ∩ Icc cell.left cell.right := by
    ext x
    constructor
    · exact fun h => ⟨h.1,Ioo_subset_Icc_self h.2⟩
    · rintro ⟨inside,low,high⟩
      exact ⟨inside,low.lt_of_ne fun h => cell.outsideLeft (h ▸ inside),
        high.lt_of_ne fun h => cell.outsideRight (h ▸ inside)⟩
  have compact : IsCompact (S ∩ Ioo cell.left cell.right) := by
    rw [whole]
    exact (Metric.isCompact_of_isClosed_isBounded perfect.closed bounded).inter_right isClosed_Icc
  obtain ⟨a,ha,low⟩ := compact.exists_isLeast cell.occupied
  obtain ⟨b,hb,high⟩ := compact.exists_isGreatest cell.occupied
  have apart : a < b := by
    obtain ⟨y,⟨hy,inside⟩,different⟩ := preperfect_iff_nhds.mp perfect.acc a ha.1
      (Ioo cell.left cell.right) (Ioo_mem_nhds ha.2.1 ha.2.2)
    exact ((low ⟨inside,hy⟩).lt_of_ne different.symm).trans_le (high ⟨inside,hy⟩)
  obtain ⟨c,hc,outside⟩ : ∃ c ∈ Ioo (a + (b-a)/3) (a + 2*(b-a)/3), c ∉ S := by
    by_contra! all
    have inner : Ioo (a + (b-a)/3) (a + 2*(b-a)/3) ⊆ interior (closure S) :=
      interior_maximal (fun x hx => subset_closure (all x hx)) isOpen_Ioo
    rw [thin] at inner
    exact inner (show (a+b)/2 ∈ _ by constructor <;> linarith)
  have ac : a < c := by linarith [hc.1]
  have cb : c < b := by linarith [hc.2]
  refine ⟨c,⟨ha.2.1.trans ac,cb.trans hb.2.2⟩,outside,⟨a,ha.1,ha.2.1,ac⟩,⟨b,hb.1,cb,hb.2.2⟩,?_⟩
  intro D wide
  have size := wide a ha b hb
  constructor
  · intro x hx y hy
    have := low ⟨hx.1,hx.2.1,hx.2.2.trans (cb.trans hb.2.2)⟩
    linarith [hy.2.2,hc.2]
  · intro x hx y hy
    have := high ⟨hy.1,(ha.2.1.trans ac).trans hy.2.1,hy.2.2⟩
    linarith [hx.2.1,hc.1]

-- hypothesis S.Nonempty: added because of Errata Wilansky-029.
private theorem cantorModel {S : Set ℝ} (thin : IsNowhereDense S) (perfect : Perfect S)
    (bounded : Bornology.IsBounded S) (nonempty : S.Nonempty) : Nonempty ((ℕ → Bool) ≃ₜ S) := by
  have compact := Metric.isCompact_of_isClosed_isBounded perfect.closed bounded
  haveI : CompactSpace S := isCompact_iff_compactSpace.mp compact
  choose cut inside outside first second shrink using splitCell thin perfect bounded
  let child (b : Bool) (p : GapCell S) : GapCell S :=
    if b then ⟨cut p,p.right,outside p,p.outsideRight,second p⟩
    else ⟨p.left,cut p,p.outsideLeft,outside p,first p⟩
  obtain ⟨low,hlow⟩ := bounded.bddBelow
  obtain ⟨high,hhigh⟩ := bounded.bddAbove
  let root : GapCell S := ⟨low-1,high+1,fun h => by linarith [hlow h],
    fun h => by linarith [hhigh h],by
      obtain ⟨x,hx⟩ := nonempty
      exact ⟨x,hx,by linarith [hlow hx],by linarith [hhigh hx]⟩⟩
  have all (x : ℝ) (hx : x ∈ S) : x ∈ Ioo root.left root.right :=
    ⟨show low-1 < x by linarith [hlow hx],show x < high+1 by linarith [hhigh hx]⟩
  let cell (p : GapCell S) : Set ℝ := S ∩ Ioo p.left p.right
  let node (s : ℕ → Bool) (n : ℕ) : GapCell S := Nat.rec root (fun k p => child (s k) p) n
  have step (s : ℕ → Bool) (n : ℕ) : node s (n+1) = child (s n) (node s n) := rfl
  have childSubset (b : Bool) (p : GapCell S) : cell (child b p) ⊆ cell p := by
    cases b
    · exact fun x h => ⟨h.1,h.2.1,h.2.2.trans (inside p).2⟩
    · exact fun x h => ⟨h.1,(inside p).1.trans h.2.1,h.2.2⟩
  have cellClosed (p : GapCell S) : IsClosed (cell p) := by
    have : cell p = S ∩ Icc p.left p.right := by
      ext x
      constructor
      · exact fun h => ⟨h.1,Ioo_subset_Icc_self h.2⟩
      · rintro ⟨hit,lower,upper⟩
        exact ⟨hit,lower.lt_of_ne fun h => p.outsideLeft (h ▸ hit),
          upper.lt_of_ne fun h => p.outsideRight (h ▸ hit)⟩
    rw [this]
    exact perfect.closed.inter isClosed_Icc
  have size (s : ℕ → Bool) (n : ℕ) : ∀ x ∈ cell (node s n), ∀ y ∈ cell (node s n),
      y - x ≤ (2/3 : ℝ)^n * (high-low) := by
    induction n with
    | zero =>
      intro x hx y hy
      have := hlow hx.1
      have := hhigh hy.1
      simp only [pow_zero,one_mul]
      linarith
    | succ n ih =>
      rw [step,pow_succ,show (2/3 : ℝ)^n * (2/3) * (high-low) = 2/3 * ((2/3)^n * (high-low)) by ring]
      have := shrink (node s n) _ ih
      cases s n
      · exact this.1
      · exact this.2
  have point (s : ℕ → Bool) : ∃ x, ∀ n, x ∈ cell (node s n) := by
    have := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => cell (node s n)) (fun n => childSubset _ _) (fun n => (node s n).occupied)
      (compact.of_isClosed_subset (cellClosed _) inter_subset_left) (fun n => cellClosed _)
    obtain ⟨x,hx⟩ := this
    exact ⟨x,mem_iInter.mp hx⟩
  choose decode member using point
  have localNode (s t : ℕ → Bool) (n : ℕ) (same : ∀ k < n, s k = t k) : node s n = node t n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [step,step,ih fun k hk => same k (hk.trans (Nat.lt_succ_self n)),same n (Nat.lt_succ_self n)]
  have limit : Filter.Tendsto (fun n : ℕ => (2/3 : ℝ)^n * (high-low)) Filter.atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2/3 : ℝ)) (by norm_num)
      (by norm_num)).mul_const (high-low)
    rwa [zero_mul] at this
  have close (s : ℕ → Bool) (x : ℝ) (hx : ∀ n, x ∈ cell (node s n)) : x = decode s := by
    have one := ge_of_tendsto' limit fun n => size s n _ (hx n) _ (member s n)
    have two := ge_of_tendsto' limit fun n => size s n _ (member s n) _ (hx n)
    linarith
  let f : (ℕ → Bool) → S := fun s => ⟨decode s,(member s 0).1⟩
  have continuous : Continuous f := by
    apply Continuous.subtype_mk
    rw [continuous_iff_continuousAt]
    intro s
    rw [Metric.continuousAt_iff']
    intro ε positive
    obtain ⟨n,small⟩ := (limit.eventually_lt_const positive).exists
    have agree : ∀ᶠ t in 𝓝 s, ∀ k ∈ Finset.range n, t k = s k := by
      rw [Filter.eventually_all_finset]
      intro k _
      exact (continuous_apply k).continuousAt.eventually_mem ((isOpen_discrete {s k}).mem_nhds rfl)
    filter_upwards [agree] with t ht
    have same := localNode t s n fun k hk => ht k (Finset.mem_range.mpr hk)
    have hit := member t n
    rw [same] at hit
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith [size s n _ hit _ (member s n),size s n _ (member s n) _ hit]
  have injective : Function.Injective f := by
    intro s t same
    have equal : decode s = decode t := congrArg Subtype.val same
    have agree (n : ℕ) : ∀ k < n, s k = t k := by
      induction n with
      | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
      | succ n ih =>
        intro k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
        · exact ih k h
        have left := member s (k+1)
        have right := member t (k+1)
        rw [step] at left right
        rw [equal,localNode s t k ih] at left
        revert left right
        cases s k <;> cases t k <;> intro left right
        · rfl
        · exact (lt_asymm left.2.2 right.2.1).elim
        · exact (lt_asymm left.2.1 right.2.2).elim
        · rfl
    exact funext fun n => agree (n+1) n (Nat.lt_succ_self n)
  have surjective : Function.Surjective f := by
    rintro ⟨x,hx⟩
    classical
    let trace (n : ℕ) : GapCell S := Nat.rec root (fun _ p => child (decide (cut p < x)) p) n
    let s : ℕ → Bool := fun n => decide (cut (trace n) < x)
    have follows (n : ℕ) : node s n = trace n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [step,ih]
    refine ⟨s,Subtype.ext (close s x fun n => ?_).symm⟩
    induction n with
    | zero => exact ⟨hx,all x hx⟩
    | succ n ih =>
      rw [step,follows] at *
      by_cases above : cut (trace n) < x
      · simp only [s,above,decide_true]
        exact ⟨hx,above,ih.2.2⟩
      · simp only [s,above,decide_false]
        exact ⟨hx,ih.2.1,(not_lt.mp above).lt_of_ne fun h => outside _ (h ▸ hx)⟩
  exact ⟨(show Continuous (Equiv.ofBijective f ⟨injective,surjective⟩) from continuous).homeoOfEquivCompactToT2⟩

theorem problem_6_4_202_corrected {A B : Set ℝ} (thinA : IsNowhereDense A) (perfectA : Perfect A)
    (boundedA : Bornology.IsBounded A) (thinB : IsNowhereDense B) (perfectB : Perfect B)
    (boundedB : Bornology.IsBounded B)
    -- A.Nonempty and B.Nonempty: added because of Errata Wilansky-029.
    (nonemptyA : A.Nonempty) (nonemptyB : B.Nonempty) : Nonempty (A ≃ₜ B) := by
  obtain ⟨e⟩ := cantorModel thinA perfectA boundedA nonemptyA
  obtain ⟨f⟩ := cantorModel thinB perfectB boundedB nonemptyB
  exact ⟨e.symm.trans f⟩
abbrev NonemptyPerfectNowhereDenseBoundedRealSetsHomeomorphic := @problem_6_4_202_corrected
def problem_6_4_206_def (X : Type*) [TopologicalSpace X] :=
  ∃ (Y Z : Type) (_t : TopologicalSpace Y) (_u : TopologicalSpace Z),
    Nontrivial Y ∧ Nontrivial Z ∧ Nonempty (X ≃ₜ Y × Z)
abbrev Composite := problem_6_4_206_def

theorem puncturedProduct {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [Nontrivial Y] [Nontrivial Z] [PreconnectedSpace Y] [PreconnectedSpace Z] (p : Y × Z) :
    IsPreconnected ({p}ᶜ : Set (Y × Z)) := by
  obtain ⟨a,apartY⟩ := exists_ne p.1
  obtain ⟨b,apartZ⟩ := exists_ne p.2
  apply isPreconnected_of_forall (a,b)
  rintro ⟨y,z⟩ outside
  by_cases left : y = p.1
  · have right : z ≠ p.2 := fun same => outside (Prod.ext left same)
    refine ⟨({a} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {z}),?_,.inl ⟨rfl,trivial⟩,.inr ⟨trivial,rfl⟩,
      IsPreconnected.union (a,z) ⟨rfl,trivial⟩ ⟨trivial,rfl⟩
        (isPreconnected_singleton.prod isPreconnected_univ)
        (isPreconnected_univ.prod isPreconnected_singleton)⟩
    rintro _ (one|two) rfl
    · exact apartY one.1.symm
    exact right two.2.symm
  refine ⟨(Set.univ ×ˢ {b}) ∪ ({y} ×ˢ Set.univ),?_,.inl ⟨trivial,rfl⟩,.inr ⟨rfl,trivial⟩,
    IsPreconnected.union (y,b) ⟨trivial,rfl⟩ ⟨rfl,trivial⟩
      (isPreconnected_univ.prod isPreconnected_singleton)
      (isPreconnected_singleton.prod isPreconnected_univ)⟩
  rintro _ (one|two) rfl
  · exact apartZ one.2.symm
  exact left two.1.symm

theorem problem_6_4_206 : ¬ Composite ℝ := by
  rintro ⟨Y,Z,t,u,nontrivialY,nontrivialZ,⟨e⟩⟩
  haveI : PreconnectedSpace (Y × Z) := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← e.surjective.range_eq]
    exact isPreconnected_range e.continuous
  haveI : PreconnectedSpace Y := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← (show Surjective (Prod.fst : Y × Z → Y) from
      fun y => ⟨(y,Classical.arbitrary Z),rfl⟩).range_eq]
    exact isPreconnected_range continuous_fst
  haveI : PreconnectedSpace Z := by
    apply preconnectedSpace_iff_univ.mpr
    rw [← (show Surjective (Prod.snd : Y × Z → Z) from
      fun z => ⟨(Classical.arbitrary Y,z),rfl⟩).range_eq]
    exact isPreconnected_range continuous_snd
  have connected := puncturedProduct (e 0)
  have punctured : IsPreconnected ({0}ᶜ : Set ℝ) := by
    have pointPreimage : e ⁻¹' {e 0} = {0} := by
      ext x
      exact e.injective.eq_iff
    rwa [← e.isPreconnected_preimage,preimage_compl,pointPreimage] at connected
  exact (punctured.ordConnected.out (show (-1:ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
    (show (1:ℝ) ∈ ({0}ᶜ : Set ℝ) by norm_num)
    (show (0:ℝ) ∈ Icc (-1) 1 by norm_num)) rfl
abbrev RealLineNotComposite := problem_6_4_206

theorem problem_6_6_101_a (G : Type*) [Group G] :
    Continuous[.cofinite,.cofinite] (fun x : G => x⁻¹) := by
  letI : TopologicalSpace G := .cofinite
  exact (Chapter04.problem_4_2_106 _ inv_injective).continuous
abbrev InversionContinuousCofinite := problem_6_6_101_a
theorem problem_6_6_101_b (G : Type*) [Group G] :
    letI : TopologicalSpace G := .cofinite
    ∀ x y, SeparateContinuity (fun p : G × G => p.1 * p.2) x y := by
  letI : TopologicalSpace G := .cofinite
  exact fun x y => ⟨(Chapter04.problem_4_2_106 _ (mul_left_injective y)).continuous,
    (Chapter04.problem_4_2_106 _ (mul_right_injective x)).continuous⟩
abbrev MultiplicationSeparatelyContinuousCofinite := problem_6_6_101_b
theorem problem_6_6_101_c (G : Type*) [Group G] [Infinite G] :
    letI : TopologicalSpace G := .cofinite
    ¬ Continuous (fun p : G × G => p.1 * p.2) := by
  letI : TopologicalSpace G := .cofinite
  haveI := Chapter04.p067_l08 G
  intro joint
  have closed : IsClosed (diagonal G) := by
    have regular : Continuous (fun p : G × G => p.1 * p.2⁻¹) :=
      joint.comp (continuous_fst.prodMk ((problem_6_6_101_a G).comp continuous_snd))
    convert (isClosed_singleton (x := (1:G))).preimage regular using 1
    ext p
    simp [diagonal,mul_inv_eq_one]
  exact Chapter04.p067_l26 G (t2_iff_isClosed_diagonal.mpr closed)
abbrev MultiplicationNotJointCofinite := problem_6_6_101_c

variable {X : Type*} [MetricSpace X] [SeparableSpace X]
theorem problem_6_6_203 : ∃ f : X → ℕ → unitInterval, IsEmbedding f :=
  Metric.PiNatEmbed.exists_embedding_to_hilbert_cube
abbrev SeparableMetricIntoHilbertCube := @problem_6_6_203
theorem problem_6_6_202 : ∃ f : X → ℕ → ℝ, IsEmbedding f := by
  obtain ⟨f,embedding⟩ := problem_6_6_203 (X := X)
  have includeAll := IsEmbedding.piMap (fun _ : ℕ =>
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : unitInterval → ℝ)))
  exact ⟨_,includeAll.comp embedding⟩
abbrev SeparableMetricIntoRealSequences := @problem_6_6_202

theorem problem_6_7_201_a : SeparableSpace (ℝ → unitInterval) := by
  let evaluate : C(ℝ,ℝ) → ℝ → unitInterval := fun g x => projIcc _ _ zero_le_one (g x)
  have regular : Continuous evaluate :=
    continuous_pi fun x => continuous_projIcc.comp (continuous_eval_const x)
  suffices dense : DenseRange evaluate from dense.separableSpace regular
  intro f
  apply mem_closure_iff_nhds.mpr
  intro N near
  obtain ⟨S,finite,inside⟩ := p119_l36 near
  haveI : Finite S := finite.to_subtype
  let prescribed : C(S,ℝ) := ⟨fun x => (f x.val).val,continuous_of_discreteTopology⟩
  obtain ⟨g,agrees⟩ := prescribed.exists_restrict_eq finite.isClosed
  refine ⟨evaluate g,inside _ ?_,mem_range_self _⟩
  intro x member
  have equal : g x = (f x).val := DFunLike.congr_fun agrees ⟨x,member⟩
  simp [evaluate,equal]
abbrev RealIndexedCubeSeparable := problem_6_7_201_a

def spike (x y : ℝ) : unitInterval := if x = y then 1 else 0
abbrev spikes := range spike
private theorem spikeInjective : Injective spike := by
  intro x y same
  by_contra different
  have evalAt := congrFun same y
  simp [spike,different] at evalAt
theorem problem_6_7_201_b : IsDiscrete spikes := by
  apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
  rintro _ ⟨x,rfl⟩
  refine ⟨_,(isOpen_compl_singleton (x := (0 : unitInterval))).preimage
    (continuous_apply (A := fun _ : ℝ => unitInterval) x),?_⟩
  ext f
  constructor
  · rintro ⟨inside,y,rfl⟩
    have same : y = x := Classical.byContradiction fun different =>
      inside (show spike y x = 0 by simp [spike,different])
    rw [same]; rfl
  rintro rfl
  exact ⟨by simp [spike],mem_range_self _⟩
abbrev SinglePointIndicatorsDiscrete := problem_6_7_201_b
theorem problem_6_7_201_c : Uncountable spikes := by
  constructor
  intro small
  exact not_countable (Function.Injective.countable (f := fun x => (⟨spike x,mem_range_self _⟩ : spikes))
    (fun _ _ same => spikeInjective (congrArg Subtype.val same)))
abbrev SinglePointIndicatorsUncountable := problem_6_7_201_c
theorem problem_6_7_201_d : ¬ SeparableSpace spikes := by
  haveI := problem_6_7_201_c
  haveI : DiscreteTopology spikes := isDiscrete_iff_discreteTopology.mp problem_6_7_201_b
  exact fun small => not_countable (separableSpace_iff_countable.mp small)
abbrev SinglePointIndicatorsNotSeparable := problem_6_7_201_d
theorem problem_6_7_201_e :
    Tendsto (Subtype.val : spikes → ℝ → unitInterval) Filter.cofinite (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro x
  have eventual : ∀ᶠ s : spikes in Filter.cofinite, s.val x = 0 := by
    filter_upwards [(finite_singleton (⟨spike x,mem_range_self _⟩ : spikes)).compl_mem_cofinite]
    rintro ⟨_,y,rfl⟩ notSame
    exact if_neg (show y ≠ x by rintro rfl; exact notSame rfl)
  exact tendsto_const_nhds.congr' (eventual.mono fun _ same => same.symm)
abbrev CofiniteIndicatorsConvergeToZero := problem_6_7_201_e

theorem problem_6_7_207 :
    ∃ f : Circle → Ico (0:ℝ) 1, ClosedGraph f ∧ IsPreconnected (Graph f) ∧ ¬ Continuous f := by
  let e := Equiv.ofBijective wrapHalf wrapHalfBijective
  have regular : Continuous e := wrapContinuous.comp
    (continuous_subtype_val.subtype_mk (fun x => Ico_subset_Icc_self x.property))
  refine ⟨e.symm,problem_6_7_7 e (problem_6_7_6 regular),?_,fun continuous => ?_⟩
  · have graphRange : Graph e.symm = range (fun t => (e t,t)) := by
      ext p
      exact ⟨fun same => ⟨p.2,Prod.ext (e.apply_eq_iff_eq_symm_apply.mpr same) rfl⟩,
        by rintro ⟨x,rfl⟩; exact (e.symm_apply_apply x).symm⟩
    rw [graphRange]
    haveI : PreconnectedSpace (Ico (0:ℝ) 1) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ico
    exact isPreconnected_range (regular.prodMk continuous_id)
  exact problem_6_5_9.2 (problem_6_5_10 regular continuous e.apply_symm_apply)
abbrev ConnectedClosedGraphDiscontinuousInverse := problem_6_7_207

theorem problem_6_7_211 :
    ∃ t : TopologicalSpace (ℝ → Bool), @T35Space _ t ∧
      t ≠ sInf {u | t ≤ u ∧ @MetrizableSpace _ u} := by
  let t := (inferInstance : TopologicalSpace (ℝ → Bool))
  have impossible : ¬ @MetrizableSpace _ t := by
    intro metric
    exact not_countable (problem_6_4_6_a (A := fun _ : ℝ => Bool)
      fun _ => ⟨{true},isOpen_discrete _,singleton_nonempty _,fun full =>
        Bool.false_ne_true (show false ∈ ({true} : Set Bool) by rw [full]; trivial)⟩)
  have empty : {u | t ≤ u ∧ @MetrizableSpace _ u} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro u ⟨weaker,metric⟩
    have same := Chapter05.p104_l14 weaker inferInstance inferInstance
    exact impossible (same.symm ▸ metric)
  refine ⟨t,theorem_6_7_3_t35,?_⟩
  rw [empty]
  intro same
  have indiscrete : t = ⊤ := same.trans (top_unique (le_sInf fun _ member => member.elim))
  exact Chapter04.example_4_1_1 _ (indiscrete ▸ (inferInstance : T0Space (ℝ → Bool)))
abbrev CompactTychonoffWithoutCoarserMetric := problem_6_7_211

end Wilansky.TopologyForAnalysis.Chapter06
