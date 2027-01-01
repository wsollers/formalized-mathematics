import Wilansky.TopologyForAnalysis.Appendix.RealcompactCovers
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Topology.LocallyConstant.Algebra

/-! A normal realcompact space that is not paracompact, a finite-support
version of Bing's Example G. Its points are the sets of naturals, each coded by
the principal family of collections containing it, and isolated points coded by
finite families of collections. Isolated points of a fixed size form a clopen
discrete set, which makes the space realcompact. Disjoint neighborhoods of
all nonisolated points would give uncountably many disjoint cylinders of positive
measure in a product of coin tosses. -/

noncomputable section
namespace Wilansky.TopologyForAnalysis.Appendix
open Set Filter Topology MeasureTheory Chapter04 Chapter08

theorem nonmeasurableNaturals : NonmeasurableSize ℕ := by
  intro u complete
  by_contra! none
  obtain ⟨i, hi⟩ := complete (fun n => {n}ᶜ) fun n => Ultrafilter.compl_mem_iff_notMem.mpr (none n)
  exact hi i rfl

theorem nonmeasurablePowers {I : Type*} (size : NonmeasurableSize I) :
    NonmeasurableSize (Set I) := by
  intro u complete
  let T : Set I := {i | {S : Set I | i ∈ S} ∈ u}
  refine ⟨T, ?_⟩
  by_contra large
  have apart : {T}ᶜ ∈ u := Ultrafilter.compl_mem_iff_notMem.mpr large
  obtain ⟨S₀, hS₀⟩ := Filter.nonempty_of_mem apart
  have differ (S : Set I) (h : S ≠ T) : ∃ i, ¬ (i ∈ S ↔ i ∈ T) :=
    not_forall.mp (mt Set.ext h)
  haveI : Nonempty I := ⟨(differ S₀ hS₀).choose⟩
  choose! pick hpick using differ
  obtain ⟨i, hi⟩ := size (u.map pick) fun A large => by
    obtain ⟨S, hS⟩ := complete (fun n => pick ⁻¹' A n) large
    exact ⟨pick S, hS⟩
  have agree : {S : Set I | i ∈ S ↔ i ∈ T} ∈ u := by
    by_cases h : {S : Set I | i ∈ S} ∈ u
    · exact mem_of_superset h fun S hS => iff_of_true hS h
    · exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr h) fun S hS => iff_of_false hS h
  obtain ⟨S, ⟨hS, same⟩, hi⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem apart agree) hi)
  have hi : pick S = i := hi
  exact hpick S hS (hi.symm ▸ same)

theorem nonmeasurableEmbedding {I J : Type*} (size : NonmeasurableSize J) {f : I → J}
    (injective : Function.Injective f) : NonmeasurableSize I := by
  intro u complete
  obtain ⟨j, hj⟩ := size (u.map f) fun A large => by
    obtain ⟨i, hi⟩ := complete (fun n => f ⁻¹' A n) large
    exact ⟨f i, hi⟩
  obtain ⟨i, hi⟩ := Filter.nonempty_of_mem (show f ⁻¹' {j} ∈ (u : Filter I) from hj)
  exact ⟨i, mem_of_superset (show f ⁻¹' {j} ∈ (u : Filter I) from hj) fun k hk =>
    injective (hk.trans hi.symm)⟩

/-- Finite real points are limits of ultrafilters that respect countable clopen
families. -/
theorem clopenFilter {X : Type*} [TopologicalSpace X] [T35Space X] (z : Upsilon X) :
    ∃ v : Ultrafilter X, Tendsto upsilonMap (v : Filter X) (𝓝 z) ∧
      ∀ K : ℕ → Set X, (∀ n, IsClopen (K n)) → (∀ n, K n ∈ v) → ∃ x, ∀ n, x ∈ K n := by
  haveI : (comap upsilonMap (𝓝 z)).NeBot := comap_neBot fun S near => by
    obtain ⟨_, hit, x, rfl⟩ := mem_closure_iff_nhds.mp (upsilonDense z) _ near
    exact ⟨x, hit⟩
  obtain ⟨v, finer⟩ := Ultrafilter.exists_le (comap upsilonMap (𝓝 z))
  have limit : Tendsto upsilonMap (v : Filter X) (𝓝 z) := tendsto_iff_comap.mpr finer
  refine ⟨v, limit, fun K clopen large => ?_⟩
  let f (n : ℕ) : C(X, ℝ) := (LocallyConstant.charFn ℝ (clopen n).compl : LocallyConstant X ℝ)
  have root (n : ℕ) (x : X) : f n x = 0 ↔ x ∈ K n := by
    classical
    change (LocallyConstant.charFn ℝ (clopen n).compl) x = 0 ↔ _
    rw [LocallyConstant.coe_charFn]
    simp [Set.indicator_apply]
  choose F agrees using fun n => upsilonExtends (f n)
  obtain ⟨x, hx⟩ := p181_l48 (z := z) F fun n => by
    apply tendsto_nhds_unique_of_eventuallyEq (((F n).continuous.tendsto z).comp limit)
      tendsto_const_nhds
    exact mem_of_superset (large n) fun x hit => (congrFun (agrees n) x).trans ((root n x).mpr hit)
  exact ⟨x, fun n => (root n x).mp ((congrFun (agrees n) x).symm.trans (hx n))⟩

/-- Labels are on the left and finite supports on the right. -/
def FiniteSupport (I : Type*) := I ⊕ Finset (Set I)

namespace FiniteSupport
variable {I : Type*}

def code : FiniteSupport I → Set I → Prop
  | .inl a, A => a ∈ A
  | .inr s, A => A ∈ s

def label (a : I) : FiniteSupport I := .inl a
def dot (s : Finset (Set I)) : FiniteSupport I := .inr s

def support : FiniteSupport I → Finset (Set I)
  | .inl _ => ∅
  | .inr s => s

def cylinder (a : I) (F : Finset (Set I)) : Set (FiniteSupport I) :=
  {x | ∀ A ∈ F, code x A ↔ a ∈ A}

instance : TopologicalSpace (FiniteSupport I) where
  IsOpen U := ∀ a, label a ∈ U → ∃ F, cylinder a F ⊆ U
  isOpen_univ := fun _ _ => ⟨∅, subset_univ _⟩
  isOpen_inter U V hU hV a ha := by
    classical
    obtain ⟨F, hF⟩ := hU a ha.1
    obtain ⟨G, hG⟩ := hV a ha.2
    exact ⟨F ∪ G, fun x hx => ⟨hF fun A hA => hx A (Finset.mem_union_left _ hA),
      hG fun A hA => hx A (Finset.mem_union_right _ hA)⟩⟩
  isOpen_sUnion 𝒰 h a := by
    rintro ⟨U, hU, ha⟩
    obtain ⟨F, hF⟩ := h U hU a ha
    exact ⟨F, hF.trans (subset_sUnion_of_mem hU)⟩

theorem open_iff {U : Set (FiniteSupport I)} :
    IsOpen U ↔ ∀ a, label a ∈ U → ∃ F, cylinder a F ⊆ U := Iff.rfl

theorem dots_open {U : Set (FiniteSupport I)} (h : ∀ a, label a ∉ U) : IsOpen U :=
  fun a ha => absurd ha (h a)

/-- The clopen set that cuts the labels at `A`. -/
def slab (A : Set I) : Set (FiniteSupport I) := {x | code x A}

theorem slab_label {A : Set I} {a : I} : label a ∈ slab A ↔ a ∈ A := Iff.rfl

theorem slab_clopen (A : Set I) : IsClopen (slab A) := by
  refine ⟨⟨fun a ha => ⟨{A}, fun x hx => ?_⟩⟩, fun a ha => ⟨{A}, fun x hx => ?_⟩⟩
  · exact fun h => ha ((hx A (Finset.mem_singleton_self A)).mp h)
  · exact (hx A (Finset.mem_singleton_self A)).mpr ha

theorem normal : NormalSpace (FiniteSupport I) := ⟨fun H K hH hK apart => by
  let A : Set I := {a | label a ∈ H}
  let M : Set (FiniteSupport I) := range label
  have free (S : Set (FiniteSupport I)) : IsOpen (S \ M) := dots_open fun a h => h.2 ⟨a, rfl⟩
  refine ⟨(slab A \ K) ∪ (H \ M), ((slab A)ᶜ \ H) ∪ (K \ M),
    ((slab_clopen A).isOpen.sdiff hK).union (free H),
    ((slab_clopen A).compl.isOpen.sdiff hH).union (free K), fun x hx => ?_, fun x hx => ?_, ?_⟩
  · by_cases h : x ∈ M
    · obtain ⟨a, rfl⟩ := h
      exact Or.inl ⟨hx, disjoint_left.mp apart hx⟩
    · exact Or.inr ⟨hx, h⟩
  · by_cases h : x ∈ M
    · obtain ⟨a, rfl⟩ := h
      exact Or.inl ⟨disjoint_right.mp apart hx, disjoint_right.mp apart hx⟩
    · exact Or.inr ⟨hx, h⟩
  · refine disjoint_left.mpr ?_
    rintro x (⟨h, h'⟩ | ⟨h, h'⟩) (⟨k, k'⟩ | ⟨k, k'⟩)
    · exact k h
    · exact h' k
    · exact k' h
    · exact disjoint_left.mp apart h k⟩

variable [Infinite I]

theorem many_sets (a : I) (n : ℕ) : ∃ F : Finset (Set I), F.card = n ∧ ∀ A ∈ F, a ∈ A := by
  have infinite : {A : Set I | a ∈ A}.Infinite := by
    refine infinite_of_injOn_mapsTo (f := fun b : I => ({a, b} : Set I)) (s := {a}ᶜ) ?_ ?_
      (finite_singleton a).infinite_compl
    · intro b hb c hc same
      have : b ∈ ({a, c} : Set I) := by rw [← show ({a, b} : Set I) = {a, c} from same]; simp
      exact this.resolve_left hb
    · intro b _; simp
  obtain ⟨F, sub, card⟩ := infinite.exists_subset_card_eq n
  exact ⟨F, card, fun A hA => sub hA⟩

def layer (n : ℕ) : Set (FiniteSupport I) := {x | ∃ s, x = dot s ∧ s.card = n}

theorem layer_part {n : ℕ} {T : Set (FiniteSupport I)} (sub : T ⊆ layer n) : IsClopen T := by
  refine ⟨⟨fun a _ => ?_⟩, dots_open fun a ha => ?_⟩
  · obtain ⟨F, card, hF⟩ := many_sets a (n + 1)
    refine ⟨F, fun x hx inside => ?_⟩
    obtain ⟨s, rfl, hs⟩ := sub inside
    have : F ⊆ s := fun A hA => (hx A hA).mpr (hF A hA)
    have := Finset.card_le_card this
    omega
  · obtain ⟨s, h, -⟩ := sub ha
    cases h

instance : T1Space (FiniteSupport I) := ⟨by
  rintro (a | s)
  · refine ⟨fun b hb => ?_⟩
    obtain ⟨F, card, hF⟩ := many_sets b 1
    by_cases same : b = a
    · exact absurd (congrArg label same) hb
    · refine ⟨{{b}}, fun x hx h => ?_⟩
      have h : x = label a := h
      subst h
      exact same ((hx {b} (Finset.mem_singleton_self _)).mpr rfl : a ∈ ({b} : Set I)).symm
  · exact (layer_part (n := s.card) (singleton_subset_iff.mpr ⟨s, rfl, rfl⟩)).isClosed⟩

instance : T4Space (FiniteSupport I) := haveI := normal (I := I); ⟨⟩

theorem real (size : NonmeasurableSize I) : Realcompact (FiniteSupport I) := by
  refine Subset.antisymm (fun p finite => ?_) p180_l43
  let z : Upsilon (FiniteSupport I) := ⟨p, finite⟩
  obtain ⟨v, limit, meets⟩ := clopenFilter z
  suffices ∃ x, (v : Filter (FiniteSupport I)) ≤ 𝓝 x by
    obtain ⟨x, hx⟩ := this
    have same : upsilonMap x = z :=
      tendsto_nhds_unique ((upsilonContinuous.tendsto x).mono_left hx) limit
    exact ⟨x, congrArg Subtype.val same⟩
  by_cases inside : ∃ n, layer n ∈ v
  · obtain ⟨n, hn⟩ := inside
    have supports : NonmeasurableSize (Finset (Set I)) :=
      nonmeasurableEmbedding (nonmeasurablePowers (nonmeasurablePowers size))
        Finset.coe_injective
    obtain ⟨s, hs⟩ := supports (v.map support) fun A large => by
      obtain ⟨x, hx⟩ := meets (fun k => layer n ∩ support ⁻¹' A k)
        (fun k => layer_part inter_subset_left) fun k => inter_mem hn (large k)
      exact ⟨support x, fun k => (hx k).2⟩
    refine ⟨dot s, fun U hU => mem_of_superset (inter_mem hn hs) ?_⟩
    rintro _ ⟨⟨t, rfl, -⟩, h⟩
    have h : t = s := h
    exact h ▸ mem_of_mem_nhds hU
  · push Not at inside
    have out (n : ℕ) : (layer n)ᶜ ∈ v := Ultrafilter.compl_mem_iff_notMem.mpr (inside n)
    have common (K : ℕ → Set (FiniteSupport I)) (clopen : ∀ n, IsClopen (K n))
        (large : ∀ n, K n ∈ v) : ∃ a, ∀ n, label a ∈ K n := by
      obtain ⟨x, hx⟩ := meets (fun n => K n ∩ (layer n)ᶜ)
        (fun n => (clopen n).inter (layer_part Subset.rfl).compl) fun n =>
          inter_mem (large n) (out n)
      rcases x with a | s
      · exact ⟨a, fun n => (hx n).1⟩
      · exact absurd ⟨s, rfl, rfl⟩ (hx s.card).2
    have single {K : Set (FiniteSupport I)} (clopen : IsClopen K) (large : K ∈ v) :
        ∃ a, label a ∈ K := (common (fun _ => K) (fun _ => clopen) fun _ => large).imp
          fun a h => h 0
    have spread {A B : Set I} (sub : A ⊆ B) (hA : slab A ∈ v) : slab B ∈ v := by
      by_contra hB
      obtain ⟨a, h, h'⟩ := single ((slab_clopen A).inter (slab_clopen B).compl)
        (inter_mem hA (Ultrafilter.compl_mem_iff_notMem.mpr hB))
      exact h' (sub h)
    let w : Filter I :=
      { sets := {A | slab A ∈ v}
        univ_sets := by
          by_contra h
          obtain ⟨a, h⟩ := single (slab_clopen univ).compl (Ultrafilter.compl_mem_iff_notMem.mpr h)
          exact h trivial
        sets_of_superset := fun hA sub => spread sub hA
        inter_sets := fun {A B} hA hB => by
          by_contra h
          obtain ⟨a, ⟨h1, h2⟩, h3⟩ := single
            (((slab_clopen A).inter (slab_clopen B)).inter (slab_clopen (A ∩ B)).compl)
            (inter_mem (inter_mem hA hB) (Ultrafilter.compl_mem_iff_notMem.mpr h))
          exact h3 ⟨h1, h2⟩ }
    have mem {A : Set I} : A ∈ w ↔ slab A ∈ v := Iff.rfl
    let w' : Ultrafilter I := Ultrafilter.ofComplNotMemIff w fun A => by
      rw [mem, mem]
      constructor
      · intro h
        by_contra h'
        obtain ⟨a, h1, h2⟩ := single ((slab_clopen Aᶜ).compl.inter (slab_clopen A).compl)
          (inter_mem (Ultrafilter.compl_mem_iff_notMem.mpr h)
            (Ultrafilter.compl_mem_iff_notMem.mpr h'))
        exact h1 h2
      · intro h h'
        obtain ⟨a, h1, h2⟩ := single ((slab_clopen A).inter (slab_clopen Aᶜ)) (inter_mem h h')
        exact h2 h1
    obtain ⟨a, ha⟩ := size w' fun A large =>
      common (fun n => slab (A n)) (fun n => slab_clopen _) large
    have ha : slab {a} ∈ v := ha
    refine ⟨label a, fun U hU => ?_⟩
    obtain ⟨V, sub, hV, aV⟩ := mem_nhds_iff.mp hU
    obtain ⟨F, hF⟩ := hV a aV
    refine mem_of_superset ?_ (hF.trans sub)
    have : cylinder a F = ⋂ A ∈ F, {x | code x A ↔ a ∈ A} := by ext; simp [cylinder]
    rw [this]
    refine (biInter_finset_mem F).mpr fun A _ => ?_
    by_cases h : a ∈ A
    · exact mem_of_superset (spread (singleton_subset_iff.mpr h) ha) fun x hx => iff_of_true hx h
    · have : slab A ∉ v := fun h' => by
        obtain ⟨b, h1, h2⟩ := single ((slab_clopen {a}).inter (slab_clopen A)) (inter_mem ha h')
        exact h ((show b = a from h1) ▸ h2)
      exact mem_of_superset (Ultrafilter.compl_mem_iff_notMem.mpr this)
        fun x hx => iff_of_false hx h

omit [Infinite I] in
theorem not_paracompact [Uncountable I] : ¬ ParacompactSpace (FiniteSupport I) := by
  classical
  intro para
  let cover : Option I → Set (FiniteSupport I) := fun o => o.elim (range label)ᶜ fun a => slab {a}
  obtain ⟨V, Vo, full, sparse, inside⟩ := precise_refinement cover
    (by rintro (_ | a)
        · exact dots_open fun a h => h ⟨a, rfl⟩
        · exact (slab_clopen _).isOpen)
    (iUnion_eq_univ_iff.mpr fun x => by
      rcases x with a | s
      · exact ⟨some a, rfl⟩
      · exact ⟨none, by rintro ⟨a, h⟩; cases h⟩)
  have own (a : I) : label a ∈ V (some a) := by
    obtain ⟨o, h⟩ := iUnion_eq_univ_iff.mp full (label a)
    rcases o with _ | b
    · exact absurd ⟨a, rfl⟩ (inside none h)
    · have : a = b := inside (some b) h
      exact this ▸ h
  let rest (a : I) : Set (FiniteSupport I) := ⋃ b : {b : I // b ≠ a}, closure (V (some b))
  have closed (a : I) : IsClosed (rest a) :=
    (sparse.closure.comp_injective (g := fun b : {b : I // b ≠ a} => some b.1)
      fun b c h => Subtype.ext (Option.some.inj h)).isClosed_iUnion fun _ => isClosed_closure
  have avoid (a : I) : label a ∉ rest a := by
    intro h
    obtain ⟨b, h⟩ := mem_iUnion.mp h
    have : label a ∈ slab {b.1} :=
      closure_minimal (inside (some b.1)) (slab_clopen _).isClosed h
    exact b.2 (show a = b.1 from this).symm
  choose F hF using fun a => ((Vo (some a)).sdiff (closed a)) a ⟨own a, avoid a⟩
  let box (a : I) : Set (Set I → Bool) := Set.pi (F a) fun A => {decide (a ∈ A)}
  have apart : Pairwise (Function.onFun Disjoint box) := by
    intro a b ne
    refine disjoint_left.mpr fun g ha hb => ?_
    let s : Finset (Set I) := (F a ∪ F b).filter fun A => g A = true
    have hit {c : I} (sub : F c ⊆ F a ∪ F b) (hc : g ∈ box c) : dot s ∈ cylinder c (F c) := by
      intro A hA
      have value : g A = decide (c ∈ A) := hc A hA
      change A ∈ s ↔ _
      simp [s, value, sub hA, -Finset.mem_union]
    have first := hF a (hit Finset.subset_union_left ha)
    have second := hF b (hit Finset.subset_union_right hb)
    exact first.2 (mem_iUnion.mpr ⟨⟨b, ne.symm⟩, subset_closure second.1⟩)
  let toss : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure
  let μ : Measure (Set I → Bool) := Measure.infinitePi fun _ => toss
  have countable := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) (As := box)
    (fun a => MeasurableSet.pi (F a).countable_toSet fun _ _ => measurableSet_singleton _) apart
  have positive (a : I) : 0 < μ (box a) := by
    rw [Measure.infinitePi_pi _ fun _ _ => measurableSet_singleton _]
    refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun A _ => ?_)
    simp [toss]
  have : (univ : Set I).Countable := countable.mono fun a _ => positive a
  exact not_countable (countable_univ_iff.mp this)

end FiniteSupport

-- Supplied example for Table 23 (printed p. 351, PDF 371:72).
theorem p371_l72 : ∃ (X : Type) (_ : TopologicalSpace X),
    T4Space X ∧ Realcompact X ∧ ¬ ParacompactSpace X :=
  haveI : Uncountable (Set ℕ) := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_set_nat]; exact Cardinal.aleph0_lt_continuum
  ⟨FiniteSupport (Set ℕ), inferInstance, inferInstance,
    FiniteSupport.real (nonmeasurablePowers nonmeasurableNaturals), FiniteSupport.not_paracompact⟩
abbrev RealcompactNormalNotParacompact := p371_l72

end Wilansky.TopologyForAnalysis.Appendix
