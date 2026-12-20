import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Residues
import Lebl.GuideToCultivatingComplexAnalysis.Chapter04.Green

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter05
open Set Metric Complex Filter Bornology Chapter01 Chapter02 Chapter03 Chapter04
open scoped Topology OnePoint
variable {f g : ℂ → ℂ} {p : ℂ} {U S : Set ℂ} {A : List (ℤ × Track U)} {k : ℕ}

def definition_5_2_8 (f : ℂ → ℂ) (U S : Set ℂ) :=
  S ⊆ U ∧ IsOpen (U \ S) ∧ (∀ p ∈ S, ∀ᶠ z in 𝓝[≠] p, z ∉ S) ∧
  Holomorphic f (U \ S) ∧ ∀ p ∈ S, Pole f p
abbrev WithPoles := definition_5_2_8

def p130_l36 (f : ℂ → ℂ) (S : Set ℂ) (z : ℂ) : OnePoint ℂ := by
  classical
  exact if z ∈ S then ∞ else finPt (f z)
abbrev SphereExtension := p130_l36

theorem p130_l38 (h : WithPoles f U S) : ContinuousOn (SphereExtension f S) U := by
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases b : z ∈ S
  · rw [continuousAt_iff_punctured_nhds]
    have E : SphereExtension f S z = ∞ := by simp [SphereExtension,p130_l36,b]
    rw [E]
    apply (finiteToInfinity.comp (h.2.2.2.2 z b).2).congr'
    filter_upwards [h.2.2.1 z b] with w hw
    simp [SphereExtension,p130_l36,hw,Function.comp_def]
  apply (OnePoint.continuous_coe.continuousAt.comp
    (h.2.2.2.1 z ⟨hz,b⟩).continuousAt).congr
  filter_upwards [h.2.1.eventually_mem ⟨hz,b⟩] with w hw
  simp [SphereExtension,p130_l36,hw.2,Function.comp_def]
abbrev ContinuityThroughPoles := @p130_l38

open Classical in
def p131_l03 (F : OnePoint ℂ → OnePoint ℂ) (p : OnePoint ℂ) :=
  let chart := p.elim (fun z : ℂ => Reciprocal (finPt z))
    (fun c => fun z => finPt (c+z))
  let output := if F p = ∞ then Reciprocal else id
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝 0, output (F (chart z)) = finPt (g z)
abbrev SphereHolomorphicAt := p131_l03

theorem exercise_5_2_25_counterexample :
    ∃ F : OnePoint ℂ → OnePoint ℂ, (∀ p, SphereHolomorphicAt F p) ∧
      {p | F p = finPt 0}.Infinite := by
  refine ⟨fun _ => finPt 0,fun p => ?_,?_⟩
  · refine ⟨fun _ => 0,analyticAt_const,?_⟩
    simp [finPt]
  simp; exact Set.infinite_univ
abbrev InfiniteZeroFiber := exercise_5_2_25_counterexample

def Good (f : ℂ → ℂ) := {z | AnalyticAt ℂ f z ∧ f z ≠ 0}

lemma goodOpen (f : ℂ → ℂ) : IsOpen (Good f) :=
  isOpen_iff_mem_nhds.mpr fun _ h => h.1.eventually_analyticAt.and
    (h.1.continuousAt.eventually (isOpen_ne.mem_nhds h.2))

lemma goodMeromorphic (h : WithPoles f U S) : MeromorphicOn f U := by
  intro z hz
  by_cases b : z ∈ S
  · exact meromorphicPole (h.2.2.2.2 z b)
  exact (analytic h.2.1 h.2.2.2.1 _ ⟨hz,b⟩).meromorphicAt

lemma noPoleAtAnalytic (h : Pole f p) (a : AnalyticAt ℂ f p) : False :=
  (not_lt_of_ge a.meromorphicOrderAt_nonneg)
    ((tendsto_cobounded_iff_meromorphicOrderAt_neg a.meromorphicAt).mp h.2)

theorem p136_l26 (h : WithPoles f U S) (u : p ∈ U) :
    p ∉ Good f ↔ p ∈ S ∨ f p = 0 := by
  constructor
  · intro n
    exact or_iff_not_imp_left.mpr fun b => by_contra fun e =>
      n ⟨analytic h.2.1 h.2.2.2.1 _ ⟨u,b⟩,e⟩
  rintro (b|b) a
  · exact noPoleAtAnalytic (h.2.2.2.2 p b) a.1
  exact a.2 b
abbrev ExceptionalPoints := @p136_l26

lemma withoutPoles (o : IsOpen U) (d : Holomorphic f U) : WithPoles f U ∅ :=
  ⟨empty_subset _,by simpa,by simp,by simpa,by simp⟩

def core (A : List (ℤ × Track U)) := {z | z ∉ trace A ∧ Winding A z = 0}ᶜ

lemma coreCompact (a : Cycle A) : IsCompact (core A) := by
  have b : IsBounded (core A) := (vanishesFar a).mono fun z hz j => j hz
  exact isCompact_iff_isClosed_bounded.mpr ⟨(p097_l63 a).isClosed_compl,b⟩

lemma coreSub (n : NullIn A U) : core A ⊆ U :=
  fun z hz => by_contra fun j => hz ⟨fun w => j (traceSubset A w),n z j⟩

lemma noFlatCore (a : Cycle A) (n : NullIn A U) (m : MeromorphicOn f U)
    (t : trace A ⊆ Good f) (hp : p ∈ core A) :
    meromorphicOrderAt f p ≠ ⊤ := by
  let X := {z ∈ core A | meromorphicOrderAt f z = ⊤}
  have off (z) (hz : z ∈ X) : z ∉ trace A := by
    intro b
    have q := t b
    have k := hz.2
    rw [q.1.meromorphicOrderAt_eq,q.1.analyticOrderAt_eq_zero.mpr q.2] at k
    simp at k
  have o : IsOpen X := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have H : ∀ᶠ w in 𝓝 z, w ∈ core A := (indexLocal a (off z hz)).mono
      fun w hw j => hz.1 ⟨off z hz,hw.2.symm.trans j.2⟩
    have E := meromorphicOrderAt_eq_top_iff.mp hz.2
    filter_upwards [H,eventually_eventually_nhds.mpr (eventually_nhdsWithin_iff.mp E)] with w b e
    by_cases l : w = z
    · rwa [l]
    refine ⟨b,meromorphicOrderAt_eq_top_iff.mpr (eventually_nhdsWithin_of_eventually_nhds ?_)⟩
    filter_upwards [e,isOpen_ne.mem_nhds l] with y i j
    exact i j
  have c : IsClosed X := by
    apply isClosed_of_closure_subset
    intro z hz
    have i : z ∈ core A := closure_minimal (fun _ h => h.1 : X ⊆ core A)
      (coreCompact a).isClosed hz
    refine ⟨i,?_⟩
    by_contra b
    have M := m z (coreSub n i)
    have H := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero M).mp b
    obtain ⟨w,hw,j⟩ := mem_closure_iff_nhds.mp hz _
      (eventually_nhdsWithin_iff.mp (M.eventually_analyticAt.and H))
    have e : w ≠ z := by rintro rfl; exact b j.2
    have y := j.2
    rw [(hw e).1.meromorphicOrderAt_eq,(hw e).1.analyticOrderAt_eq_zero.mpr (hw e).2] at y
    simp at y
  intro h
  have b := (show IsClopen X from ⟨c,o⟩).eq_univ ⟨p,hp,h⟩
  obtain ⟨z,hz⟩ := (vanishesFar a).exists
  exact (show z ∈ X by rw [b]; trivial).1 hz

theorem exercise_5_4_1 (a : Cycle A) (n : NullIn A U) (h : WithPoles f U S)
    (t : trace A ⊆ Good f) : (core A \ Good f).Finite := by
  have m := goodMeromorphic h
  by_contra b
  obtain ⟨z,hz,e⟩ := Set.Infinite.exists_accPt_of_subset_isCompact b (coreCompact a) sdiff_subset
  have k := m z (coreSub n hz)
  have v := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero k).mp (noFlatCore a n m t hz)
  obtain ⟨w,u,b,c⟩ := ((accPt_iff_frequently_nhdsNE.mp e).and_eventually
    (k.eventually_analyticAt.and v)).exists
  exact u.2 ⟨b,c⟩
abbrev FiniteIndexedDivisor := @exercise_5_4_1

theorem exercise_5_4_2 (o : IsOpen U) (a : Cycle A) (n : NullIn A U)
    (h : WithPoles f U S) (t : trace A ⊆ Good f) :
    ∃ V ⊆ U, IsOpen V ∧ trace A ⊆ V ∧ NullIn A V ∧
      V \ Good f = core A \ Good f ∧ ∀ z ∈ V \ Good f, Winding A z ≠ 0 := by
  let V := U ∩ (Good f ∪ {z | z ∉ trace A ∧ Winding A z ≠ 0})
  have b : IsOpen {z | z ∉ trace A ∧ Winding A z ≠ 0} :=
    isOpen_iff_mem_nhds.mpr fun z hz => (indexLocal a hz.1).mono
      fun _ k => ⟨k.1,k.2 ▸ hz.2⟩
  have i : core A ⊆ V := by
    intro z hz
    refine ⟨coreSub n hz,?_⟩
    by_cases j : z ∈ trace A
    · exact Or.inl (t j)
    exact Or.inr ⟨j,fun k => hz ⟨j,k⟩⟩
  have e (z) (hz : z ∈ V \ Good f) := (hz.1.2.resolve_left hz.2).2
  refine ⟨V,inter_subset_left,o.inter ((goodOpen f).union b),fun z hz =>
    ⟨traceSubset A hz,.inl (t hz)⟩,fun z hz => by_contra fun j =>
      hz (i fun k => j k.2),?_,e⟩
  exact Subset.antisymm (fun z hz => ⟨fun k => e z hz k.2,hz.2⟩)
    (fun _ hz => ⟨i hz.1,hz.2⟩)
abbrev ExciseZeroIndexDefects := @exercise_5_4_2

def support (f : ℂ → ℂ) (V : Set ℂ) : Finset ℂ := by
  classical
  exact if h : (V \ Good f).Finite then h.toFinset else ∅

lemma memSupport {V : Set ℂ} (b : (V \ Good f).Finite) :
    p ∈ support f V ↔ p ∈ V ∧ p ∉ Good f := by
  simp [support,b]

def multiplicity (f : ℂ → ℂ) (p : ℂ) := (meromorphicOrderAt f p).untop₀
def count (f : ℂ → ℂ) (V : Set ℂ) := ∑ z ∈ support f V, multiplicity f z

theorem p136_l56_zero (v : ZeroOfOrder f p k) : multiplicity f p = k := by
  simp [multiplicity,zeroSigned v]
abbrev PositiveMultiplicity := @p136_l56_zero

theorem p136_l58_pole (v : PoleOfOrder f p k) : multiplicity f p = -(k:ℤ) := by
  simp [multiplicity,(poleSigned v).2]
abbrev NegativeMultiplicity := @p136_l58_pole

end Lebl.GuideToCultivatingComplexAnalysis.Chapter05
