import Trench.IntroductionToRealAnalysis.Chapter07.Primitives
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Set
open Lebl.BasicAnalysis1.Chapter05 (area RI)
open scoped Classical

theorem p476_l30 {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
    {f : X ι → X κ → ℝ} (c : IsCompact s) (d : IsCompact t)
    (h : ContinuousOn (flatten f) (crossBox s t)) :
    Riemann (crossBox s t) (flatten f) ∧
    (∀ x ∈ s, Riemann t (f x)) ∧ (∀ y ∈ t, Riemann s (fun x => f x y)) := by
  have z : IsCompact (crossBox s t) :=
    (Homeomorph.sumPiEquivProdPi ι κ (fun _ => ℝ)).isCompact_preimage.mpr (c.prod d)
  refine ⟨theorem_10_1_15 z h,fun x hx => theorem_10_1_15 d ?_,fun y hy => theorem_10_1_15 c ?_⟩
  · exact h.comp (f := fun y => Sum.elim x y) (by
      apply Continuous.continuousOn; rw [continuous_pi_iff]; rintro (i|j)
      · exact continuous_const
      exact continuous_apply j) (fun _ hy => ⟨hx,hy⟩)
  exact h.comp (f := fun x => Sum.elim x y) (by
    apply Continuous.continuousOn; rw [continuous_pi_iff]; rintro (i|j)
    · exact continuous_apply i
    exact continuous_const) (fun _ hx => ⟨hx,hy⟩)

abbrev p477_l37 := @combineGrids
abbrev p477_l39 := @splitBlock

theorem p477_l52_corrected {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)}
    {f : X ι → X κ → ℝ} {y : X κ} (r : Riemann s (fun x => f x y)) (P : Grid ι) :
    RInt s (fun x => f x y) = ∑ i, RInt (Block s P i) (fun x => f x y) :=
  (exercise_7_1_28_a r P).2

-- The section at outer tag zero is zero, while the second cell gets
-- the constant value one if its inner index also changes the outer tag.
theorem p477_l52_counterexample :
    let y := fun i : Fin 2 => (i.val : ℝ)
    let F := fun (_ : ℝ) (v : ℝ) => v
    (∀ i, y i ∈ Icc (i.val : ℝ) (i.val+1)) ∧
      area (fun x => F x (y 0)) 0 2 ≠ ∑ i, area (fun x => F x (y i)) i.val (i.val+1) := by
  intro y F
  refine ⟨fun i => ⟨le_rfl,by unfold y; linarith⟩,?_⟩
  rw [Fin.sum_univ_two,(constant (by norm_num : (0:ℝ) ≤ 2) (y 0)).2]
  have e (i : Fin 2) := (constant (by linarith : (i.val:ℝ) ≤ i.val+1) (y i)).2
  rw [e 0,e 1]
  norm_num [y]

theorem p479_l33_corrected {n : ℕ} {S : Set (X (prefixes n))} {a b : Line}
    {f : X (prefixes n) → Line → ℝ}
    (h : ∀ y ∈ Icc a b, PrefixData n S (fun x => f x y)) :
    ∀ y ∈ Icc a b, Nested n S (fun x => f x y) (RInt S (fun x => f x y)) :=
  fun y hy => (theorem_7_2_4 (h y hy)).2

theorem p480_l03 {n : ℕ} (σ : Equiv.Perm (prefixes n))
    {S : Set (X (prefixes n))} {f : X (prefixes n) → ℝ} (r : Riemann S f)
    (p : PrefixData n ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) ⁻¹' S)
      (f ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ)) :
    Nested n ((MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) ⁻¹' S)
      (f ∘ MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ) (RInt S f) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ => ℝ) σ
  have w : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ σ
  have q := setIntegral_map_equiv (μ := volume) e f S
  rw [w.map_eq] at q
  obtain ⟨i,v⟩ := theorem_7_2_4 p
  erw [bridge r,q,← bridge i]
  exact v

theorem p482_l05 {a b : ℝ} {l u : ℝ → ℝ} {F : ℝ → ℝ → ℝ} (p : a ≤ b)
    (r : OnRegion (region a b l u) (onPair F)) (q : ∀ x ∈ Icc a b, RI (F x) (l x) (u x)) :
    twice a b l u F (RegionInt (region a b l u) (onPair F)) := by
  let S := region a b l u
  let g := fun x => area (F x) (l x) (u x)
  have v (x : Line) (hx : x ∈ segmentBox a b) :
      OnRegion (fiber S x) (fun y => onPair F (Sum.elim x y)) ∧
      RegionInt (fiber S x) (fun y => onPair F (Sum.elim x y)) = g (x 0) := by
    have z : fiber S x = segmentBox (l (x 0)) (u (x 0)) := by
      ext y; rw [segmentMem]; exact and_iff_right hx
    rw [z]
    exact lineValue ⟨q _ (segmentMem.mp hx),rfl⟩
  obtain ⟨k,t⟩ := theorem_7_2_6 r (show ∀ z ∈ S, base z ∈ segmentBox a b from fun _ hz => hz.1)
    (fun x hx => (v x hx).1)
  obtain ⟨i,e⟩ := p096_l60 k (g := fun x => g (x 0)) (fun x hx => (v x hx).2.symm)
  obtain ⟨_,_,h,w⟩ := p091_l07 p g
  exact ⟨q,h.mp i,w.symm.trans (e.trans t)⟩

def stages : ℕ → Type
  | 0 => Fin 1
  | n+1 => Fin 1 ⊕ stages n

instance (n : ℕ) : Fintype (stages n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin 1 ⊕ stages n))

-- Each choice of the outer variable may have different limits below it.
inductive SectionData : (n : ℕ) → Set (X (stages n)) → (X (stages n) → ℝ) → Prop
  | last {a b : Line} {f : Line → ℝ} (r : OnRegion (Icc a b) f) :
      SectionData 0 (Icc a b) f
  | step {n} {S : Set (X (Fin 1 ⊕ stages n))} {f : X (Fin 1 ⊕ stages n) → ℝ}
      {a b : Line} (r : OnRegion S f) (k : ∀ z ∈ S, (fun i => z (.inl i)) ∈ Icc a b)
      (q : ∀ x ∈ Icc a b, SectionData n (fiber S x) (fun y => f (Sum.elim x y))) :
      SectionData (n+1) S f

inductive SectionResult : (n : ℕ) → Set (X (stages n)) → (X (stages n) → ℝ) → ℝ → Prop
  | last {a b : Line} {f : Line → ℝ} (r : Riemann (Icc a b) f) :
      SectionResult 0 (Icc a b) f (RInt (Icc a b) f)
  | step {n} {S : Set (X (Fin 1 ⊕ stages n))} {f : X (Fin 1 ⊕ stages n) → ℝ}
      {a b : Line} {g : Line → ℝ} (k : ∀ z ∈ S, (fun i => z (.inl i)) ∈ Icc a b)
      (q : ∀ x ∈ Icc a b, SectionResult n (fiber S x) (fun y => f (Sum.elim x y)) (g x))
      (r : Riemann (Icc a b) g) : SectionResult (n+1) S f (RInt (Icc a b) g)

theorem p486_l03_corrected {n} {S : Set (X (stages n))} {f : X (stages n) → ℝ}
    (h : SectionData n S f) : OnRegion S f ∧ SectionResult n S f (RegionInt S f) := by
  induction h with
  | @last a b f r =>
    obtain ⟨i,e⟩ := p125_l10 r Subset.rfl
    obtain ⟨j,q⟩ := p096_l60 i (g := f) (fun x hx => (indicator_of_mem hx _).symm)
    refine ⟨r,?_⟩
    exact (congrArg (SectionResult 0 (Icc a b) f) (e.trans q.symm)).mpr (.last j)
  | @step n S f a b r k q ih =>
    obtain ⟨i,e⟩ := theorem_7_2_6 r k (fun x hx => (ih x hx).1)
    refine ⟨r,?_⟩
    refine (congrArg (SectionResult (n+1) S f) e).mp ?_
    exact .step k (fun x hx => (ih x hx).2) i

theorem p480_l33 (n : ℕ) : Fintype.card (Equiv.Perm (Fin n)) = Nat.factorial n := by
  rw [Fintype.card_perm,Fintype.card_fin]

abbrev ContinuousProductHasEverySlice := @p476_l30 -- 476:30-30
abbrev CombineTwoCoordinateGrids := @p477_l37 -- 477:35-39
abbrev ProjectEveryProductCell := @p477_l39 -- 477:37-39
abbrev DecomposeWithOuterTagFixed := @p477_l52_corrected -- 477:51-64
abbrev VaryingTheOuterTagChangesTheSum := @p477_l52_counterexample -- 477:51-64
abbrev PrefixAtFixedLastArgument := @p479_l33_corrected -- 479:29-46
abbrev PermutedPrefixFormula := @p480_l03 -- 479:97-480:32
abbrev NumberOfAxisOrders := @p480_l33 -- 480:33-35
abbrev HorizontalSectionFormula := @p482_l05 -- 482:5-25
abbrev VariableBoundsAtEveryStage := @p486_l03_corrected -- 486:3-27
end Trench.IntroductionToRealAnalysis.Chapter07
