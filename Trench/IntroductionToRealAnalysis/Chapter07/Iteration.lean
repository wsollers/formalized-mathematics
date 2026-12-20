import Trench.IntroductionToRealAnalysis.Chapter07.Samples
import Lebl.BasicAnalysis2.Chapter09.Leibniz

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 MeasureTheory Function Set
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
  {F : X ι → X κ → ℝ} {v : ℝ}

abbrev p472_l55 := @Sections
def p473_l03 (s : Set (X ι)) (t : Set (X κ)) (F : X ι → X κ → ℝ) (v : ℝ) :=
  (∀ x ∈ s, Riemann t (F x)) ∧ Riemann s (fun x => RInt t (F x)) ∧
    RInt s (fun x => RInt t (F x)) = v
abbrev theorem_7_2_1 := @p104_l69
abbrev p474_l27 := @p105_l56

theorem corollary_7_2_2 (r : Joint s t F v) (a : ∀ x ∈ s, Riemann t (F x))
    (b : ∀ y ∈ t, Riemann s (fun x => F x y)) :
    RInt s (fun x => RInt t (F x)) = RInt t (fun y => RInt s (fun x => F x y)) := by
  obtain ⟨u,w⟩ := p106_l55 r a b
  exact u.trans w.symm

theorem theorem_7_2_3 (c : IsCompact s) (d : IsCompact t)
    (r : Riemann (crossBox s t) (flatten F)) (q : ∀ y ∈ t, Riemann s (fun x => F x y)) :
    Riemann t (fun y => RInt s (fun x => F x y)) ∧
    RInt t (fun y => RInt s (fun x => F x y)) = RInt (crossBox s t) (flatten F) :=
  p104_l69 (transpose ((p104_l29 c d).mpr ⟨r,rfl⟩)) q

-- Associate a coordinate list to the left. Each level requires its
-- joint integral, recursively for *every* value of the final variable.
def prefixes : (n : ℕ) → Type
  | 0 => Fin 1
  | n+1 => prefixes n ⊕ Fin 1

instance (n : ℕ) : Fintype (prefixes n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (prefixes n ⊕ Fin 1))

inductive PrefixData : (n : ℕ) → Set (X (prefixes n)) → (X (prefixes n) → ℝ) → Prop
  | first {a b : Line} {f : Line → ℝ} (r : Riemann (Icc a b) f) : PrefixData 0 (Icc a b) f
  | next {n} {s : Set (X (prefixes n))} {a b : Line} {f : X (prefixes n) → Line → ℝ}
      (c : IsCompact s) (r : Riemann (crossBox s (Icc a b)) (flatten f))
      (q : ∀ y ∈ Icc a b, PrefixData n s (fun x => f x y)) :
      PrefixData (n+1) (crossBox s (Icc a b)) (flatten f)

inductive Nested : (n : ℕ) → Set (X (prefixes n)) → (X (prefixes n) → ℝ) → ℝ → Prop
  | first {a b : Line} {f : Line → ℝ} (r : Riemann (Icc a b) f) :
      Nested 0 (Icc a b) f (RInt (Icc a b) f)
  | next {n} {s : Set (X (prefixes n))} {a b : Line} {f : X (prefixes n) → Line → ℝ}
      {g : Line → ℝ} (q : ∀ y ∈ Icc a b, Nested n s (fun x => f x y) (g y))
      (r : Riemann (Icc a b) g) :
      Nested (n+1) (crossBox s (Icc a b)) (flatten f) (RInt (Icc a b) g)

theorem theorem_7_2_4 {n} {S : Set (X (prefixes n))} {f : X (prefixes n) → ℝ}
    (h : PrefixData n S f) : Riemann S f ∧ Nested n S f (RInt S f) := by
  induction h with
  | first r => exact ⟨r,.first r⟩
  | next c r q ih =>
    obtain ⟨i,e⟩ := theorem_7_2_3 c isCompact_Icc r fun y hy => (ih y hy).1
    refine ⟨r,?_⟩
    erw [← e]
    exact .next (fun y hy => (ih y hy).2) i

abbrev theorem_7_2_5 := @p106_l92
theorem example_7_2_5 {a b : X (Fin 3)} {f : X (Fin 3) → ℝ} (p : a ≤ b)
    (c : ContinuousOn f (Icc a b)) : allOrders 3 a b f (RInt (Icc a b) f) :=
  theorem_7_2_5 p c
abbrev exercise_7_2_2_a := @theorem_7_2_3 (Fin 1) (Fin 2) inferInstance inferInstance
abbrev exercise_7_2_2_b := @theorem_7_2_3 (Fin 2) (Fin 1) inferInstance inferInstance
abbrev exercise_7_2_3 := @Lebl.BasicAnalysis2.Chapter09.p065_l13

theorem exercise_7_2_9_a (c : IsCompact s) (d : IsCompact t)
    (h : Limited (s ×ˢ t) (uncurry F)) :
    lower (crossBox s t) (flatten F) ≤ lower s (fun x => lower t (F x)) := by
  have k := fun x hx => (bracket d (sliceBd h (x := x) hx) ∅).2.1
  have w : ∀ x ∈ s, lower t (F x) ≤ lower t (F x) ∧ lower t (F x) ≤ upper t (F x) :=
    fun x hx => ⟨le_rfl,k x hx⟩
  apply csSup_le (range_nonempty _)
  rintro _ ⟨P,rfl⟩
  rw [L,p105_l14 _ d]
  exact (p105_l56 d h w _ _).1.trans (bracket c (sectionBounds d h w) _).1

theorem exercise_7_2_9_b (c : IsCompact s) (d : IsCompact t)
    (h : Limited (s ×ˢ t) (uncurry F)) :
    upper s (fun x => upper t (F x)) ≤ upper (crossBox s t) (flatten F) := by
  have w : ∀ x ∈ s, lower t (F x) ≤ upper t (F x) ∧ upper t (F x) ≤ upper t (F x) :=
    fun x hx => ⟨(bracket d (sliceBd h hx) ∅).2.1,le_rfl⟩
  apply le_csInf (range_nonempty _)
  rintro _ ⟨P,rfl⟩
  rw [U,p105_l14 _ d]
  exact (bracket c (sectionBounds d h w) _).2.2.trans (p105_l56 d h w _ _).2

theorem exercise_7_2_10_corrected (c : IsCompact s) (d : IsCompact t)
    (r : Riemann (crossBox s t) (flatten F)) :
    let l := fun x => lower t (F x)
    let u := fun x => upper t (F x)
    Riemann s l ∧ Riemann s u ∧ RInt s l = RInt (crossBox s t) (flatten F) ∧
    RInt s u = RInt (crossBox s t) (flatten F) := by
  intro l u
  have h := ((p104_l29 c d).mpr ⟨r,rfl⟩).2.2.1
  have k (x) (hx : x ∈ s) : l x ≤ u x := (bracket d (sliceBd h hx) ∅).2.1
  have b := sectionBounds d h (g := l) fun x hx => ⟨le_rfl,k x hx⟩
  have a := sectionBounds d h (g := u) fun x hx => ⟨k x hx,le_rfl⟩
  have e : upper s l ≤ upper s u := by
    apply le_csInf (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    apply (bracket c b P).2.2.trans
    apply Finset.sum_le_sum; intro i _
    rcases (Block s P i).eq_empty_or_nonempty with z|z
    · simp [z]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply csSup_le (z.image l)
    rintro _ ⟨x,hx,rfl⟩
    exact (k x hx.1).trans (le_csSup
      (bounds a (show Block s P i ⊆ s from fun _ y => y.1)).2 (mem_image_of_mem u hx))
  have n : lower s l ≤ lower s u := by
    apply csSup_le (range_nonempty _)
    rintro _ ⟨P,rfl⟩
    apply le_trans _ (bracket c a P).1
    apply Finset.sum_le_sum; intro i _
    rcases (Block s P i).eq_empty_or_nonempty with z|z
    · simp [z]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply le_csInf (z.image u)
    rintro _ ⟨x,hx,rfl⟩
    exact (csInf_le (bounds b (show Block s P i ⊆ s from fun _ y => y.1)).1
      (mem_image_of_mem l hx)).trans (k x hx.1)
  have w := exercise_7_2_9_a c d h
  have z := (exercise_7_2_9_b c d h).trans r.2.2.ge
  have i := theorem_7_1_7 c b
  have j := theorem_7_1_7 c a
  change lower (crossBox s t) (flatten F) ≤ lower s l at w
  change upper s u ≤ lower (crossBox s t) (flatten F) at z
  exact ⟨⟨c,b,by linarith⟩,⟨c,a,by linarith⟩,(i.trans (e.trans z)).antisymm w,
    (j.trans z).antisymm (w.trans n)⟩

lemma boxCross (a b : X ι) (c d : X κ) :
    crossBox (Icc a b) (Icc c d) = Icc (Sum.elim a c) (Sum.elim b d) := by
  ext z
  change ((fun i => z (.inl i)) ∈ Icc a b ∧ (fun j => z (.inr j)) ∈ Icc c d) ↔ _
  simp [Pi.le_def,Sum.forall]; tauto

def fiber (S : Set (X (ι ⊕ κ))) (x : X ι) := {y : X κ | Sum.elim x y ∈ S}

-- No regularity of the endpoints is used: every nonempty slice must
-- have its own proper integral, including the endpoints of the base.
theorem theorem_7_2_6 {a b : X ι} {S : Set (X (ι ⊕ κ))} {f : X (ι ⊕ κ) → ℝ}
    (r : OnRegion S f) (k : ∀ z ∈ S, (fun i => z (.inl i)) ∈ Icc a b)
    (w : ∀ x ∈ Icc a b, OnRegion (fiber S x) (fun y => f (Sum.elim x y))) :
    let g := fun x => RegionInt (fiber S x) (fun y => f (Sum.elim x y))
    Riemann (Icc a b) g ∧ RInt (Icc a b) g = RegionInt S f := by
  intro g
  obtain ⟨l,u,h⟩ := enclose (regionBound r)
  let c := fun j => l (.inr j)
  let d := fun j => u (.inr j)
  have sub : S ⊆ crossBox (Icc a b) (Icc c d) := fun z hz =>
    ⟨k z hz,fun j => (h hz).1 (.inr j),fun j => (h hz).2 (.inr j)⟩
  rw [boxCross] at sub
  obtain ⟨i,e⟩ := p125_l10 r sub
  let G := fun (x : X ι) (y : X κ) => S.indicator f (Sum.elim x y)
  have eq : flatten G = S.indicator f := by
    ext z; change S.indicator f (Sum.elim (fun i => z (.inl i)) (fun j => z (.inr j))) = _
    congr 1; ext j; cases j <;> rfl
  have j : Joint (Icc a b) (Icc c d) G (RegionInt S f) :=
    (p104_l29 isCompact_Icc isCompact_Icc).mpr (by rw [boxCross,eq]; exact ⟨i,e.symm⟩)
  have v (x) (hx : x ∈ Icc a b) : Riemann (Icc c d) (G x) ∧ g x = RInt (Icc c d) (G x) := by
    have u : fiber S x ⊆ Icc c d := fun y hy =>
      ⟨fun m => (h hy).1 (.inr m),fun m => (h hy).2 (.inr m)⟩
    have E : G x = (fiber S x).indicator (fun y => f (Sum.elim x y)) := by
      ext y; by_cases q : Sum.elim x y ∈ S <;> simp [G,fiber,q]
    rw [E]
    exact p125_l10 (w x hx) u
  obtain ⟨l,q⟩ := p104_l69 j fun x hx => (v x hx).1
  obtain ⟨m,n⟩ := p096_l60 l (g := g) (fun x hx => (v x hx).2)
  exact ⟨m,n.trans q⟩

theorem theorem_7_2_7 {a b : Line} {S : Set (X (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)))}
    {f : X (Fin 1 ⊕ (Fin 1 ⊕ Fin 1)) → ℝ}
    (r : OnRegion S f) (k : ∀ z ∈ S, (fun i => z (.inl i)) ∈ Icc a b)
    (c d : Line → Line)
    (slices : ∀ z ∈ Icc a b, OnRegion (fiber S z) (fun w => f (Sum.elim z w)))
    (mid : ∀ z ∈ Icc a b, ∀ w ∈ fiber S z, (fun i => w (.inl i)) ∈ Icc (c z) (d z))
    (inner : ∀ z ∈ Icc a b, ∀ y ∈ Icc (c z) (d z),
      OnRegion (fiber (fiber S z) y) (fun x => f (Sum.elim z (Sum.elim y x)))) :
    let g := fun z y => RegionInt (fiber (fiber S z) y) (fun x => f (Sum.elim z (Sum.elim y x)))
    let h := fun z => RInt (Icc (c z) (d z)) (g z)
    (∀ z ∈ Icc a b, Riemann (Icc (c z) (d z)) (g z)) ∧ Riemann (Icc a b) h ∧
    RInt (Icc a b) h = RegionInt S f := by
  intro g h
  have v := fun z hz => theorem_7_2_6 (slices z hz) (mid z hz) (inner z hz)
  obtain ⟨u,e⟩ := theorem_7_2_6 r k slices
  obtain ⟨w,l⟩ := p096_l60 u (g := h) (fun z hz => (v z hz).2)
  exact ⟨fun z hz => (v z hz).1,w,l.trans e⟩

abbrev CoordinateSections := @p472_l55 -- 472:55-76
abbrev SuccessiveProperIntegral := @p473_l03 -- 473:3-36
abbrev IntegrateProperSections := @theorem_7_2_1 -- 474:3-475:55
abbrev OuterSumsBetweenProductSums := @p474_l27 -- 474:27-475:10
abbrev TwoProperOrders := @corollary_7_2_2 -- 476:3-29
abbrev IntegrateFirstCoordinateBlock := @theorem_7_2_3 -- 477:21-478:90
abbrev IterationFromAllPrefixSections := @theorem_7_2_4 -- 479:3-46
abbrev ContinuousBoxEveryOrder := @theorem_7_2_5 -- 480:33-45
abbrev SixOrdersForThreeAxes := @example_7_2_5 -- 480:46-108
abbrev VariableCrossSectionReduction := @theorem_7_2_6 -- 481:3-62
abbrev NestedRegionReduction := @theorem_7_2_7 -- 486:28-62
abbrev IntegrateOneThenTwo := @exercise_7_2_2_a -- 490:42-57
abbrev IntegrateTwoThenOne := @exercise_7_2_2_b -- 490:58-491:10
abbrev ContinuousParameterizedSection := @exercise_7_2_3 -- 491:11-17
abbrev LowerEnvelopeAfterSlicing := @exercise_7_2_9_a -- 492:67-79
abbrev UpperEnvelopeAfterSlicing := @exercise_7_2_9_b -- 492:80-90
abbrev IterateWithoutProperSections := @exercise_7_2_10_corrected -- 492:91-118
end Trench.IntroductionToRealAnalysis.Chapter07
