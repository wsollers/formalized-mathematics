import Lebl.BasicAnalysis2.Chapter10.Support
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter10
open MeasureTheory Set Filter Function
open scoped Classical Topology

variable {ι κ : Type} [Fintype ι] [Fintype κ] {s : Set (X ι)} {t : Set (X κ)}
  {f : X ι → X κ → ℝ} {g : X ι → ℝ}

def p104_l23 (f : X ι → X κ → ℝ) := (f,flip f)
abbrev Sections := @p104_l23 -- 104:23-28 Fix the first variable or, by transposition, the second.

-- Curried coordinates: sums use the product of the two finite index sets.
def p105_l03 (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ)
    (A : Set ℝ → ℝ) (P : Grid ι) (Q : Grid κ) :=
  ∑ i : Code P, ∑ j : Code Q, A (uncurry f '' (Block s P i ×ˢ Block t Q j)) *
    volume.real (Block t Q j) * volume.real (Block s P i)
abbrev ProductSum := @p105_l03 -- 105:3-47 A grid split into two groups of axes gives the double sum over product cells.

theorem p105_l23 (s : Set (X ι)) (t : Set (X κ)) (ht : MeasurableSet t) :
    volume.real (s ×ˢ t) = volume.real s * volume.real t := by
  simp [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul]
abbrev ProductCellVolume := @p105_l23 -- 105:23-27 Volumes of the two factor cells multiply.

def Joint (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ) (v : ℝ) :=
  IsCompact s ∧ IsCompact t ∧ Limited (s ×ˢ t) (uncurry f) ∧
  ∀ ε : ℝ, 0 < ε → ∃ P Q,
    v - ε < ProductSum s t f sInf P Q ∧ ProductSum s t f sSup P Q < v + ε

lemma sectionBounds (hs : IsCompact t) (h : Limited (s ×ˢ t) (uncurry f))
    (k : ∀ x ∈ s, lower t (f x) ≤ g x ∧ g x ≤ upper t (f x)) : Limited s g := by
  obtain ⟨C,c,b⟩ := h
  apply boundedRange (m := -C * volume.real t) (M := C * volume.real t)
  intro x hx
  obtain ⟨l,_,r⟩ := proposition_10_1_6 (f := f x) hs (m := -C) (M := C)
    (fun y hy => abs_le.mp (b (x,y) ⟨hx,hy⟩))
  exact ⟨l.trans (k x hx).1,(k x hx).2.trans r⟩

lemma sliceBd (h : Limited (s ×ˢ t) (uncurry f)) {x} (hx : x ∈ s) : Limited t (f x) := by
  obtain ⟨C,c,b⟩ := h; exact ⟨C,c,fun y hy => b (x,y) ⟨hx,hy⟩⟩

theorem p105_l56 (ht : IsCompact t) (h : Limited (s ×ˢ t) (uncurry f))
    (k : ∀ x ∈ s, lower t (f x) ≤ g x ∧ g x ≤ upper t (f x)) (P : Grid ι) (Q : Grid κ) :
    ProductSum s t f sInf P Q ≤ L s g P ∧ U s g P ≤ ProductSum s t f sSup P Q := by
  have u (i : Code P) (x) (hx : x ∈ Block s P i) (j : Code Q)
      (z : (Block t Q j).Nonempty) :
      sInf (uncurry f '' (Block s P i ×ˢ Block t Q j)) ≤ sInf (f x '' Block t Q j) ∧
      sSup (f x '' Block t Q j) ≤ sSup (uncurry f '' (Block s P i ×ˢ Block t Q j)) := by
    obtain ⟨C,_,b⟩ := h
    have sub : f x '' Block t Q j ⊆ uncurry f '' (Block s P i ×ˢ Block t Q j) := by
      rintro _ ⟨y,hy,rfl⟩; exact ⟨(x,y),⟨hx,hy⟩,rfl⟩
    exact ⟨csInf_le_csInf ⟨-C,by rintro _ ⟨p,hp,rfl⟩; exact (abs_le.mp
      (b _ ⟨hp.1.1,hp.2.1⟩)).1⟩ (z.image _) sub,
      csSup_le_csSup ⟨C,by rintro _ ⟨p,hp,rfl⟩; exact (abs_le.mp
      (b _ ⟨hp.1.1,hp.2.1⟩)).2⟩ (z.image _) sub⟩
  constructor
  · apply Finset.sum_le_sum; intro i _
    rw [← Finset.sum_mul]
    rcases (Block s P i).eq_empty_or_nonempty with z|z
    · simp [z]
    apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
    apply le_csInf (z.image _)
    rintro _ ⟨x,hx,rfl⟩
    apply le_trans _ (((bracket ht (sliceBd h hx.1) Q).1).trans (k x hx.1).1)
    apply Finset.sum_le_sum; intro j _
    rcases (Block t Q j).eq_empty_or_nonempty with w|w
    · simp [w]
    exact mul_le_mul_of_nonneg_right (u i x hx j w).1 measureReal_nonneg
  apply Finset.sum_le_sum; intro i _
  rw [← Finset.sum_mul]
  rcases (Block s P i).eq_empty_or_nonempty with z|z
  · simp [z]
  apply mul_le_mul_of_nonneg_right _ measureReal_nonneg
  apply csSup_le (z.image _)
  rintro _ ⟨x,hx,rfl⟩
  apply le_trans ((k x hx.1).2.trans (bracket ht (sliceBd h hx.1) Q).2.2)
  apply Finset.sum_le_sum; intro j _
  rcases (Block t Q j).eq_empty_or_nonempty with w|w
  · simp [w]
  exact mul_le_mul_of_nonneg_right (u i x hx j w).2 measureReal_nonneg
abbrev SectionSumBounds := @p105_l56 -- 105:48-106:13 Any choice between the two inner Darboux integrals has its outer sums squeezed by the product sums.

theorem exercise_10_2_2 (ht : IsCompact t) (h : Limited (s ×ˢ t) (uncurry f))
    (P : Grid ι) (Q : Grid κ) :
    U s (fun x => upper t (f x)) P ≤ ProductSum s t f sSup P Q :=
  (p105_l56 ht h (fun _ hx => ⟨(bracket ht (sliceBd h hx) Q).2.1,le_rfl⟩) P Q).2
abbrev UpperSliceBound := @exercise_10_2_2 -- 107:10-12 The product upper sum dominates the outer upper sum for upper sections.

variable {v : ℝ}
lemma iterate (r : Joint s t f v)
    (k : ∀ x ∈ s, lower t (f x) ≤ g x ∧ g x ≤ upper t (f x)) :
    Riemann s g ∧ RInt s g = v := by
  obtain ⟨hs,ht,b,a⟩ := r
  have bd := sectionBounds ht b k
  have l : lower s g ≥ v := by
    by_contra! h
    obtain ⟨P,Q,d,_⟩ := a _ (sub_pos.mpr h)
    linarith [(p105_l56 ht b k P Q).1,(bracket hs bd P).1]
  have u : upper s g ≤ v := by
    by_contra! h
    obtain ⟨P,Q,_,d⟩ := a _ (sub_pos.mpr h)
    linarith [(p105_l56 ht b k P Q).2,(bracket hs bd P).2.2]
  have j := (bracket hs bd ∅).2.1
  exact ⟨⟨hs,bd,j.antisymm (u.trans l)⟩,(j.trans u).antisymm l⟩

theorem theorem_10_2_2 (r : Joint s t f v) :
    (Riemann s (fun x => lower t (f x)) ∧ RInt s (fun x => lower t (f x)) = v) ∧
    (Riemann s (fun x => upper t (f x)) ∧ RInt s (fun x => upper t (f x)) = v) :=
  ⟨iterate r fun _ hx => ⟨le_rfl,(bracket r.2.1 (sliceBd r.2.2.1 hx) ∅).2.1⟩,
    iterate r fun _ hx => ⟨(bracket r.2.1 (sliceBd r.2.2.1 hx) ∅).2.1,le_rfl⟩⟩
abbrev FubiniSecondFirst := @theorem_10_2_2 -- 104:29-106:13 Both outer Riemann integrals exist and equal the joint value even for bad inner sections.

theorem p104_l69 (r : Joint s t f v) (k : ∀ x ∈ s, Riemann t (f x)) :
    Riemann s (fun x => RInt t (f x)) ∧ RInt s (fun x => RInt t (f x)) = v :=
  iterate r fun x hx => ⟨le_rfl,(k x hx).2.2.le⟩
abbrev IntegrableSections := @p104_l69 -- 104:69-78 With all vertical sections integrable the inner integral is ordinary.

lemma swapSum (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ)
    (A : Set ℝ → ℝ) (P : Grid ι) (Q : Grid κ) :
    ProductSum t s (flip f) A Q P = ProductSum s t f A P Q := by
  unfold ProductSum p105_l03
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have e : uncurry (flip f) '' (Block t Q j ×ˢ Block s P i) =
      uncurry f '' (Block s P i ×ˢ Block t Q j) := by
    ext; constructor <;> rintro ⟨⟨x,y⟩,⟨a,b⟩,rfl⟩ <;> exact ⟨(y,x),⟨b,a⟩,rfl⟩
  rw [e]; ring
lemma transpose (r : Joint s t f v) : Joint t s (flip f) v := by
  obtain ⟨hs,ht,⟨C,c,b⟩,k⟩ := r
  refine ⟨ht,hs,⟨C,c,fun z hz => b (z.2,z.1) ⟨hz.2,hz.1⟩⟩,fun e he => ?_⟩
  obtain ⟨P,Q,u⟩ := k e he
  exact ⟨Q,P,by simpa only [swapSum] using u⟩

theorem theorem_10_2_3 (r : Joint s t f v) :
    (Riemann t (fun y => lower s (fun x => f x y)) ∧
      RInt t (fun y => lower s (fun x => f x y)) = v) ∧
    (Riemann t (fun y => upper s (fun x => f x y)) ∧
      RInt t (fun y => upper s (fun x => f x y)) = v) :=
  theorem_10_2_2 (transpose r)
abbrev FubiniFirstFirst := @theorem_10_2_3 -- 106:16-54 The transposed product gives the two horizontal-section formulas.
abbrev exercise_10_2_3 := @theorem_10_2_3
abbrev ProveReverseFubini := @exercise_10_2_3 -- 107:13-14 Swap the finite sums and apply version A.

theorem p106_l55 (r : Joint s t f v) (a : ∀ x ∈ s, Riemann t (f x))
    (b : ∀ y ∈ t, Riemann s (fun x => f x y)) :
    RInt s (fun x => RInt t (f x)) = v ∧
    RInt t (fun y => RInt s (fun x => f x y)) = v :=
  ⟨(p104_l69 r a).2,(p104_l69 (transpose r) b).2⟩
abbrev InterchangeSections := @p106_l55 -- 106:55-69 Both orders give the same answer for integrable sections.

theorem exercise_10_2_4 [Nonempty ι] (r : Joint s t f v)
    (h : ∀ y ∈ t, (s ∩ support (fun x => f x y)).Finite) : v = 0 := by
  have k (y) (hy : y ∈ t) : Riemann s (fun x => f x y) ∧ RInt s (fun x => f x y) = 0 :=
    exercise_10_4_3 r.1 (sliceBd (transpose r).2.2.1 hy) (h y hy).isClosed
      ((h y hy).countable.measure_zero _) fun x hx => notMem_support.mp fun w => hx.2 ⟨hx.1,w⟩
  obtain ⟨p,d⟩ := p104_l69 (transpose r) fun y hy => (k y hy).1
  rw [← d, bridge p]
  exact (setIntegral_congr_fun r.2.1.measurableSet (f := fun y => RInt s (flip f y))
    (g := fun _ => 0) (fun y hy => (k y hy).2)).trans (integral_zero _ _)
abbrev FiniteSections := @exercise_10_2_4 -- 107:15-19 Finite support on each horizontal section forces zero joint integral.

end Lebl.BasicAnalysis2.Chapter10
