import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! Partitions of boxes by coordinate cuts, with their lower and upper sums.

A grid is a finite set of cuts. Each cut splits a set into two closed halves, and a block keeps one
half of every cut. Off the null set of walls a point lies in exactly one block, so a Darboux sum is
the integral of a step function. All the order facts about the sums are integrated from pointwise
comparisons of those step functions. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07.Boxes
open MeasureTheory Set Filter
open scoped Topology ENNReal Classical

abbrev X (ι : Type) := ι → ℝ
variable {ι : Type} {s t : Set (X ι)} {f g : X ι → ℝ} {x y a b : X ι} {m M : ℝ}

def ClosedRectangle (s : Set (X ι)) := ∃ a b, a ≤ b ∧ s = Icc a b
def OpenBox (a b : X ι) := pi univ fun i => Ioo (a i) (b i)
def BoxVolume [Fintype ι] (a b : X ι) := ∏ i, (b i-a i)

theorem volumes [Fintype ι] (h : a ≤ b) :
    volume.real (Icc a b) = BoxVolume a b ∧ volume.real (OpenBox a b) = BoxVolume a b :=
  ⟨Real.volume_Icc_pi_toReal h,Real.volume_pi_Ioo_toReal h⟩

/-! ### Cuts and blocks -/

abbrev Grid (ι : Type) := Finset (ι × ℝ)
abbrev Code (P : Grid ι) := ↥P → Bool
def left (x : X ι) (w : ι × ℝ) := decide (x w.1 ≤ w.2)
def code (P : Grid ι) (x : X ι) : Code P := fun w => left x w
def half (w : ι × ℝ) (d : Bool) (y : X ι) : Prop := if d then y w.1 ≤ w.2 else w.2 ≤ y w.1
def Block (s : Set (X ι)) (P : Grid ι) (d : Code P) := {y ∈ s | ∀ w : ↥P, half w (d w) y}
def cell (s : Set (X ι)) (P : Grid ι) (x : X ι) := Block s P (code P x)

variable {P Q : Grid ι}

theorem halfLeft (x : X ι) (w : ι × ℝ) : half w (left x w) x := by
  by_cases h : x w.1 ≤ w.2
  · simp [half,left,h]
  · simpa [half,left,h] using (not_le.mp h).le

theorem halfUnique {w : ι × ℝ} {d : Bool} (h : x w.1 ≠ w.2) (k : half w d x) : d = left x w := by
  cases d
  · have : w.2 ≤ x w.1 := by simpa [half] using k
    simp [left,this.lt_of_ne' h]
  · have : x w.1 ≤ w.2 := by simpa [half] using k
    simp [left,this]

theorem halfClosed (w : ι × ℝ) (d : Bool) : IsClosed {y : X ι | half w d y} := by
  cases d
  · simpa [half] using isClosed_le continuous_const (continuous_apply w.1)
  · simpa [half] using isClosed_le (continuous_apply w.1) continuous_const

theorem inCell (P : Grid ι) (h : x ∈ s) : x ∈ cell s P x := ⟨h,fun w => halfLeft x w⟩

theorem subCell (h : P ⊆ Q) : cell s Q x ⊆ cell s P x := fun _ k => ⟨k.1,fun w => k.2 ⟨w.1,h w.2⟩⟩

theorem blockSub {d : Code P} : Block s P d ⊆ s := fun _ h => h.1

theorem blockEq (s : Set (X ι)) (P : Grid ι) (d : Code P) :
    Block s P d = s ∩ ⋂ w : ↥P, {y | half w (d w) y} := by
  ext y; simp [Block]

theorem blockClosed (hs : IsClosed s) (P : Grid ι) (d : Code P) : IsClosed (Block s P d) := by
  rw [blockEq]; exact hs.inter (isClosed_iInter fun w => halfClosed _ _)

private theorem boxHalf (u v : X ι) (w : ι × ℝ) (d : Bool) :
    ∃ u' v' : X ι, Icc u v ∩ {y | half w d y} = Icc u' v' := by
  cases d
  · refine ⟨fun j => if j = w.1 then max (u j) w.2 else u j,v,?_⟩
    ext y
    simp only [half,mem_inter_iff,mem_Icc,Pi.le_def,mem_setOf_eq,Bool.false_eq_true,if_false]
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      refine ⟨fun j => ?_,q⟩
      split_ifs with e
      · subst e; exact max_le (p _) r
      · exact p j
    · rintro ⟨p,q⟩
      refine ⟨⟨fun j => ?_,q⟩,?_⟩
      · have := p j
        split_ifs at this with e
        · exact (le_max_left _ _).trans this
        · exact this
      · have := p w.1
        rw [if_pos rfl] at this
        exact (le_max_right _ _).trans this
  · refine ⟨u,fun j => if j = w.1 then min (v j) w.2 else v j,?_⟩
    ext y
    simp only [half,mem_inter_iff,mem_Icc,Pi.le_def,mem_setOf_eq,if_true]
    constructor
    · rintro ⟨⟨p,q⟩,r⟩
      refine ⟨p,fun j => ?_⟩
      split_ifs with e
      · subst e; exact le_min (q _) r
      · exact q j
    · rintro ⟨p,q⟩
      refine ⟨⟨p,fun j => ?_⟩,?_⟩
      · have := q j
        split_ifs at this with e
        · exact this.trans (min_le_left _ _)
        · exact this
      · have := q w.1
        rw [if_pos rfl] at this
        exact this.trans (min_le_right _ _)

theorem blockBox [Fintype ι] (a b : X ι) (P : Grid ι) (d : Code P) :
    ∃ u v, Block (Icc a b) P d = Icc u v ∧
      (u ≤ v → volume.real (Block (Icc a b) P d) = BoxVolume u v) := by
  have H (F : Finset ↥P) : ∃ u v, Icc a b ∩ ⋂ w ∈ F, {y | half w (d w) y} = Icc u v := by
    induction F using Finset.induction_on with
    | empty => exact ⟨a,b,by simp⟩
    | insert w F _ i =>
      obtain ⟨u,v,e⟩ := i
      obtain ⟨p,q,r⟩ := boxHalf u v w (d w)
      refine ⟨p,q,?_⟩
      rw [← r,← e,Finset.set_biInter_insert]
      ext y; simp only [mem_inter_iff]; tauto
  obtain ⟨u,v,e⟩ := H Finset.univ
  have E : Block (Icc a b) P d = Icc u v := by rw [blockEq,← e]; simp
  exact ⟨u,v,E,fun h => by rw [E,(volumes h).1]⟩

/-! ### Walls -/
variable [Fintype ι]

theorem walls (P : Grid ι) : ∀ᵐ x : X ι, ∀ w : ↥P, x w.val.1 ≠ w.val.2 :=
  ae_all_iff.mpr fun w => Measure.ae_eval_ne (α := fun _ : ι => ℝ) (fun _ => volume) w.1.1 w.1.2

theorem offWalls (P : Grid ι) : ∀ᵐ x : X ι, ∀ᶠ y in 𝓝 x, code P y = code P x := by
  filter_upwards [walls P] with x h
  have A (w : ↥P) : ∀ᶠ y in 𝓝 x, left y w = left x w := by
    have c : Tendsto (fun y : X ι => y w.1.1) (𝓝 x) (𝓝 (x w.1.1)) := (continuous_apply _).continuousAt
    rcases (h w).lt_or_gt with k|k
    · filter_upwards [c.eventually (gt_mem_nhds k)] with y i
      simp [left,i.le,k.le]
    · filter_upwards [c.eventually (lt_mem_nhds k)] with y i
      simp [left,i.not_ge,k.not_ge]
  filter_upwards [eventually_all.mpr A] with y i
  exact funext i

omit [Fintype ι] in
theorem memBlock {d : Code P} (h : ∀ w : ↥P, x w.val.1 ≠ w.val.2) (i : x ∈ s) :
    x ∈ Block s P d ↔ d = code P x :=
  ⟨fun k => funext fun w => halfUnique (h w) (k.2 w),fun e => e ▸ inCell P i⟩

/-! ### Sums as integrals of step functions -/

def DarbouxSum (s : Set (X ι)) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) :=
  ∑ d : Code P, A (f '' Block s P d)*volume.real (Block s P d)
def step (s : Set (X ι)) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) (x : X ι) :=
  A (f '' cell s P x)
abbrev L (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) := DarbouxSum s P f sInf
abbrev U (s : Set (X ι)) (f : X ι → ℝ) (P : Grid ι) := DarbouxSum s P f sSup

theorem sumStep (hs : IsCompact s) (P : Grid ι) (f : X ι → ℝ) (A : Set ℝ → ℝ) :
    IntegrableOn (step s P f A) s ∧ (∫ x in s, step s P f A x) = DarbouxSum s P f A := by
  let J (d : Code P) := (Block s P d).indicator fun _ => A (f '' Block s P d)
  have B (d) := (blockClosed hs.isClosed P d).measurableSet
  have E : (fun x => ∑ d, J d x) =ᵐ[volume.restrict s] step s P f A :=
    (ae_restrict_iff' hs.measurableSet).mpr ((walls P).mono fun x h i => by
      dsimp only
      rw [Finset.sum_eq_single (code P x)]
      · exact indicator_of_mem (inCell P i) _
      · exact fun d _ k => indicator_of_notMem (fun q => k ((memBlock h i).mp q)) _
      · exact fun k => (k (Finset.mem_univ _)).elim)
  have I (d) : Integrable (J d) (volume.restrict s) :=
    (integrableOn_const hs.measure_lt_top.ne).indicator (B d)
  refine ⟨(integrable_finsetSum _ fun d _ => I d).congr E,?_⟩
  rw [← integral_congr_ae E,integral_finsetSum _ fun d _ => I d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [setIntegral_indicator (B d),inter_eq_right.mpr blockSub,setIntegral_const,smul_eq_mul,mul_comm]

theorem sumMono (hs : IsCompact s) {A B : Set ℝ → ℝ} (h : ∀ x ∈ s, step s P f A x ≤ step s Q g B x) :
    DarbouxSum s P f A ≤ DarbouxSum s Q g B := by
  rw [← (sumStep hs P f A).2,← (sumStep hs Q g B).2]
  exact setIntegral_mono_on (sumStep hs P f A).1 (sumStep hs Q g B).1 hs.measurableSet h

theorem blocksCover (hs : IsCompact s) (P : Grid ι) :
    (⋃ d, Block s P d) = s ∧ ∑ d, volume.real (Block s P d) = volume.real s := by
  constructor
  · exact subset_antisymm (iUnion_subset fun _ => blockSub) fun x h => mem_iUnion.mpr ⟨_,inCell P h⟩
  · have := (sumStep hs P (fun _ => 0) fun _ => 1).2
    simpa [step,DarbouxSum] using this.symm

/-! ### Bounded functions -/

def Limited {α : Type} (s : Set α) (f : α → ℝ) := ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ s, |f x| ≤ M

theorem Limited.mono {α : Type} {s t : Set α} {f : α → ℝ} (h : Limited s f) (k : t ⊆ s) :
    Limited t f := by
  obtain ⟨M,p,q⟩ := h; exact ⟨M,p,fun x i => q x (k i)⟩

theorem boundedRange {α : Type} {s : Set α} {f : α → ℝ} (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) :
    Limited s f :=
  ⟨max |m| |M|,(abs_nonneg m).trans (le_max_left _ _),fun x i =>
    abs_le_max_abs_abs (h x i).1 (h x i).2⟩

theorem Limited.between {α : Type} {s : Set α} {f : α → ℝ} (h : Limited s f) :
    ∃ m M : ℝ, ∀ x ∈ s, m ≤ f x ∧ f x ≤ M := by
  obtain ⟨M,_,q⟩ := h; exact ⟨-M,M,fun x i => abs_le.mp (q x i)⟩

theorem bounds {α : Type} {s t : Set α} {f : α → ℝ} (h : Limited s f) (k : t ⊆ s) :
    BddBelow (f '' t) ∧ BddAbove (f '' t) := by
  obtain ⟨m,M,w⟩ := h.between
  exact ⟨⟨m,forall_mem_image.mpr fun x i => (w x (k i)).1⟩,⟨M,forall_mem_image.mpr fun x i => (w x (k i)).2⟩⟩

omit [Fintype ι] in
theorem stepBounds (hs : x ∈ s) (P : Grid ι) (h : ∀ y ∈ cell s P x, m ≤ f y ∧ f y ≤ M)
    {A : Set ℝ → ℝ} (k : A = sInf ∨ A = sSup) : m ≤ step s P f A x ∧ step s P f A x ≤ M := by
  have z := mem_image_of_mem f (inCell P hs)
  have l : m ∈ lowerBounds (f '' cell s P x) := forall_mem_image.mpr fun y i => (h y i).1
  have u : M ∈ upperBounds (f '' cell s P x) := forall_mem_image.mpr fun y i => (h y i).2
  rcases k with rfl|rfl
  · exact ⟨le_csInf ⟨_,z⟩ l,(csInf_le ⟨_,l⟩ z).trans (u z)⟩
  · exact ⟨(l z).trans (le_csSup ⟨_,u⟩ z),csSup_le ⟨_,z⟩ u⟩

omit [Fintype ι] in
/-- Values on the cell of `x` stay between the two steps there. -/
theorem stepHolds (h : Limited s f) (k : y ∈ cell s P x) :
    step s P f sInf x ≤ f y ∧ f y ≤ step s P f sSup x :=
  ⟨csInf_le (bounds h blockSub).1 (mem_image_of_mem f k),
    le_csSup (bounds h blockSub).2 (mem_image_of_mem f k)⟩

theorem gridBounds (hs : IsCompact s) (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) (P : Grid ι) :
    m*volume.real s ≤ L s f P ∧ L s f P ≤ U s f P ∧ U s f P ≤ M*volume.real s := by
  have C (c : ℝ) : ∫ _ in s, c = c*volume.real s := by rw [setIntegral_const,smul_eq_mul,mul_comm]
  have K (c : ℝ) : IntegrableOn (fun _ => c) s volume := integrableOn_const hs.measure_lt_top.ne
  refine ⟨?_,sumMono hs fun x i => (stepHolds (boundedRange h) (inCell P i)).1.trans
    (stepHolds (boundedRange h) (inCell P i)).2,?_⟩
  · rw [← C,L,← (sumStep hs P f _).2]
    exact setIntegral_mono_on (K m) (sumStep hs P f _).1 hs.measurableSet fun x i =>
      (stepBounds i P (fun y j => h y j.1) (.inl rfl)).1
  · rw [← C,U,← (sumStep hs P f _).2]
    exact setIntegral_mono_on (sumStep hs P f _).1 (K M) hs.measurableSet fun x i =>
      (stepBounds i P (fun y j => h y j.1) (.inr rfl)).2

/-! ### Lower and upper integrals -/

def DarbouxPair (s : Set (X ι)) (f : X ι → ℝ) := (sSup (range (L s f)),sInf (range (U s f)))
abbrev lower (s : Set (X ι)) (f : X ι → ℝ) := (DarbouxPair s f).1
abbrev upper (s : Set (X ι)) (f : X ι → ℝ) := (DarbouxPair s f).2
def Refines (P Q : Grid ι) := P ⊆ Q

theorem refineOrder (hs : IsCompact s) (h : Limited s f) (k : Refines P Q) :
    L s f P ≤ L s f Q ∧ U s f Q ≤ U s f P :=
  ⟨sumMono hs fun _ i => csInf_le_csInf (bounds h blockSub).1 ⟨_,mem_image_of_mem f (inCell Q i)⟩
      (image_mono (subCell k)),
    sumMono hs fun _ i => csSup_le_csSup (bounds h blockSub).2 ⟨_,mem_image_of_mem f (inCell Q i)⟩
      (image_mono (subCell k))⟩

theorem crossOrder (hs : IsCompact s) (h : Limited s f) (P Q : Grid ι) : L s f P ≤ U s f Q := by
  obtain ⟨m,M,w⟩ := h.between
  exact (refineOrder hs h (Finset.subset_union_left (s₂ := Q))).1.trans
    ((gridBounds hs w _).2.1.trans (refineOrder hs h (Finset.subset_union_right (s₁ := P))).2)

theorem restrictGap (c : IsCompact s) (b : Limited s f) (d : IsCompact t) (k : t ⊆ s) (P : Grid ι) :
    U t f P-L t f P ≤ U s f P-L s f P := by
  have D {r : Set (X ι)} (hr : IsCompact r) :
      U r f P-L r f P = ∫ x in r, (step r P f sSup x-step r P f sInf x) := by
    rw [U,L,← (sumStep hr P f _).2,← (sumStep hr P f _).2,
      integral_sub (sumStep hr P f _).1 (sumStep hr P f _).1]
  have I {r : Set (X ι)} (hr : IsCompact r) :=
    Integrable.sub (sumStep hr P f sSup).1 (sumStep hr P f sInf).1
  have S : ∀ x, cell t P x ⊆ cell s P x := fun _ _ i => ⟨k i.1,i.2⟩
  rw [D c,D d]
  refine (setIntegral_mono_on (I d) ((I c).mono_measure (Measure.restrict_mono k le_rfl)) d.measurableSet
    fun x i => ?_).trans (setIntegral_mono_set (I c) ?_ (.of_forall k))
  · have n : (f '' cell t P x).Nonempty := ⟨_,mem_image_of_mem f (inCell P i)⟩
    exact sub_le_sub (csSup_le_csSup (bounds b blockSub).2 n (image_mono (S x)))
      (csInf_le_csInf (bounds b blockSub).1 n (image_mono (S x)))
  · refine (ae_restrict_iff' c.measurableSet).mpr (.of_forall fun x i => sub_nonneg.mpr ?_)
    exact (stepHolds b (inCell P i)).1.trans (stepHolds b (inCell P i)).2

theorem bracket (hs : IsCompact s) (h : Limited s f) (P : Grid ι) :
    L s f P ≤ lower s f ∧ lower s f ≤ upper s f ∧ upper s f ≤ U s f P :=
  ⟨le_csSup ⟨U s f P,forall_mem_range.mpr fun Q => crossOrder hs h Q P⟩ (mem_range_self P),
    csSup_le (range_nonempty _) (forall_mem_range.mpr fun Q =>
      le_csInf (range_nonempty _) (forall_mem_range.mpr (crossOrder hs h Q))),
    csInf_le ⟨L s f P,forall_mem_range.mpr (crossOrder hs h P)⟩ (mem_range_self P)⟩

theorem darbouxBounds (hs : IsCompact s) (h : ∀ x ∈ s, m ≤ f x ∧ f x ≤ M) :
    m*volume.real s ≤ lower s f ∧ lower s f ≤ upper s f ∧ upper s f ≤ M*volume.real s := by
  have A := gridBounds hs h ∅
  have B := bracket hs (boundedRange h) ∅
  exact ⟨A.1.trans B.1,B.2.1,B.2.2.trans A.2.2⟩

def Riemann (s : Set (X ι)) (f : X ι → ℝ) := IsCompact s ∧ Limited s f ∧ lower s f = upper s f
abbrev RInt (s : Set (X ι)) (f : X ι → ℝ) := lower s f

theorem constantBox (hs : IsCompact s) (c : ℝ) :
    Riemann s (fun _ => c) ∧ RInt s (fun _ => c) = c*volume.real s := by
  have B : ∀ x ∈ s, c ≤ (fun _ : X ι => c) x ∧ (fun _ : X ι => c) x ≤ c := fun _ _ => ⟨le_rfl,le_rfl⟩
  have A := darbouxBounds hs B
  have e := le_antisymm (A.2.1.trans A.2.2) A.1
  exact ⟨⟨hs,boundedRange B,le_antisymm A.2.1 (A.2.2.trans A.1)⟩,e⟩

theorem smallGap (hs : IsCompact s) (h : Limited s f) :
    Riemann s f ↔ ∀ ε : ℝ, 0 < ε → ∃ P, U s f P-L s f P < ε := by
  constructor
  · rintro ⟨_,_,e⟩ ε k
    obtain ⟨_,⟨P,rfl⟩,p⟩ := exists_lt_of_lt_csSup (range_nonempty (L s f))
      (show lower s f-ε/2 < lower s f by linarith)
    obtain ⟨_,⟨Q,rfl⟩,q⟩ := exists_lt_of_csInf_lt (range_nonempty (U s f))
      (show upper s f < upper s f+ε/2 by linarith)
    refine ⟨P ∪ Q,?_⟩
    have A := (refineOrder hs h (Finset.subset_union_left (s₁ := P) (s₂ := Q))).1
    have B := (refineOrder hs h (Finset.subset_union_right (s₁ := P) (s₂ := Q))).2
    linarith
  · refine fun w => ⟨hs,h,le_antisymm (bracket hs h ∅).2.1 (le_of_forall_pos_lt_add fun ε k => ?_)⟩
    obtain ⟨P,p⟩ := w ε k
    have := bracket hs h P
    linarith

end Trench.IntroductionToRealAnalysis.Chapter07.Boxes
