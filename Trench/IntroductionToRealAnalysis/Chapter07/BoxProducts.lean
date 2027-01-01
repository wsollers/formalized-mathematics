import Trench.IntroductionToRealAnalysis.Chapter03.ImproperCore
import Trench.IntroductionToRealAnalysis.Chapter07.BoxRegions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Grids on products, iterated integrals, and the one-dimensional case.

A grid on a product splits into the cuts of each factor, and its blocks are products of blocks. The
double sum therefore brackets the sums of any function caught between the lower and upper integrals
of the sections, which gives the iterated integral theorem from finite sums alone. -/

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07.Boxes
open MeasureTheory Set Filter Function
open Chapter03.Darboux (RI area Bd Good riemannIff)
open scoped Topology Classical

variable {ι κ : Type} {s : Set (X ι)} {t : Set (X κ)}

abbrev axes (ι κ : Type) := MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ κ => ℝ)
abbrev crossBox (s : Set (X ι)) (t : Set (X κ)) := axes ι κ ⁻¹' (s ×ˢ t)
abbrev tensor (f : X ι → ℝ) (g : X κ → ℝ) (x : X (ι ⊕ κ)) :=
  f (fun i => x (.inl i))*g (fun j => x (.inr j))
abbrev flatten (f : X ι → X κ → ℝ) := uncurry f ∘ axes ι κ

/-! ### Splitting a grid -/

def lCut (w : ι × ℝ) : (ι ⊕ κ) × ℝ := (.inl w.1,w.2)
def rCut (w : κ × ℝ) : (ι ⊕ κ) × ℝ := (.inr w.1,w.2)
def lg (P : Grid (ι ⊕ κ)) : Grid ι := P.preimage lCut (by
  rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h; simpa [lCut] using h)
def rg (P : Grid (ι ⊕ κ)) : Grid κ := P.preimage rCut (by
  rintro ⟨i,x⟩ _ ⟨j,y⟩ _ h; simpa [rCut] using h)

theorem combineGrids (P : Grid ι) (Q : Grid κ) : ∃ R : Grid (ι ⊕ κ), lg R = P ∧ rg R = Q := by
  refine ⟨P.image lCut ∪ Q.image rCut,?_,?_⟩ <;> ext ⟨i,x⟩ <;> simp [lg,rg,lCut,rCut]

def splitCode (P : Grid (ι ⊕ κ)) : Code P ≃ Code (lg P) × Code (rg P) where
  toFun d := (fun w => d ⟨lCut w,Finset.mem_preimage.mp w.property⟩,
    fun w => d ⟨rCut w,Finset.mem_preimage.mp w.property⟩)
  invFun p := fun w => match w with
    | ⟨(.inl i,x),h⟩ => p.1 ⟨(i,x),Finset.mem_preimage.mpr h⟩
    | ⟨(.inr j,x),h⟩ => p.2 ⟨(j,x),Finset.mem_preimage.mpr h⟩
  left_inv d := by funext w; rcases w with ⟨⟨_|_,_⟩,_⟩ <;> rfl
  right_inv p := by ext w <;> rfl

theorem splitBlock (s : Set (X ι)) (t : Set (X κ)) (P : Grid (ι ⊕ κ)) (d : Code P) :
    Block (crossBox s t) P d = axes ι κ ⁻¹'
      (Block s (lg P) (splitCode P d).1 ×ˢ Block t (rg P) (splitCode P d).2) := by
  ext x
  constructor
  · rintro ⟨⟨p,q⟩,h⟩
    exact ⟨⟨p,fun w => h ⟨lCut w,Finset.mem_preimage.mp w.2⟩⟩,
      ⟨q,fun w => h ⟨rCut w,Finset.mem_preimage.mp w.2⟩⟩⟩
  · rintro ⟨⟨p,h⟩,⟨q,k⟩⟩
    refine ⟨⟨p,q⟩,?_⟩
    rintro ⟨⟨i|j,c⟩,w⟩
    · exact h ⟨(i,c),Finset.mem_preimage.mpr w⟩
    · exact k ⟨(j,c),Finset.mem_preimage.mpr w⟩

variable [Fintype ι] [Fintype κ] {f : X ι → X κ → ℝ} {g : X ι → ℝ} {v : ℝ}

theorem productVolume (s : Set (X ι)) (t : Set (X κ)) :
    volume.real (s ×ˢ t) = volume.real s*volume.real t := measureReal_prod_prod s t

def ProductSum (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ) (A : Set ℝ → ℝ)
    (P : Grid ι) (Q : Grid κ) :=
  ∑ i : Code P, ∑ j : Code Q, A (uncurry f '' (Block s P i ×ˢ Block t Q j))*
    volume.real (Block t Q j)*volume.real (Block s P i)

theorem axesPreserve : MeasurePreserving (axes ι κ) volume (volume.prod volume) :=
  volume_measurePreserving_sumPiEquivProdPi fun _ => ℝ

theorem splitSum (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ) (A : Set ℝ → ℝ)
    (P : Grid (ι ⊕ κ)) :
    DarbouxSum (crossBox s t) P (flatten f) A = ProductSum s t f A (lg P) (rg P) := by
  rw [ProductSum,← Fintype.sum_prod_type',← Equiv.sum_comp (splitCode P),DarbouxSum]
  refine Finset.sum_congr (by ext; simp) fun d _ => ?_
  have V (B : Set (X ι)) (C : Set (X κ)) :
      volume.real (axes ι κ ⁻¹' (B ×ˢ C)) = volume.real B*volume.real C := by
    rw [measureReal_def,MeasurePreserving.measure_preimage_equiv axesPreserve,← measureReal_def]
    exact measureReal_prod_prod B C
  have W (B : Set (X ι × X κ)) : flatten f '' (axes ι κ ⁻¹' B) = uncurry f '' B := by
    rw [flatten,image_comp,image_preimage_eq _ (axes ι κ).surjective]
  rw [splitBlock,V,W]
  ring

omit [Fintype ι] [Fintype κ] in
theorem crossCompact (hs : IsCompact s) (ht : IsCompact t) : IsCompact (crossBox s t) := by
  have c : Continuous fun p : X ι × X κ => (Sum.elim p.1 p.2 : X (ι ⊕ κ)) := by
    refine continuous_pi ?_
    rintro (i|j)
    · exact (continuous_apply i).comp continuous_fst
    · exact (continuous_apply j).comp continuous_snd
  convert (hs.prod ht).image c using 1
  ext x
  constructor
  · exact fun h => ⟨axes ι κ x,h,by ext (i|j) <;> rfl⟩
  · rintro ⟨p,h,rfl⟩; exact h

/-! ### Iterated integrals from double sums -/

/-- The sections with the first variable fixed, then those with the second fixed. -/
def Sections (f : X ι → X κ → ℝ) := (f,flip f)

def Joint (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ) (v : ℝ) :=
  IsCompact s ∧ IsCompact t ∧ Limited (s ×ˢ t) (uncurry f) ∧
  ∀ ε : ℝ, 0 < ε → ∃ P Q, v-ε < ProductSum s t f sInf P Q ∧ ProductSum s t f sSup P Q < v+ε

theorem pinch {h : X ι → ℝ} (hs : IsCompact s) (b : Limited s h)
    (w : ∀ ε : ℝ, 0 < ε → ∃ P, v-ε < L s h P ∧ U s h P < v+ε) : Riemann s h ∧ RInt s h = v := by
  have A : v ≤ lower s h := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨P,p,_⟩ := w ε e; linarith [(bracket hs b P).1]
  have B : upper s h ≤ v := le_of_forall_pos_le_add fun ε e => by
    obtain ⟨P,_,q⟩ := w ε e; linarith [(bracket hs b P).2.2]
  have C := (bracket hs b ∅).2.1
  exact ⟨⟨hs,b,le_antisymm C (B.trans A)⟩,le_antisymm (C.trans B) A⟩

theorem nearBoth {h : X ι → ℝ} (r : Riemann s h) {ε : ℝ} (e : 0 < ε) :
    ∃ P, RInt s h-ε < L s h P ∧ U s h P < RInt s h+ε := by
  obtain ⟨P,p⟩ := (smallGap r.1 r.2.1).mp r ε e
  have B := bracket r.1 r.2.1 P
  have E := r.2.2
  exact ⟨P,by rw [RInt]; linarith,by rw [RInt]; linarith⟩

theorem jointIff (hs : IsCompact s) (ht : IsCompact t) :
    Joint s t f v ↔ Riemann (crossBox s t) (flatten f) ∧ RInt (crossBox s t) (flatten f) = v := by
  constructor
  · rintro ⟨_,_,⟨M,p,b⟩,w⟩
    refine pinch (crossCompact hs ht) ⟨M,p,fun x h => b _ h⟩ fun ε e => ?_
    obtain ⟨P,Q,h⟩ := w ε e
    obtain ⟨R,rfl,rfl⟩ := combineGrids P Q
    exact ⟨R,by rwa [L,U,splitSum,splitSum]⟩
  · rintro ⟨r,rfl⟩
    refine ⟨hs,ht,?_,fun ε e => ?_⟩
    · obtain ⟨M,p,b⟩ := r.2.1
      refine ⟨M,p,fun z h => ?_⟩
      have := b ((axes ι κ).symm z) (by rw [mem_preimage,MeasurableEquiv.apply_symm_apply]; exact h)
      rwa [flatten,comp_apply,MeasurableEquiv.apply_symm_apply] at this
    · obtain ⟨R,h⟩ := nearBoth r e
      rw [L,U,splitSum,splitSum] at h
      exact ⟨_,_,h⟩

omit [Fintype ι] [Fintype κ] in
theorem sliceBd (h : Limited (s ×ˢ t) (uncurry f)) {x : X ι} (hx : x ∈ s) : Limited t (f x) := by
  obtain ⟨M,p,w⟩ := h; exact ⟨M,p,fun y i => w (x,y) ⟨hx,i⟩⟩

omit [Fintype ι] in
theorem sectionBounds (ht : IsCompact t) (h : Limited (s ×ˢ t) (uncurry f))
    (k : ∀ x ∈ s, lower t (f x) ≤ g x ∧ g x ≤ upper t (f x)) : Limited s g := by
  obtain ⟨m,M,w⟩ := h.between
  refine boundedRange (m := m*volume.real t) (M := M*volume.real t) fun x i => ?_
  have B := darbouxBounds ht (f := f x) fun y j => w (x,y) ⟨i,j⟩
  exact ⟨B.1.trans (k x i).1,(k x i).2.trans B.2.2⟩

theorem betweenSums (ht : IsCompact t) (h : Limited (s ×ˢ t) (uncurry f))
    (k : ∀ x ∈ s, lower t (f x) ≤ g x ∧ g x ≤ upper t (f x)) (P : Grid ι) (Q : Grid κ) :
    ProductSum s t f sInf P Q ≤ L s g P ∧ U s g P ≤ ProductSum s t f sSup P Q := by
  have S {i : Code P} {j : Code Q} : Block s P i ×ˢ Block t Q j ⊆ s ×ˢ t :=
    prod_mono blockSub blockSub
  have I {i : Code P} {x : X ι} (p : x ∈ Block s P i) (j : Code Q) :
      f x '' Block t Q j ⊆ uncurry f '' (Block s P i ×ˢ Block t Q j) := by
    rintro _ ⟨y,q,rfl⟩; exact ⟨(x,y),⟨p,q⟩,rfl⟩
  constructor <;> refine Finset.sum_le_sum fun i _ => ?_ <;> rw [← Finset.sum_mul] <;>
    refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  · rcases (Block s P i).eq_empty_or_nonempty with e|n
    · simp [e]
    · refine le_csInf (n.image g) (forall_mem_image.mpr fun x p => ?_)
      refine le_trans ?_ ((bracket ht (sliceBd h (blockSub p)) Q).1.trans (k x (blockSub p)).1)
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rcases (Block t Q j).eq_empty_or_nonempty with e|m
      · simp [e]
      · exact csInf_le_csInf (bounds h S).1 (m.image _) (I p j)
  · rcases (Block s P i).eq_empty_or_nonempty with e|n
    · simp [e]
    · refine csSup_le (n.image g) (forall_mem_image.mpr fun x p => ?_)
      refine le_trans ((k x (blockSub p)).2.trans (bracket ht (sliceBd h (blockSub p)) Q).2.2) ?_
      refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
      rcases (Block t Q j).eq_empty_or_nonempty with e|m
      · simp [e]
      · exact csSup_le_csSup (bounds h S).2 (m.image _) (I p j)

theorem iterated (r : Joint s t f v) (k : ∀ x ∈ s, Riemann t (f x)) :
    Riemann s (fun x => RInt t (f x)) ∧ RInt s (fun x => RInt t (f x)) = v := by
  obtain ⟨hs,ht,b,w⟩ := r
  have K : ∀ x ∈ s, lower t (f x) ≤ RInt t (f x) ∧ RInt t (f x) ≤ upper t (f x) :=
    fun x h => ⟨le_rfl,(k x h).2.2.le⟩
  refine pinch hs (sectionBounds ht b K) fun ε e => ?_
  obtain ⟨P,Q,p,q⟩ := w ε e
  have B := betweenSums ht b K P Q
  exact ⟨P,p.trans_le B.1,B.2.trans_lt q⟩

theorem swapSum (s : Set (X ι)) (t : Set (X κ)) (f : X ι → X κ → ℝ)
    (A : Set ℝ → ℝ) (P : Grid ι) (Q : Grid κ) :
    ProductSum t s (flip f) A Q P = ProductSum s t f A P Q := by
  rw [ProductSum,ProductSum,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : uncurry (flip f) '' (Block t Q j ×ˢ Block s P i) = uncurry f '' (Block s P i ×ˢ Block t Q j) := by
    rw [← image_swap_prod,← image_comp]; rfl
  rw [e]; ring

theorem transpose (r : Joint s t f v) : Joint t s (flip f) v := by
  obtain ⟨hs,ht,⟨M,p,b⟩,w⟩ := r
  refine ⟨ht,hs,⟨M,p,fun z h => b z.swap h.symm⟩,fun ε e => ?_⟩
  obtain ⟨P,Q,h⟩ := w ε e
  exact ⟨Q,P,by rwa [swapSum,swapSum]⟩

theorem bothOrders (r : Joint s t f v) (a : ∀ x ∈ s, Riemann t (f x))
    (b : ∀ y ∈ t, Riemann s (fun x => f x y)) :
    RInt s (fun x => RInt t (f x)) = v ∧ RInt t (fun y => RInt s (fun x => f x y)) = v :=
  ⟨(iterated r a).2,(iterated (transpose r) b).2⟩

theorem tensorBox {h : X κ → ℝ} (a : Riemann s g) (b : Riemann t h) :
    Riemann (crossBox s t) (tensor g h) ∧ RInt (crossBox s t) (tensor g h) = RInt s g*RInt t h := by
  have r : Riemann (crossBox s t) (tensor g h) := by
    obtain ⟨M,p,w⟩ := a.2.1
    obtain ⟨N,_,u⟩ := b.2.1
    refine ofRegular (crossCompact a.1 b.1) ⟨M*N,by positivity,fun x i => ?_⟩ ?_
    · rw [abs_mul]; exact mul_le_mul (w _ i.1) (u _ i.2) (abs_nonneg _) p
    · have A := (Measure.quasiMeasurePreserving_fst.comp
        (axesPreserve (ι := ι) (κ := κ)).quasiMeasurePreserving).ae a.regular
      have B := (Measure.quasiMeasurePreserving_snd.comp
        (axesPreserve (ι := ι) (κ := κ)).quasiMeasurePreserving).ae b.regular
      filter_upwards [A,B] with x c d i
      refine ContinuousWithinAt.mul
        ((c i.1).comp (f := fun x : X (ι ⊕ κ) => fun j => x (.inl j)) (t := s) ?_ fun y q => q.1)
        ((d i.2).comp (f := fun x : X (ι ⊕ κ) => fun j => x (.inr j)) (t := t) ?_ fun y q => q.2)
      · exact (continuous_pi fun j => continuous_apply _).continuousWithinAt
      · exact (continuous_pi fun j => continuous_apply _).continuousWithinAt
  refine ⟨r,?_⟩
  rw [bridge r,bridge a,bridge b,← setIntegral_prod_mul]
  exact axesPreserve.setIntegral_preimage_emb (axes ι κ).measurableEmbedding
    (fun z : X ι × X κ => g z.1*h z.2) (s ×ˢ t)

/-! ### Intervals as boxes -/

abbrev Line := X (Fin 1)
abbrev segmentBox (a b : ℝ) := Icc (fun _ : Fin 1 => a) (fun _ => b)
variable {a b : ℝ}

theorem segmentMem {x : Line} : x ∈ segmentBox a b ↔ x 0 ∈ Icc a b := by
  simp [segmentBox,Pi.le_def]

theorem linePreserve : MeasurePreserving (fun x : Line => x 0) volume volume :=
  volume_preserving_funUnique (Fin 1) ℝ

theorem intervalBox (h : a ≤ b) (f : ℝ → ℝ) :
    (Riemann (segmentBox a b) (fun z => f (z 0)) ↔ RI f a b) ∧
    (RI f a b → RInt (segmentBox a b) (fun z => f (z 0)) = area f a b) := by
  have E : Riemann (segmentBox a b) (fun z => f (z 0)) ↔ RI f a b := by
    rw [riemannIff h]
    constructor
    · intro r
      obtain ⟨m,M,w⟩ := r.2.1.between
      refine ⟨⟨m,M,fun x i => w (fun _ => x) (segmentMem.mpr i)⟩,?_⟩
      have P := (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae
        (localized r (boxNull _ _))
      filter_upwards [P] with x c i
      have q : (MeasurableEquiv.funUnique (Fin 1) ℝ).symm x = fun _ => x := rfl
      rw [q] at c
      exact (c (segmentMem.mpr (Ioo_subset_Icc_self i))).comp (f := fun y : ℝ => fun _ : Fin 1 => y)
        (continuous_pi fun _ => continuous_id).continuousAt
    · rintro ⟨⟨m,M,w⟩,c⟩
      refine ofRegular isCompact_Icc (boundedRange fun x i => w _ (segmentMem.mp i)) ?_
      have A : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ b := (Measure.ae_ne volume a).and (Measure.ae_ne volume b)
      filter_upwards [linePreserve.quasiMeasurePreserving.ae (c.and A)] with x p i
      obtain ⟨p,l,r⟩ := p
      have j := segmentMem.mp i
      exact ((p ⟨j.1.lt_of_ne' l,j.2.lt_of_ne r⟩).comp (f := fun x : Line => x 0)
        (continuous_apply 0).continuousAt).continuousWithinAt
  refine ⟨E,fun r => ?_⟩
  rw [bridge (E.mpr r),r.integral,intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  have := linePreserve.setIntegral_preimage_emb (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding
    f (Icc a b)
  rw [← this]
  congr 2
  ext x; exact segmentMem

/-! ### Removing one coordinate at a time -/

theorem continuousSlices {P : Type*} [TopologicalSpace P] {s : Set P} {F : ℝ → P → ℝ}
    (p : a ≤ b) (h : ContinuousOn (uncurry F) (Icc a b ×ˢ s)) :
    ContinuousOn (fun y => area (fun x => F x y) a b) s := by
  rw [continuousOn_iff_continuous_restrict]
  let G (y : s) (x : ℝ) := F (projIcc a b p x) y
  have c : Continuous (uncurry G) := h.comp_continuous
    (f := fun z : s × ℝ => ((projIcc a b p z.2:ℝ),(z.1:P)))
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)).prodMk
      (continuous_subtype_val.comp continuous_fst)) fun z => ⟨Subtype.coe_prop _,z.1.2⟩
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) c a b).congr
    fun y => ?_
  have r : RI (fun x => F x y) a b := Chapter03.Darboux.continuousRI p
    (h.comp (f := fun x => (x,(y:P))) (by fun_prop) fun x i => ⟨i,y.2⟩)
  rw [restrict_apply,r.integral]
  refine intervalIntegral.integral_congr fun x i => ?_
  rw [uIcc_of_le p] at i
  simp only [G,projIcc_of_mem p i]

variable {n : ℕ}
abbrev rest (i : Fin (n+1)) (a : X (Fin (n+1))) := fun j => a (i.succAbove j)
abbrev insertCoord (i : Fin (n+1)) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
def sectionArea (i : Fin (n+1)) (a b : X (Fin (n+1))) (f : X (Fin (n+1)) → ℝ)
    (y : X (Fin n)) := area (fun t => f (insertCoord i (t,y))) (a i) (b i)

/-- Every order of removing the coordinates gives the value `v`. -/
def allOrders : (m : ℕ) → X (Fin m) → X (Fin m) → (X (Fin m) → ℝ) → ℝ → Prop
  | 0, _, _, f, v => f 0 = v
  | m+1, a, b, f, v => ∀ i : Fin (m+1),
      (∀ y ∈ Icc (rest i a) (rest i b), RI (fun t => f (insertCoord i (t,y))) (a i) (b i)) ∧
      allOrders m (rest i a) (rest i b) (sectionArea i a b f) v

theorem insertMem {a b : X (Fin (n+1))} (i : Fin (n+1)) (z : ℝ × X (Fin n)) :
    insertCoord i z ∈ Icc a b ↔ z ∈ Icc (a i) (b i) ×ˢ Icc (rest i a) (rest i b) := by
  simp only [insertCoord,mem_Icc,mem_prod,Pi.le_def,Fin.forall_iff_succAbove i,
    MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove]
  tauto

theorem removeCoordinate {a b : X (Fin (n+1))} (h : a ≤ b) {f : X (Fin (n+1)) → ℝ}
    (c : ContinuousOn f (Icc a b)) (i : Fin (n+1)) :
    (∀ y ∈ Icc (rest i a) (rest i b), RI (fun t => f (insertCoord i (t,y))) (a i) (b i)) ∧
    ContinuousOn (sectionArea i a b f) (Icc (rest i a) (rest i b)) ∧
    RInt (Icc a b) f = RInt (Icc (rest i a) (rest i b)) (sectionArea i a b f) := by
  have I : Continuous (insertCoord (n := n) i) := by
    change Continuous fun z : ℝ × X (Fin n) => i.insertNth (α := fun _ => ℝ) z.1 z.2
    exact Continuous.finInsertNth (A := fun _ => ℝ) i continuous_fst continuous_snd
  have C : ContinuousOn (fun z => f (insertCoord i z)) (Icc (a i) (b i) ×ˢ Icc (rest i a) (rest i b)) :=
    c.comp I.continuousOn fun z h => (insertMem i z).mpr h
  have R : ∀ y ∈ Icc (rest i a) (rest i b), RI (fun t => f (insertCoord i (t,y))) (a i) (b i) :=
    fun y q => Chapter03.Darboux.continuousRI (h i)
      (C.comp (f := fun t => (t,y)) (by fun_prop) fun t r => ⟨r,q⟩)
  have S : ContinuousOn (sectionArea i a b f) (Icc (rest i a) (rest i b)) := continuousSlices (F := fun t y => f (insertCoord i (t,y))) (h i) C
  refine ⟨R,S,?_⟩
  have e : insertCoord i ⁻¹' Icc a b = Icc (a i) (b i) ×ˢ Icc (rest i a) (rest i b) := by
    ext z; exact insertMem i z
  rw [bridge (continuousBox isCompact_Icc c),bridge (continuousBox isCompact_Icc S),
    ← (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm.setIntegral_preimage_emb
      (MeasurableEquiv.measurableEmbedding _) f (Icc a b),e]
  have J : IntegrableOn (fun z => f (insertCoord i z))
      (Icc (a i) (b i) ×ˢ Icc (rest i a) (rest i b)) (volume.prod volume) :=
    C.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn,← Measure.prod_restrict] at J
  change ∫ z in _, _ ∂(volume.prod volume) = _
  rw [← Measure.prod_restrict,integral_prod_symm _ J]
  refine setIntegral_congr_fun measurableSet_Icc fun y q => ?_
  rw [sectionArea,(R y q).integral,intervalIntegral.integral_of_le (h i),integral_Icc_eq_integral_Ioc]

theorem everyOrder {a b : X (Fin n)} (h : a ≤ b) {f : X (Fin n) → ℝ}
    (c : ContinuousOn f (Icc a b)) : allOrders n a b f (RInt (Icc a b) f) := by
  induction n with
  | zero =>
    have z : Icc a b = univ := eq_univ_of_forall fun x => ⟨fun i => i.elim0,fun i => i.elim0⟩
    rw [allOrders,bridge (continuousBox isCompact_Icc c),z,setIntegral_univ,
      Measure.volume_pi_eq_dirac (0 : X (Fin 0)),integral_dirac]
  | succ n ih =>
    intro i
    obtain ⟨r,d,e⟩ := removeCoordinate h c i
    rw [e]
    exact ⟨r,ih (fun j => h _) d⟩

end Trench.IntroductionToRealAnalysis.Chapter07.Boxes
