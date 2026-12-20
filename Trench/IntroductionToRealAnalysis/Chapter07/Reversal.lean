import Trench.IntroductionToRealAnalysis.Chapter07.Layers
import Trench.IntroductionToRealAnalysis.Chapter07.SectionTowers

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Real
open Lebl.BasicAnalysis1.Chapter05 (Has RI area lemma_5_2_7)
open scoped Classical

variable {a b c d : ℝ} {l u m n : ℝ → ℝ} {F : ℝ → ℝ → ℝ}

theorem p482_l03_exists (p : a ≤ b) (q : ∀ x ∈ Icc a b, l x ≤ u x)
    (i : ContinuousOn l (Icc a b)) (j : ContinuousOn u (Icc a b))
    (h : ContinuousOn (onPair F) (region a b l u)) :
    double a b l u F (∫ z in region a b l u, onPair F z) := by
  let S := region a b l u
  have K : IsCompact S ∧ Jordan S := columnData isCompact_Icc
    (fromBoundary isCompact_Icc.isBounded (boxNull _ _))
    (i.comp (continuous_apply 0).continuousOn fun _ hx => segmentMem.mp hx)
    (j.comp (continuous_apply 0).continuousOn fun _ hx => segmentMem.mp hx)
  have r := compactRegion K.1 K.2 h
  have w (x : ℝ) (hx : x ∈ Icc a b) : RI (F x) (l x) (u x) := by
    apply lemma_5_2_7 (q x hx)
    exact h.comp (f := fun y => Sum.elim (fun _ => x) (fun _ => y))
      (by apply Continuous.continuousOn; rw [continuous_pi_iff]; intro i; cases i <;> simp <;> fun_prop)
      (fun _ hy => ⟨segmentMem.mpr hx,hy⟩)
  have E := regionBridge K.2 r
  exact ⟨E ▸ p482_l05 p r w,r,E⟩

lemma columnOrders (p : a ≤ b) (q : ∀ x ∈ Icc a b, l x ≤ u x)
    (i : Continuous l) (j : Continuous u) (h : ContinuousOn (onPair F) (region a b l u)) :
    double a b l u F (∫ z in region a b l u, onPair F z) :=
  p482_l03_exists p q i.continuousOn j.continuousOn h

lemma reverseRows (p : a ≤ b) (q : ∀ x ∈ Icc a b, l x ≤ u x)
    (i : Continuous l) (j : Continuous u) (h : ContinuousOn (onPair F) (region a b l u))
    (p' : c ≤ d) (q' : ∀ y ∈ Icc c d, m y ≤ n y) (i' : Continuous m) (j' : Continuous n)
    (k : ∀ x y, (x ∈ Icc a b ∧ y ∈ Icc (l x) (u x)) ↔
      (y ∈ Icc c d ∧ x ∈ Icc (m y) (n y))) :
    ∃ v, double a b l u F v ∧ double c d m n (fun y x => F x y) v := by
  let σ := Equiv.sumComm (Fin 1) (Fin 1)
  let e := MeasurableEquiv.piCongrLeft (fun _ : PairAxis => ℝ) σ
  have left (x : X PairAxis) : e x (.inl 0) = x (.inr 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : PairAxis => ℝ) σ x (.inr 0)
  have right (x : X PairAxis) : e x (.inr 0) = x (.inl 0) :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : PairAxis => ℝ) σ x (.inl 0)
  have z : e ⁻¹' region a b l u = region c d m n := by
    ext x
    simp only [mem_preimage,region,column,mem_setOf_eq,segmentMem,base,height,left,right]
    exact k _ _
  have d₀ : Continuous e := by
    rw [continuous_pi_iff]; intro i
    obtain ⟨j,rfl⟩ := σ.surjective i
    simp only [e,MeasurableEquiv.piCongrLeft_apply_apply]
    exact continuous_apply j
  have eq : (onPair F ∘ e) = onPair (fun y x => F x y) := by
    funext x; simp [onPair,left,right]
  have h' := h.comp d₀.continuousOn (show MapsTo e (region c d m n) (region a b l u) from z.ge)
  rw [eq] at h'
  refine ⟨_,columnOrders p q i j h,?_⟩
  have v := setIntegral_map_equiv (μ := volume) e (onPair F) (region a b l u)
  have w : MeasurePreserving e := volume_measurePreserving_piCongrLeft _ σ
  rw [w.map_eq,z] at v
  change _ = (∫ x in region c d m n, (onPair F ∘ e) x) at v
  rw [eq] at v
  rw [v]; exact columnOrders p' q' i' j' h'

theorem exercise_7_2_20 (h : ContinuousOn (onPair F)
    (region (1/2) 1 (fun y => -√(1-y^2)) (fun y => √(1-y^2)))) :
    ∃ v, double (1/2) 1 (fun y => -√(1-y^2)) (fun y => √(1-y^2)) F v ∧
      double (-√3/2) (√3/2) (fun _ => 1/2) (fun x => √(1-x^2)) (fun x y => F y x) v := by
  have t := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have p := sqrt_nonneg 3
  have z (x : ℝ) (hx : x ∈ Icc (-√3/2) (√3/2)) : x^2 ≤ 3/4 :=
    by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
  refine reverseRows (by norm_num) (fun y _ => neg_le_self (sqrt_nonneg _))
    (by fun_prop) (by fun_prop) h (by linarith) ?_ continuous_const (by fun_prop) ?_
  · intro x hx
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt (by linarith [z x hx])]; linarith [z x hx]
  intro y x
  constructor
  · rintro ⟨⟨l,u⟩,i,j⟩
    have a := sq_sqrt (show 0 ≤ 1-y^2 by nlinarith)
    have b : x^2+y^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr i) (sub_nonneg.mpr j)]
    have v := sq_sqrt (show 0 ≤ 1-x^2 by nlinarith [sq_nonneg y])
    exact ⟨⟨by nlinarith,by nlinarith⟩,l,by nlinarith [sqrt_nonneg (1-x^2)]⟩
  rintro ⟨hx,l,u⟩
  have a := sq_sqrt (show 0 ≤ 1-x^2 by linarith [z x hx])
  have b : x^2+y^2 ≤ 1 := by nlinarith
  have d := sq_sqrt (show 0 ≤ 1-y^2 by nlinarith [sq_nonneg x])
  have e := sqrt_nonneg (1-y^2)
  exact ⟨⟨l,by nlinarith [sq_nonneg x]⟩,by nlinarith,by nlinarith⟩

theorem example_7_2_10 :
    double 0 1 (fun _ => 0) id (fun _ x => exp (-(x-1)^2)) ((1-exp (-1))/2) ∧
    double 0 1 id (fun _ => 1) (fun x _ => exp (-(x-1)^2)) ((1-exp (-1))/2) := by
  obtain ⟨v,i,j⟩ := reverseRows (l := fun _ => 0) (u := id)
    (m := id) (n := fun _ => 1) (F := fun _ x => exp (-(x-1)^2))
    zero_le_one (fun _ h => h.1) continuous_const continuous_id
    (by unfold onPair; fun_prop) zero_le_one (fun _ h => h.2) continuous_id continuous_const
    (by intro x y; simp only [id_eq,mem_Icc]; grind)
  have r : twice 0 1 id (fun _ => 1) (fun x _ => exp (-(x-1)^2)) ((1-exp (-1))/2) := by
    refine rows (fun x => exp (-(x-1)^2)*(1-x))
      (fun x hx => constant hx.2 _) ?_
    refine calcArea (fun x => exp (-(x-1)^2)/2) zero_le_one (by fun_prop) ?_ (by norm_num; ring)
    intro x _
    convert! (((((hasDerivAt_id' x).sub_const 1).pow 2).neg).exp).div_const 2 using 1
    norm_num; ring
  rw [← r.2.2,j.1.2.2]
  exact ⟨i,j⟩

inductive zeroJet (a : ℝ) (f : ℝ → ℝ) : ℕ → (ℝ → ℝ) → Prop
  | start (h : ContinuousOn f (Ici a)) : zeroJet a f 0 f
  | next {n y z} (h : zeroJet a f n z) (c : ContinuousOn y (Ici a)) (e : y a = 0)
      (d : ∀ t ∈ Ioi a, HasDerivAt y (z t) t) : zeroJet a f (n+1) y

def repeated (a : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f
  | n+1 => area (repeated a f n) a

lemma zeroJet.regular {f y : ℝ → ℝ} {n : ℕ} (h : zeroJet a f n y) :
    ContinuousOn f (Ici a) ∧ ContinuousOn y (Ici a) := by
  induction h with
  | start c => exact ⟨c,c⟩
  | next _ c _ _ ih => exact ⟨ih.1,c⟩

theorem exercise_7_2_23_a {f y : ℝ → ℝ} {n : ℕ} (h : zeroJet a f n y) :
    EqOn y (repeated a f n) (Ici a) := by
  induction h with
  | start => exact fun _ _ => rfl
  | @next n y z h c e d ih =>
    intro x hx
    have h₁ := h.regular.2.mono (show Icc a x ⊆ Ici a from Icc_subset_Ici_self)
    have r : Has z a x (y x) := calcArea y hx h₁ (fun t ht => d t ht.1)
      (by rw [e,sub_zero]) (c.mono Icc_subset_Ici_self)
    exact r.2.symm.trans (Lebl.BasicAnalysis1.Chapter05.p188_l43 r.1
      (ih.mono Icc_subset_Ici_self)).2.symm

def kernel (f : ℝ → ℝ) (n : ℕ) (x t : ℝ) := (x-t)^n*f t/(n.factorial:ℝ)

lemma raiseKernel {f : ℝ → ℝ} (c : ContinuousOn f (Ici a)) (n : ℕ) {x : ℝ} (p : a ≤ x) :
    area (fun s => area (kernel f n s) a s) a x = area (kernel f (n+1) x) a x := by
  have h : ContinuousOn (onPair (kernel f n)) (region a x (fun _ => a) id) := by
    have w : ContinuousOn (fun z : X PairAxis => f (z (.inr 0))) (region a x (fun _ => a) id) :=
      c.comp (continuous_apply _).continuousOn (fun _ hz => hz.2.1)
    unfold onPair kernel
    exact ((ContinuousOn.pow (by fun_prop) n).mul w).div_const _
  obtain ⟨v,r,t⟩ := reverseRows (m := id) (n := fun _ => x)
    p (fun _ h => h.1) continuous_const continuous_id h
    p (fun _ h => h.2) continuous_id continuous_const
    (by intro x y; simp only [id_eq,mem_Icc]; grind)
  have step (t : ℝ) (ht : t ∈ Icc a x) :
      Has (fun s => kernel f n s t) t x (kernel f (n+1) x t) := by
    refine calcArea (fun s => kernel f (n+1) s t) ht.2 (by unfold kernel; fun_prop) ?_
      (by simp [kernel]) (by unfold kernel; fun_prop)
    intro s _
    unfold kernel
    convert! (((((hasDerivAt_id' s).sub_const t).pow (n+1)).mul_const (f t)).div_const
      ((n+1).factorial:ℝ)) using 1
    rw [Nat.factorial_succ]
    push_cast
    have k : (n.factorial:ℝ) ≠ 0 := by positivity
    simp; field_simp
  exact r.1.2.2.trans (t.1.2.2.symm.trans
    (Lebl.BasicAnalysis1.Chapter05.p188_l43 t.1.2.1 (g := kernel f (n+1) x)
      (fun t ht => (step t ht).2)).2.symm)

theorem exercise_7_2_23_b {f y : ℝ → ℝ} {n : ℕ} (h : zeroJet a f (n+1) y) {x : ℝ}
    (p : a ≤ x) : y x = area (kernel f n x) a x := by
  have v := (exercise_7_2_23_a h) (show x ∈ Ici a from p)
  have c := h.regular.1
  rw [v]
  clear h v
  induction n generalizing x with
  | zero => simp [repeated]; unfold kernel; simp
  | succ n ih =>
    rw [← raiseKernel c n p,repeated]
    have t : ContinuousOn (onPair (kernel f n)) (region a x (fun _ => a) id) := by
      have w : ContinuousOn (fun z : X PairAxis => f (z (.inr 0))) (region a x (fun _ => a) id) :=
        c.comp (continuous_apply _).continuousOn (fun _ hz => hz.2.1)
      unfold onPair kernel
      exact ((ContinuousOn.pow (by fun_prop) n).mul w).div_const _
    have r := columnOrders p (fun _ h => h.1) continuous_const continuous_id t
    exact (Lebl.BasicAnalysis1.Chapter05.p188_l43 r.1.2.1
      (g := repeated a f (n+1)) (fun s hs => (ih hs.1).symm)).2

theorem example_7_2_11 {f y z : ℝ → ℝ} (c : ContinuousOn f (Ici a)) (k : ContinuousOn z (Ici a))
    (u : ContinuousOn y (Ici a)) (e : z a = 0) (b : y a = 0)
    (d : ∀ t ∈ Ioi a, HasDerivAt z (f t) t) (v : ∀ t ∈ Ioi a, HasDerivAt y (z t) t)
    {x : ℝ} (p : a ≤ x) : y x = area (fun t => (x-t)*f t) a x := by
  have h : zeroJet a f (1+1) y := .next (.next (.start c) k e d) u b v
  have r := exercise_7_2_23_b h p
  unfold kernel at r
  simpa using r

abbrev ContinuousClosedColumn := @p482_l03_exists -- 482:3-4
abbrev ReverseCircularCap := @exercise_7_2_20 -- 494:15-24
abbrev ReverseGaussianTriangle := @example_7_2_10 -- 488:12-489:23
abbrev RepeatedZeroDataPrimitive := @exercise_7_2_23_a -- 494:40-60
abbrev FactorialKernelByReversals := @exercise_7_2_23_b -- 494:61-69
abbrev SecondPrimitiveLinearKernel := @example_7_2_11 -- 489:24-490:10
end Trench.IntroductionToRealAnalysis.Chapter07
