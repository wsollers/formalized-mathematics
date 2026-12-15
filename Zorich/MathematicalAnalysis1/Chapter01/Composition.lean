import Zorich.MathematicalAnalysis1.Chapter01.Mappings
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.FieldSimp

/-! §§1.3.2–1.3.3. -/

namespace Zorich.MathematicalAnalysis1.Chapter01

noncomputable section

open Set Function Filter
open scoped Topology

variable {X Y Z W : Type*}

theorem p037_l06_corrected (f : X → Y) (x : X) : f x ∈ range f := ⟨x,rfl⟩

theorem p037_l06_obstruction : (∃ f : Empty → Unit, True) ∧ Nonempty Unit ∧ IsEmpty Empty :=
  ⟨⟨Empty.elim, trivial⟩, ⟨()⟩, inferInstance⟩

theorem p037_l08 (f : X → Y) (A : Set X) (y : Y) : y ∈ f '' A ↔ ∃ x ∈ A, y = f x := by
  simp [eq_comm]

abbrev p037_l18 (f : X → Y) (B : Set Y) := f ⁻¹' B

theorem figure_1_6 (f : X → Y) (A : Set X) (B : Set Y) :
    f '' A ⊆ range f ∧ f '' (f ⁻¹' B) = B ∩ range f :=
  ⟨image_subset_range _ _, image_preimage_eq_inter_range⟩

theorem p037_l25 (f : X → Y) : Surjective f ↔ range f = univ := range_eq_univ.symm

theorem p037_l27 (f : X → Y) : Injective f ↔ ∀ x y, x ≠ y → f x ≠ f y :=
  ⟨fun h _ _ => h.ne, fun h x y e => Classical.byContradiction fun n => h x y n e⟩

abbrev p037_l33 (f : X → Y) := Bijective f

abbrev p037_l34 (f : X → Y) (h : Bijective f) : Y → X := (Equiv.ofBijective f h).symm

theorem p037_l37 (f : X → Y) (h : Bijective f) (y : Y) :
    (∃! x, f x = y) ∧ f (p037_l34 f h y) = y :=
  ⟨(bijective_iff_existsUnique f).mp h y, (Equiv.ofBijective f h).apply_symm_apply y⟩

theorem p038_l05 (e : X ≃ Y) : Bijective e.symm ∧ e.symm.symm = e := ⟨e.symm.bijective,rfl⟩

theorem p038_l10 :
    let f : Bool → Unit := fun _ => ()
    f ⁻¹' {()} = univ ∧ ¬ Bijective f := by
  intro f
  refine ⟨by ext; simp [f],fun h => ?_⟩
  have i : Injective f := h.1
  exact Bool.false_ne_true (@i false true rfl)

theorem figure_1_7 (f : X → Y) (g : Y → Z) (x : X) : (g ∘ f) x = g (f x) := rfl

theorem p038_l31 [MetricSpace X] (f g : X → X) (hf : Isometry f) (hg : Isometry g) :
    Isometry (g ∘ f) ∧ ((fun x : ℝ => x^2) ∘ (fun x => x+1)) = fun x => (x+1)^2 :=
  ⟨hg.comp hf, rfl⟩

theorem p038_l35 (f : X → Y) (g : Y → Z) (h : Z → W) : h ∘ (g ∘ f) = (h ∘ g) ∘ f := rfl

abbrev p039_l29 (f : X → X) (n : ℕ) := f^[n]

theorem p039_l31 (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    let f := fun y : ℝ => (y + a / y) / 2
    ∀ n : ℕ, 0 < f^[n] x ∧ f^[n+1] x = (f^[n] x + a / f^[n] x) / 2 := by
  intro f n
  refine ⟨?_, iterate_succ_apply' f n x⟩
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [iterate_succ_apply']
    change 0 < (f^[n] x + a / f^[n] x) / 2
    positivity

theorem p039_l41 (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    Tendsto (fun n : ℕ => (fun y : ℝ => (y+a/y)/2)^[n] x) atTop (𝓝 (Real.sqrt a)) := by
  let r := Real.sqrt a
  let u := fun n : ℕ => (fun y : ℝ => (y+a/y)/2)^[n] x
  have hr : 0 < r := Real.sqrt_pos.2 ha
  have sqr : r^2 = a := Real.sq_sqrt ha.le
  have recu (n : ℕ) : u (n+1) = (u n + a/u n)/2 := (p039_l31 a x ha hx n).2
  have low (n : ℕ) : r ≤ u (n+1) := by
    have hu : 0 < u n := (p039_l31 a x ha hx n).1
    rw [recu]
    field_simp
    nlinarith [sq_nonneg (u n - r)]
  have up (n : ℕ) : u (n+1) ≤ r + (u 1 - r)*(1/2 : ℝ)^n := by
    induction n with
    | zero => simp <;> linarith
    | succ n ih =>
      have hu : 0 < u (n+1) := hr.trans_le (low n)
      have hdiv : a / u (n+1) ≤ r :=
        (div_le_iff₀ hu).mpr (by nlinarith [mul_le_mul_of_nonneg_left (low n) hr.le])
      rw [recu (n+1), pow_succ]
      linarith
  have ht := (tendsto_const_nhds (x := r)).add
    ((tendsto_const_nhds (x := u 1 - r)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)))
  rw [mul_zero, add_zero] at ht
  exact (tendsto_add_atTop_iff_nat (f := u) 1).mp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht low up)

theorem p039_l48 :
    let f := fun _ : Bool => false
    let g := fun _ : Bool => true
    g ∘ f = g ∧ f ∘ g = f ∧ g ∘ f ≠ f ∘ g :=
  ⟨rfl,rfl, fun h => by have := congrFun h false; contradiction⟩

abbrev p039_l54 (A : Type*) := @id A

theorem lemma_1_3 (f : X → Y) (g : Y → X) (h : g ∘ f = id) : Surjective g ∧ Injective f :=
  have hl : LeftInverse g f := fun x => congrFun h x
  ⟨hl.surjective, hl.injective⟩

theorem proposition_1_3 (f : X → Y) (g : Y → X) :
    (Bijective f ∧ Bijective g ∧ ∀ x y, y = f x ↔ x = g y) ↔
    g ∘ f = id ∧ f ∘ g = id := by
  constructor
  · rintro ⟨_,_,h⟩
    exact ⟨funext fun x => ((h x _).mp rfl).symm, funext fun y => ((h _ y).mpr rfl).symm⟩
  · rintro ⟨h,k⟩
    obtain ⟨a,b⟩ := lemma_1_3 f g h
    obtain ⟨c,d⟩ := lemma_1_3 g f k
    refine ⟨⟨b,c⟩,⟨d,a⟩,fun x y => ?_⟩
    constructor
    · rintro rfl; exact (congrFun h x).symm
    · rintro rfl; exact (congrFun k y).symm

abbrev ImageOfArgument := @p037_l06_corrected
abbrev ArrivalNotDomain := @p037_l06_obstruction
abbrev DirectImage := @p037_l08
abbrev CompletePreimage := @p037_l18
abbrev ShadedImages := @figure_1_6
abbrev OntoCriterion := @p037_l25
abbrev DistinctImages := @p037_l27
abbrev Bijection := @p037_l33
abbrev InverseRule := @p037_l34
abbrev UniqueInverseValue := @p037_l37
abbrev ReciprocalInverse := @p038_l05
abbrev PreimageWithoutInverse := @p038_l10
abbrev CompositionTriangle := @figure_1_7
abbrev ComposedMotions := @p038_l31
abbrev AssociateComposition := @p038_l35
abbrev RepeatedComposition := @p039_l29
abbrev BabylonianRecursion := @p039_l31
abbrev BabylonianLimit := @p039_l41
abbrev NoncommutingConstants := @p039_l48
abbrev IdentityMapping := @p039_l54
abbrev OneSidedIdentity := @lemma_1_3
abbrev CharacterizeMutualInverses := @proposition_1_3

end

end Zorich.MathematicalAnalysis1.Chapter01
