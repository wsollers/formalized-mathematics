import Trench.IntroductionToRealAnalysis.Chapter07.Slabs
import Trench.IntroductionToRealAnalysis.Chapter07.Primitives

noncomputable section
namespace Trench.IntroductionToRealAnalysis.Chapter07
open Lebl.BasicAnalysis2.Chapter10 Set MeasureTheory Matrix
open scoped Classical
variable {ι : Type} [Fintype ι] (b : ι → Bool)

def flipSign (b : Bool) (x : ℝ) := if b then -x else x
def reflectAxis (x : X ι) : X ι := fun i => flipSign (b i) (x i)
lemma reflectTwice (x : X ι) : reflectAxis b (reflectAxis b x) = x := by
  ext i; simp [reflectAxis,flipSign]; split <;> simp

lemma reflectVolume (s : Set (X ι)) : volume (reflectAxis b '' s) = volume s := by
  let d := fun i => flipSign (b i) 1
  have e : reflectAxis b = ⇑(diagonal d).toLin' := by
    ext x i
    change flipSign (b i) (x i) = (diagonal d *ᵥ x) i
    rw [mulVec_diagonal]
    simp [d,flipSign] <;> split <;> simp
  have h (i) : |d i| = 1 := by unfold d flipSign; split <;> simp
  rw [e,Measure.addHaar_image_linearMap,LinearMap.det_toLin',det_diagonal,Finset.abs_prod]
  simp [h]

def cutFlip : Equiv.Perm (ι × ℝ) where
  toFun p := (p.1,flipSign (b p.1) p.2)
  invFun p := (p.1,flipSign (b p.1) p.2)
  left_inv := by rintro ⟨i,x⟩; cases h : b i <;> simp [flipSign,h]
  right_inv := by rintro ⟨i,x⟩; cases h : b i <;> simp [flipSign,h]

abbrev flipGrid (P : Grid ι) := P.map (cutFlip b).toEmbedding
def cutPair (P : Grid ι) : ↥P ≃ ↥(flipGrid b P) :=
  (cutFlip b).subtypeEquiv (by intro x; simp [flipGrid])

def flipCode (P : Grid ι) : Code P ≃ Code (flipGrid b P) where
  toFun d w := xor (b w.val.1) (d ((cutPair b P).symm w))
  invFun d w := xor (b w.val.1) (d (cutPair b P w))
  left_inv d := by
    funext w
    dsimp only; rw [Equiv.symm_apply_apply]
    change xor (b w.val.1) (xor (b w.val.1) (d w)) = d w
    cases b w.val.1 <;> simp
  right_inv d := by
    funext w
    obtain ⟨u,rfl⟩ := (cutPair b P).surjective w
    simp only [Equiv.symm_apply_apply]
    change xor (b u.val.1) (xor (b u.val.1) _) = _
    cases b u.val.1 <;> simp

lemma reflectCell (s : Set (X ι)) (P : Grid ι) (d : Code P) :
    Block (reflectAxis b '' s) (flipGrid b P) (flipCode b P d) =
      reflectAxis b '' Block s P d := by
  have v (w : ↥P) (x : X ι) :
      half (cutPair b P w) (flipCode b P d (cutPair b P w)) (reflectAxis b x) ↔
        half w (d w) x := by
    simp only [flipCode,Equiv.coe_fn_mk,Equiv.symm_apply_apply]
    change half (w.val.1,flipSign (b w.val.1) w.val.2) (xor (b w.val.1) (d w))
      (reflectAxis b x) ↔ _
    cases k : b w.val.1 <;> cases l : d w <;> simp [half,reflectAxis,flipSign,k,l]
  ext y
  constructor
  · rintro ⟨⟨x,hx,rfl⟩,r⟩
    exact ⟨x,⟨hx,fun w => (v w x).mp (r _)⟩,rfl⟩
  rintro ⟨x,hx,rfl⟩
  refine ⟨mem_image_of_mem _ hx.1,fun w => ?_⟩
  obtain ⟨u,rfl⟩ := (cutPair b P).surjective w
  exact (v u x).mpr (hx.2 u)

lemma reflectTags {s : Set (X ι)} {f g : X ι → ℝ} {I : ℝ} (c : Bool)
    (v : ∀ x, g (reflectAxis b x) = flipSign c (f x)) (k : Tagged s f I) :
    Tagged (reflectAxis b '' s) g (flipSign c I) := by
  intro ε e
  obtain ⟨δ,p,h⟩ := k ε e
  refine ⟨δ,p,fun P m t w => ?_⟩
  let Q := flipGrid b P
  have l : reflectAxis b '' (reflectAxis b '' s) = s := by simp [image_image,reflectTwice]
  have C (d : Code P) : Block s Q (flipCode b P d) =
      reflectAxis b '' Block (reflectAxis b '' s) P d := by
    simpa only [l,Q] using reflectCell b (reflectAxis b '' s) P d
  have fine : Fine s Q δ := by
    intro u
    obtain ⟨d,rfl⟩ := (flipCode b P).surjective u
    rw [C]
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    apply (dist_pi_lt_iff p).mpr
    intro i
    have z := (dist_pi_lt_iff p).mp (m d x hx y hy) i
    cases r : b i <;> simpa [reflectAxis,flipSign,r] using z
  let a := fun u => reflectAxis b (t ((flipCode b P).symm u))
  have q : Tags s Q a := by
    intro u
    obtain ⟨d,rfl⟩ := (flipCode b P).surjective u
    rw [C]
    rintro ⟨_,x,hx,_⟩
    simpa [a] using mem_image_of_mem (reflectAxis b) (w d ⟨x,hx⟩)
  have z : sample (reflectAxis b '' s) P g t = flipSign c (sample s Q f a) := by
    have V (x) : g x = flipSign c (f (reflectAxis b x)) := by
      simpa [reflectTwice] using v (reflectAxis b x)
    unfold sample p448_l16
    cases c <;> simp only [flipSign,Bool.false_eq_true,if_false,if_true,← Finset.sum_neg_distrib] <;>
      apply Fintype.sum_equiv (flipCode b P) <;> intro d <;>
      rw [C,measureReal_def,measureReal_def,reflectVolume,V] <;> simp [a,flipSign]
  rw [z]
  cases c
  · simpa [flipSign] using h Q fine a q
  · simp only [flipSign,if_true,neg_sub_neg,abs_sub_comm I]
    simpa [abs_sub_comm I] using h Q fine a q

lemma transportSign {s : Set (X ι)} {f g : X ι → ℝ} (c : Bool)
    (v : ∀ x ∈ s, g (reflectAxis b x) = flipSign c (f x)) (r : OnRegion s f) :
    OnRegion (reflectAxis b '' s) g ∧ RegionInt (reflectAxis b '' s) g = flipSign c (RegionInt s f) := by
  obtain ⟨R,p,k⟩ := (regionBound r).subset_closedBall_lt 0 0
  let C := Icc (fun _ : ι => -R) (fun _ => R)
  have h : s ⊆ C := by
    intro x hx
    have z (i) : |x i| ≤ R := by
      simpa [Real.dist_eq] using (dist_pi_le_iff p.le).mp (k hx) i
    exact ⟨fun i => (abs_le.mp (z i)).1,fun i => (abs_le.mp (z i)).2⟩
  have d : reflectAxis b '' C = C := by
    have l (x) (hx : x ∈ C) : reflectAxis b x ∈ C := by
      have z (i) : -R ≤ reflectAxis b x i ∧ reflectAxis b x i ≤ R := by
        cases e : b i <;> simp [reflectAxis,flipSign,e] <;> constructor <;>
          linarith [show -R ≤ x i from hx.1 i,show x i ≤ R from hx.2 i]
      exact ⟨fun i => (z i).1,fun i => (z i).2⟩
    exact Subset.antisymm (image_subset_iff.mpr (fun _ hx => l _ hx))
      (fun x hx => ⟨_,l x hx,reflectTwice b x⟩)
  have e : ∀ i : ι, (fun _ : ι => -R) i < (fun _ : ι => R) i := fun _ => neg_lt_self p
  have y := p125_l10 r h
  have u := reflectTags b (g := (reflectAxis b '' s).indicator g) c (by
    intro x
    have m : reflectAxis b x ∈ reflectAxis b '' s ↔ x ∈ s := by
      refine ⟨?_,mem_image_of_mem _⟩
      rintro ⟨y,hy,w⟩
      exact (show Function.Involutive (reflectAxis b) from reflectTwice b).injective w ▸ hy
    by_cases hx : x ∈ s
    · rw [indicator_of_mem (m.mpr hx),indicator_of_mem hx,v x hx]
    simp [m,hx,flipSign]) ((theorem_7_1_11 e).mpr ⟨y.1,y.2.symm⟩)
  rw [d] at u
  obtain ⟨a,z⟩ := (theorem_7_1_11 e).mp u
  have sub : reflectAxis b '' s ⊆ C := d ▸ image_mono (f := reflectAxis b) h
  exact ⟨⟨_,_,sub,a⟩,(wholeValue a (supportBox sub g)).trans z⟩

theorem exercise_7_3_13_a {s : Set (X ι)} {f g : X ι → ℝ} (c : Bool)
    (v : ∀ x ∈ s, g (reflectAxis b x) = flipSign c (f x)) :
    (OnRegion s f ↔ OnRegion (reflectAxis b '' s) g) ∧
    (OnRegion s f → RegionInt (reflectAxis b '' s) g = flipSign c (RegionInt s f)) := by
  refine ⟨⟨fun r => (transportSign b c v r).1,fun r => ?_⟩,fun r => (transportSign b c v r).2⟩
  have k : ∀ x ∈ reflectAxis b '' s, f (reflectAxis b x) = flipSign c (g x) := by
    rintro _ ⟨x,hx,rfl⟩
    rw [reflectTwice,v x hx]
    cases c <;> simp [flipSign]
  simpa [image_image,reflectTwice] using (transportSign b c k r).1

theorem exercise_7_3_13_b {s : Set (X ι)} {f : X ι → ℝ}
    (e : reflectAxis b '' s = s) (v : ∀ x ∈ s, f (reflectAxis b x) = -f x)
    (r : OnRegion s f) : RegionInt s f = 0 := by
  have w := (exercise_7_3_13_a b (g := f) true v).2 r
  rw [e] at w
  change RegionInt s f = -RegionInt s f at w
  linarith

abbrev ReflectTagsBeforeTakingLimits := @exercise_7_3_13_a -- 525:61-80
abbrev OddIntegralOnInvariantRegion := @exercise_7_3_13_b -- 525:81-87
end Trench.IntroductionToRealAnalysis.Chapter07
