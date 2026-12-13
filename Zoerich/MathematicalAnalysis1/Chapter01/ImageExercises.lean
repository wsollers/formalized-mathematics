import Zoerich.MathematicalAnalysis1.Chapter01.Relations

/-! §1.3.5, Exercises 3–7. -/

namespace Zoerich.MathematicalAnalysis1.Chapter01

open Function Set

variable {X Y Z : Type*} (f : X → Y)

theorem exercise_1_3_3_a_obstruction (A : Set X) :
    A ⊆ A ∧ (f '' A ⊆ f '' A) = (A ⊆ A) := by simp

theorem exercise_1_3_3_a_corrected (A B : Set X) :
    (A ⊆ B → f '' A ⊆ f '' B) ∧
    (let g := fun _ : Bool => ()
     g '' {false} ⊆ g '' {true} ∧ ¬ ({false} : Set Bool) ⊆ {true}) :=
  ⟨fun h => image_mono h, by simp⟩

theorem exercise_1_3_3_b (A : Set X) (h : A ≠ ∅) : f '' A ≠ ∅ := mt image_eq_empty.mp h

theorem exercise_1_3_3_c (A B : Set X) : f '' (A ∩ B) ⊆ f '' A ∩ f '' B :=
  image_inter_subset f A B

theorem exercise_1_3_3_d (A B : Set X) : f '' (A ∪ B) = f '' A ∪ f '' B := image_union f A B

theorem exercise_1_3_3_e (A B : Set Y) (h : A ⊆ B) : f ⁻¹' A ⊆ f ⁻¹' B := preimage_mono h

theorem exercise_1_3_3_f (A B : Set Y) : f ⁻¹' (A ∩ B) = f ⁻¹' A ∩ f ⁻¹' B := rfl

theorem exercise_1_3_3_g (A B : Set Y) : f ⁻¹' (A ∪ B) = f ⁻¹' A ∪ f ⁻¹' B := rfl

theorem exercise_1_3_3_h (A B : Set Y) : f ⁻¹' (A \ B) = f ⁻¹' A \ f ⁻¹' B := rfl

theorem exercise_1_3_3_i (A : Set Y) : f ⁻¹' Aᶜ = (f ⁻¹' A)ᶜ := rfl

theorem exercise_1_3_3_j (A : Set X) : A ⊆ f ⁻¹' (f '' A) := fun x hx => ⟨x,hx,rfl⟩

theorem exercise_1_3_3_k (B : Set Y) : f '' (f ⁻¹' B) ⊆ B := image_preimage_subset f B

theorem exercise_1_3_4_a : Surjective f ↔ ∀ B : Set Y, f '' (f ⁻¹' B) = B := by
  constructor
  · intro h B; rw [image_preimage_eq_inter_range, h.range_eq, inter_univ]
  · intro h; apply range_eq_univ.mp; simpa using h univ

theorem exercise_1_3_5_ab : Injective f ↔ ∀ A : Set X, f ⁻¹' (f '' A) = A := by
  refine ⟨fun h A => preimage_image_eq A h, ?_⟩
  intro h x y e
  have a : x ∈ f ⁻¹' (f '' {y}) := ⟨y,rfl,e.symm⟩
  rw [h] at a
  exact a

theorem exercise_1_3_4_b :
    Bijective f ↔ ∀ (A : Set X) (B : Set Y), f ⁻¹' (f '' A) = A ∧ f '' (f ⁻¹' B) = B := by
  rw [Bijective, exercise_1_3_5_ab, exercise_1_3_4_a]
  exact ⟨fun h a b => ⟨h.1 a,h.2 b⟩, fun h => ⟨fun a => (h a ∅).1, fun b => (h ∅ b).2⟩⟩

theorem exercise_1_3_5_d :
    Injective f ↔ ∀ A B : Set X, f '' A ∩ f '' B = ∅ ↔ A ∩ B = ∅ := by
  constructor
  · intro h A B; rw [← image_inter h, image_eq_empty]
  · intro h x y e
    by_contra n
    have t : ({x} : Set X) ∩ {y} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      exact fun z hz => n ((show z = x from hz.1).symm.trans (show z = y from hz.2))
    have m : f x ∈ f '' {x} ∩ f '' {y} := ⟨⟨x,rfl,rfl⟩,⟨y,rfl,e.symm⟩⟩
    rw [(h _ _).mpr t] at m
    exact m

theorem exercise_1_3_5_c :
    Injective f ↔ ∀ A B : Set X, f '' (A ∩ B) = f '' A ∩ f '' B := by
  refine ⟨fun h _ _ => image_inter h, fun h => (exercise_1_3_5_d f).mpr ?_⟩
  intro A B; rw [← h, image_eq_empty]

theorem exercise_1_3_5_e :
    Injective f ↔ ∀ A B : Set X, B ⊆ A → f '' (A \ B) = f '' A \ f '' B := by
  refine ⟨fun h A B _ => image_sdiff h A B, ?_⟩
  intro h x y e
  by_contra n
  have m : f x ∈ f '' (univ \ {y}) := ⟨x,⟨trivial,n⟩,rfl⟩
  rw [h _ _ (subset_univ _)] at m
  exact m.2 ⟨y,rfl,e.symm⟩

theorem p045_l31 (g : Y → X) :
    g ∘ f = id ↔ LeftInverse g f ∧ RightInverse f g :=
  ⟨fun h => ⟨fun x => congrFun h x, fun x => congrFun h x⟩, fun h => funext h.1⟩

theorem p045_l33 (g h : Y → X) (a : LeftInverse g f) (b : RightInverse h f) : g = h :=
  funext fun y => (congrArg g (b y)).symm.trans (a (h y))

theorem exercise_1_3_6_a_pair :
    ∃ u v : Unit → Bool, u ≠ v ∧ (fun _ : Bool => ()) ∘ u = id ∧
      (fun _ : Bool => ()) ∘ v = id :=
  ⟨fun _ => false, fun _ => true, fun h => Bool.false_ne_true (congrFun h ()), rfl,rfl⟩

private def prepend (a : X) (s : ℕ → X) : ℕ → X
  | 0 => a
  | n+1 => s n

theorem exercise_1_3_6_a_sequence (a b : X) (h : a ≠ b) :
    let tail := fun (s : ℕ → X) (n : ℕ) => s (n+1)
    tail ∘ prepend a = id ∧ tail ∘ prepend b = id ∧ prepend a ≠ prepend b :=
  ⟨rfl,rfl,fun e => h (congrFun (congrFun e (fun _ => a)) 0)⟩

theorem exercise_1_3_6_a_left :
    ∃ u v : Bool × Bool → Bool, u ≠ v ∧
      LeftInverse u (fun b => (b,b)) ∧ LeftInverse v (fun b => (b,b)) :=
  ⟨Prod.fst,Prod.snd,fun h => Bool.false_ne_true (congrFun h (false,true)),fun _ => rfl,fun _ => rfl⟩

theorem exercise_1_3_6_b (e : X ≃ Y) (d : Y ≃ Z) :
    Bijective (d ∘ e) ∧ ⇑(e.trans d).symm = e.symm ∘ d.symm := ⟨d.bijective.comp e.bijective,rfl⟩

theorem exercise_1_3_6_c (g : Y → Z) (C : Set Z) :
    (g ∘ f) ⁻¹' C = f ⁻¹' (g ⁻¹' C) := rfl

theorem exercise_1_3_6_d (e : X ≃ Y) :
    Bijective (@Prod.swap X Y) ∧ Prod.swap '' graph e = graph e.symm := by
  refine ⟨(Equiv.prodComm X Y).bijective, ?_⟩
  rw [Equiv.graph_inv]
  ext ⟨y,x⟩
  constructor
  · rintro ⟨⟨a,b⟩,h,e'⟩
    cases e'
    exact h
  · exact fun h => ⟨(x,y),h,rfl⟩

theorem exercise_1_3_7_a : Injective (fun x => (x,f x)) :=
  fun _ _ e => congrArg Prod.fst e

theorem exercise_1_3_7_b (ω φ : ℝ) :
    let p := fun t => (Real.cos (ω*t+φ), Real.sin (ω*t+φ))
    graph p = range (fun t => (t,Real.cos (ω*t+φ),Real.sin (ω*t+φ))) ∧
    (∀ t, (p t).1^2 + (p t).2^2 = 1) ∧
    (∀ t T, ω*T = 2*Real.pi → p (t+T) = p t) := by
  intro p
  refine ⟨?_,fun t => Real.cos_sq_add_sin_sq _,?_⟩
  · ext ⟨t,q⟩
    change p t = q ↔ ∃ u, (u,p u) = (t,q)
    simp
  · intro t T h
    dsimp [p]
    rw [show ω*(t+T)+φ = ω*t+φ+2*Real.pi by linarith, Real.cos_add_two_pi, Real.sin_add_two_pi]

abbrev LiteralInequalityFails := @exercise_1_3_3_a_obstruction
abbrev ImageMonotonicity := @exercise_1_3_3_a_corrected
abbrev NonemptyImage := @exercise_1_3_3_b
abbrev ImageIntersectionBound := @exercise_1_3_3_c
abbrev ImageUnion := @exercise_1_3_3_d
abbrev PreimageMonotonicity := @exercise_1_3_3_e
abbrev PreimageIntersection := @exercise_1_3_3_f
abbrev PreimageUnion := @exercise_1_3_3_g
abbrev PreimageDifference := @exercise_1_3_3_h
abbrev PreimageComplement := @exercise_1_3_3_i
abbrev SaturationContains := @exercise_1_3_3_j
abbrev AttainedSubset := @exercise_1_3_3_k
abbrev SurjectiveImageTest := @exercise_1_3_4_a
abbrev InjectiveSaturationTest := @exercise_1_3_5_ab
abbrev TwoRoundTrips := @exercise_1_3_4_b
abbrev InjectiveDisjointnessTest := @exercise_1_3_5_d
abbrev InjectiveIntersectionTest := @exercise_1_3_5_c
abbrev InjectiveDifferenceTest := @exercise_1_3_5_e
abbrev LeftAndRightInverse := @p045_l31
abbrev UniqueTwoSidedInverse := @p045_l33
abbrev TwoSections := @exercise_1_3_6_a_pair
abbrev SequenceSections := @exercise_1_3_6_a_sequence
abbrev DistinctLeftInverses := @exercise_1_3_6_a_left
abbrev ReverseComposition := @exercise_1_3_6_b
abbrev PullbackComposition := @exercise_1_3_6_c
abbrev SwapInverseGraphs := @exercise_1_3_6_d
abbrev GraphEmbedding := @exercise_1_3_7_a
abbrev CircularHelix := @exercise_1_3_7_b

end Zoerich.MathematicalAnalysis1.Chapter01
