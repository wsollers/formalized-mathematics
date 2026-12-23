import Kinsey.TopologyOfSurfaces.Chapter08.Approximation
import Kinsey.TopologyOfSurfaces.Chapter08.Contiguity

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07
noncomputable section

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {K : Frame X} {L : Frame Y} {M : Frame Z} {f : X → Y} {u : Y → Z}

def p184_l34 (K : Frame X) (j : ℕ) : ∀ k, H K.support j ≃ₗ[ℤ] H (K.iter k).support j
  | 0 => LinearEquiv.refl _ _
  | k+1 => (p184_l34 K j k).trans (p184_l33 (K.iter k) j)
abbrev TransportToSubdivision := @p184_l34

abbrev Approx (K : Frame X) (L : Frame Y) (f : X → Y) (k : ℕ)
    (g : (K.iter k).V → L.V) := Approximates (K.iter k).support L.support f g

def definition_8_12 {k : ℕ} {g : (K.iter k).V → L.V} (p : Approx K L f k g) (j : ℕ) :
    H K.support j →ₗ[ℤ] H L.support j :=
  (theorem_7_8 p.2.1 j).comp (p184_l34 K j k).toLinearMap
abbrev ViaApproximation := @definition_8_12

lemma deeper {k n : ℕ} {g : (K.iter k).V → L.V} (p : Approx K L f k g)
    (j : ℕ) (le : k ≤ n) :
    ∃ g' : (K.iter n).V → L.V, ∃ q : Approx K L f n g',
      definition_8_12 q j = definition_8_12 p j := by
  induction le with
  | refl => exact ⟨g,p,rfl⟩
  | @step m _ ih =>
    obtain ⟨h,q,e⟩ := ih
    let r := (K.iter m).projection
    have w : Approx K L f (m+1) (h ∘ (K.iter m).select) := exercise_8_11 r q
    refine ⟨_,w,Eq.trans ?_ e⟩
    apply LinearMap.ext
    intro z
    change theorem_7_8 (q.2.1.comp r.2.1) j
      (((K.iter m).subdivide.action.arrow j).onH (p184_l34 K j m z)) =
        theorem_7_8 q.2.1 j (p184_l34 K j m z)
    rw [corollary_7_9 r.2.1 q.2.1 j,LinearMap.comp_apply,
      (theorem_8_2_simplicial (K.iter m) j).1 _]

theorem exercise_8_10 {k n : ℕ} {g : (K.iter k).V → L.V} {h : (K.iter n).V → L.V}
    (p : Approx K L f k g) (q : Approx K L f n h) (j : ℕ) :
    definition_8_12 p j = definition_8_12 q j := by
  obtain ⟨_,p',ep⟩ := deeper p j (le_max_left k n)
  obtain ⟨_,q',eq⟩ := deeper q j (le_max_right k n)
  rw [← ep,← eq,definition_8_12,definition_8_12,p184_l36 p' q']
abbrev CompareArbitraryDepths := @exercise_8_10

variable [CompactSpace X]

def induced (K : Frame X) (L : Frame Y) (hf : Continuous f) (j : ℕ) :
    H K.support j →ₗ[ℤ] H L.support j :=
  let e := theorem_8_11 K L hf
  definition_8_12 (K := K) (L := L) (k := e.choose) e.choose_spec.choose_spec j

theorem corollary_8_19 (K : Frame X) (L : Frame Y) (hf : Continuous f) (j : ℕ) :
    ∃! a : H K.support j →ₗ[ℤ] H L.support j,
      ∀ k g (p : Approx K L f k g), a = definition_8_12 p j := by
  let e := theorem_8_11 K L hf
  have p : Approx K L f e.choose e.choose_spec.choose := e.choose_spec.choose_spec
  exact ⟨induced K L hf j,fun _ _ q => exercise_8_10 p q j,
    fun _ ha => ha _ _ p⟩
abbrev UniqueContinuousHomologyAction := @corollary_8_19

lemma via {k : ℕ} {g : (K.iter k).V → L.V} (p : Approx K L f k g)
    (hf : Continuous f) (j : ℕ) : induced K L hf j = definition_8_12 p j :=
  exercise_8_10 (K := K) (L := L) (k := (theorem_8_11 K L hf).choose)
    (theorem_8_11 K L hf).choose_spec.choose_spec p j

lemma idInduced (K : Frame X) (j : ℕ) : induced K K continuous_id j = LinearMap.id := by
  have p : Approx K K id 0 id := approximatesId _
  rw [via p,definition_8_12]
  change (theorem_7_8 (approximatesId K.support).2.1 j).comp LinearMap.id = _
  rw [idAction,LinearMap.id_comp]

lemma back (K : Frame X) (j n : ℕ) :
    ∃ v, ∃ q : Approx K K id n v,
      ∀ z, p184_l34 K j n (theorem_7_8 q.2.1 j z) = z := by
  have p : Approx K K id 0 id := approximatesId _
  obtain ⟨v,q,_⟩ := deeper p j (Nat.zero_le n)
  have e := (via q continuous_id j).symm.trans (idInduced K j)
  refine ⟨v,q,fun z => ?_⟩
  obtain ⟨x,rfl⟩ := (p184_l34 K j n).surjective z
  exact congrArg (p184_l34 K j n) (LinearMap.congr_fun e x)

variable [CompactSpace Y]

theorem exercise_8_12 (K : Frame X) (L : Frame Y) (M : Frame Z)
    (hf : Continuous f) (hu : Continuous u) (j : ℕ) :
    induced K M (hu.comp hf) j = (induced L M hu j).comp (induced K L hf j) := by
  obtain ⟨n,h,b⟩ := theorem_8_11 L M hu
  obtain ⟨k,g,a⟩ := theorem_8_11 K (L.iter n) hf
  obtain ⟨v,q,undo⟩ := back L j n
  have left : Approx K M (u ∘ f) k (h ∘ g) := exercise_8_11 a b
  have right : Approx K L f k (v ∘ g) := exercise_8_11 (f := f) (u := id) a q
  have last : Approx L M u n h := b
  rw [via left,via right,via last]
  apply LinearMap.ext
  intro z
  change theorem_7_8 (b.2.1.comp a.2.1) j (p184_l34 K j k z) =
    theorem_7_8 b.2.1 j (p184_l34 L j n
      (theorem_7_8 (q.2.1.comp a.2.1) j (p184_l34 K j k z)))
  rw [corollary_7_9 a.2.1 b.2.1 j,corollary_7_9 a.2.1 q.2.1 j,
    LinearMap.comp_apply,LinearMap.comp_apply,undo]
abbrev MatchMiddleSubdivision := @exercise_8_12

theorem corollary_8_20 (K : Frame X) (L : Frame Y) (M : Frame Z)
    (hf : Continuous f) (hu : Continuous u) (j : ℕ) :
    induced K M (hu.comp hf) j = (induced L M hu j).comp (induced K L hf j) :=
  exercise_8_12 K L M hf hu j
abbrev ContinuousCompositionOnHomology := @corollary_8_20

theorem exercise_8_13 (K : Frame X) (L : Frame Y) (e : X ≃ₜ Y) (j : ℕ) :
    Function.LeftInverse (induced L K e.symm.continuous j) (induced K L e.continuous j) ∧
    Function.RightInverse (induced L K e.symm.continuous j) (induced K L e.continuous j) := by
  have inverse {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      [CompactSpace A] [CompactSpace B] (P : Frame A) (Q : Frame B) (a : A ≃ₜ B) :
      Function.LeftInverse (induced Q P a.symm.continuous j) (induced P Q a.continuous j) := by
    have eq : (induced Q P a.symm.continuous j).comp (induced P Q a.continuous j) =
        LinearMap.id := by
      rw [← corollary_8_20]
      simpa only [show (⇑a.symm ∘ ⇑a) = id from funext a.left_inv] using idInduced P j
    exact LinearMap.congr_fun eq
  exact ⟨inverse K L e,inverse L K e.symm⟩
abbrev InverseOfContinuousAction := @exercise_8_13

theorem corollary_8_21 (K : Frame X) (L : Frame Y) (e : X ≃ₜ Y) (j : ℕ) :
    Function.Bijective (induced K L e.continuous j) :=
  ⟨(exercise_8_13 K L e j).1.injective,(exercise_8_13 K L e j).2.surjective⟩
abbrev HomeomorphismActsIsomorphically := @corollary_8_21

theorem corollary_8_5_simplicial (P Q R : Frame X) (j : ℕ) :
    Nonempty (H P.support j ≃ₗ[ℤ] H Q.support j) := by
  let a := LinearEquiv.ofBijective _ (corollary_8_21 P R (.refl X) j)
  let b := LinearEquiv.ofBijective _ (corollary_8_21 Q R (.refl X) j)
  exact ⟨a.trans b.symm⟩
abbrev CompareThroughThirdTriangulation := @corollary_8_5_simplicial

end
end Kinsey.TopologyOfSurfaces.Chapter08
