import Kinsey.TopologyOfSurfaces.Chapter07.Simplicial
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Kinsey.TopologyOfSurfaces.Chapter08
open Chapter07 Set
noncomputable section

theorem p180_l10 (S : Set Circle) (hs : S.Finite) (hne : S.Nonempty) :
    ¬ MapsTo (fun x => Circle.exp (√2 * Real.pi) * x) S S := by
  intro h
  obtain ⟨x,hx⟩ := hne
  let a := Circle.exp (√2 * Real.pi)
  have orbit (n : ℕ) : a ^ n * x ∈ S := by
    induction n with
    | zero => simpa using hx
    | succ n ih => rw [pow_succ',mul_assoc]; exact h ih
  haveI := hs.fintype
  apply not_injective_infinite_finite (fun n => (⟨_,orbit n⟩ : S))
  intro i j hij
  have he : a ^ i = a ^ j := mul_right_cancel (congrArg Subtype.val hij)
  have hm : Circle.exp (((i : ℝ) - j) * (√2 * Real.pi)) = 1 := by
    rw [sub_mul,Circle.exp_sub,Circle.exp_natCast_mul,Circle.exp_natCast_mul]
    exact div_eq_one.mpr he
  obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp hm
  by_contra hn
  apply irrational_sqrt_two.ne_rational (2*m) ((i : ℤ)-j)
  push_cast
  apply (eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hn))).mpr
  apply mul_right_cancel₀ Real.pi_ne_zero
  linarith [hm]
abbrev IrrationalTurnHasNoFiniteVertexSet := p180_l10

variable {V W U X Y Z : Type} {K : Supports V X} {L : Supports W Y} {M : Supports U Z}

theorem p180_l27 (K : Supports V X) (v : V) : stratum K (K.vertex v) = {K.vertex v} :=
  Set.ext fun x => ⟨fun h => K.unique x v (h.trans (K.point v)),fun h => by
    rw [mem_singleton_iff] at h; subst x; rfl⟩
abbrev PointStratum := @p180_l27

def definition_8_7 (K : Supports V X) (v : V) : Set X := {x | v ∈ K.face x}
abbrev Star := @definition_8_7

theorem figure_8_2 (K : Supports V X) (v : V) :
    Star K v = ⋃ x, ⋃ (_ : v ∈ K.face x), stratum K x := by
  ext x
  simp only [mem_iUnion]
  exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,h,e⟩ => show v ∈ K.face x from
    (show K.face x = K.face y from e).symm ▸ h⟩
abbrev UnionOfIncidentInteriors := @figure_8_2

theorem p181_l02 [TopologicalSpace X] [Finite V] (a : Realized K) (v : V) :
    IsOpen (Star K v) ∧ K.vertex v ∈ Star K v := by
  refine ⟨isClosed_compl_iff.mp ?_,show v ∈ K.face (K.vertex v) by simp [K.point]⟩
  let s := {t : Set V | (∃ x, K.face x = t) ∧ v ∉ t}
  have eq : (Star K v)ᶜ = ⋃ t ∈ s, {x | K.face x ⊆ t} := by
    ext x
    simp only [mem_iUnion,mem_setOf_eq]
    exact ⟨fun h => ⟨_,⟨⟨x,rfl⟩,h⟩,Subset.rfl⟩,fun ⟨_,h,e⟩ hv => h.2 (e hv)⟩
  rw [eq]
  apply s.toFinite.isClosed_biUnion
  rintro t ⟨⟨x,rfl⟩,_⟩
  rw [show {y | K.face y ⊆ K.face x} = closure (stratum K x) from
    Set.ext fun y => (a.incidence y x).symm]
  exact isClosed_closure
abbrev StarIsOpenNeighborhood := @p181_l02

theorem p181_l04 (v : V) (x : X) (h : (stratum K x ∩ Star K v).Nonempty) :
    stratum K x ⊆ Star K v := by
  obtain ⟨z,hz,hv⟩ := h
  intro y hy
  change v ∈ K.face z at hv
  change v ∈ K.face y
  rwa [(show K.face y = K.face x from hy),← (show K.face z = K.face x from hz)]
abbrev StarSaturatesInteriors := @p181_l04

lemma starsCover (K : Supports V X) : (⋃ v, Star K v) = univ :=
  eq_univ_of_forall fun x => mem_iUnion.mpr (K.inhabited x)

theorem exercise_8_4 [TopologicalSpace X] [Finite V] (a : Realized K) :
    (range (Star K)).Finite ∧ (∀ v, IsOpen (Star K v)) ∧ (⋃ v, Star K v) = univ :=
  ⟨finite_range _,fun v => (p181_l02 a v).1,starsCover K⟩
abbrev FiniteOpenStarCover := @exercise_8_4

theorem lemma_8_14 (K : Supports V X) (s : Set V) (h : s.Nonempty) :
    (∃ x, K.face x = s) ↔ (⋂ v ∈ s, Star K v).Nonempty := by
  simp only [Set.Nonempty,mem_iInter]
  exact ⟨fun ⟨x,e⟩ => ⟨x,fun v hv => show v ∈ K.face x by rwa [e]⟩,
    fun ⟨x,hx⟩ => K.lower x s (fun v hv => hx v hv) h⟩
abbrev FaceTestByStarIntersection := @lemma_8_14

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

def definition_8_8 (K : Supports V X) (L : Supports W Y) (f : X → Y) (g : V → W) :=
  Continuous f ∧ OnFaces K L g ∧ ∀ v, f '' Star K v ⊆ Star L (g v)
abbrev Approximates := @definition_8_8

variable {f : X → Y} {g h : V → W}

theorem p182_l08 (p : Approximates K L f g) (v : V) :
    g v ∈ L.face (f (K.vertex v)) :=
  p.2.2 v (mem_image_of_mem f (show v ∈ K.face (K.vertex v) by simp [K.point]))
abbrev ApproximatingVertexInCarrier := @p182_l08

theorem p182_l11 (p : Approximates K L f g) (x : X) :
    g '' K.face x ⊆ L.face (f x) := by
  rintro _ ⟨v,hv,rfl⟩
  exact p.2.2 v ⟨x,hv,rfl⟩
abbrev EntireImageFaceInCarrier := @p182_l11

theorem p184_l22 (hf : Continuous f) (sub : ∀ v, f '' Star K v ⊆ Star L (g v)) :
    Approximates K L f g := by
  refine ⟨hf,fun x => L.lower (f x) _ ?_ ((K.inhabited x).image g),sub⟩
  rintro _ ⟨v,hv,rfl⟩
  exact sub v ⟨x,hv,rfl⟩
abbrev ExtendStarSelection := @p184_l22

theorem p184_l27 (K : Supports V X) [Nonempty V] (y : Y) (u w : W)
    (hu : u ∈ L.face y) (hw : w ∈ L.face y) (hne : u ≠ w) :
    ∃ g h, g ≠ h ∧ Approximates K L (fun _ => y) g ∧ Approximates K L (fun _ => y) h := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => u,fun _ => w,fun e => hne (congrFun e v),
    p184_l22 continuous_const ?_,p184_l22 continuous_const ?_⟩
  · rintro _ _ ⟨_,_,rfl⟩; exact hu
  · rintro _ _ ⟨_,_,rfl⟩; exact hw
abbrev DistinctChoicesForConstantMap := @p184_l27

theorem exercise_8_9 (p : Approximates K L f g) (q : Approximates K L f h) (x : X) :
    ∃ y, L.face y = g '' K.face x ∪ h '' K.face x := by
  apply (lemma_8_14 L _ (((K.inhabited x).image g).mono subset_union_left)).mpr
  exact ⟨f x,mem_iInter.mpr fun _ => mem_iInter.mpr fun hv =>
    union_subset (p182_l11 p x) (p182_l11 q x) hv⟩
abbrev JointImageByIntersection := @exercise_8_9

theorem lemma_8_15 (p : Approximates K L f g) (q : Approximates K L f h) (x : X) :
    ∃ y, g '' K.face x ⊆ L.face y ∧ h '' K.face x ⊆ L.face y := by
  obtain ⟨y,hy⟩ := exercise_8_9 p q x
  exact ⟨y,by rw [hy]; exact ⟨subset_union_left,subset_union_right⟩⟩
abbrev ContiguousApproximants := @lemma_8_15

theorem exercise_8_11 {u : Y → Z} {v : W → U}
    (p : Approximates K L f g) (q : Approximates L M u v) :
    Approximates K M (u ∘ f) (v ∘ g) := by
  refine ⟨q.1.comp p.1,q.2.1.comp p.2.1,fun a => ?_⟩
  rw [Set.image_comp]
  exact (image_mono (p.2.2 a)).trans (q.2.2 _)
abbrev ComposeAtMatchingTriangulations := @exercise_8_11

end
end Kinsey.TopologyOfSurfaces.Chapter08
