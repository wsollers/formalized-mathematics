import Lebl.BasicAnalysis2.Chapter08.Derivative
import Lebl.BasicAnalysis2.Chapter08.NormExercises
import Lebl.BasicAnalysis1.Chapter05.Primitives

noncomputable section
namespace Lebl.BasicAnalysis2.Chapter09
open Set Filter Chapter08 Lebl.BasicAnalysis1.Chapter05
open scoped Topology
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b c d x y : ℝ}
  {γ β v : ℝ → V} {n : ℕ} {h : ℝ → ℝ}

def p071_l08 (γ v : ℝ → V) (a b : ℝ) :=
  (∀ t ∈ Icc a b, HasDerivWithinAt γ (v t) (Icc a b) t) ∧ ContinuousOn v (Icc a b)
abbrev Velocity := @p071_l08 -- 71:8-19 A continuous vector of relative derivatives, taken from inside the parameter interval.

theorem p071_l11 (t : ℝ) (w : V) :
    HasDerivWithinAt γ w (Icc a b) t ↔
      Tendsto (fun u => ‖γ u-γ t-(u-t) • w‖ / |u-t|) (𝓝[Icc a b] t) (𝓝 0) := by
  simp only [hasDerivWithinAt_iff_tendsto,Real.norm_eq_abs,div_eq_inv_mul]
abbrev RelativeVelocityLimit := @p071_l11 -- 71:10-15 Normalize the displacement error by the absolute time increment within the parameter interval.

theorem vectorWithin {γ : ℝ → E n} {v : E n} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt γ v s t ↔ ∀ i, HasDerivWithinAt (fun u => γ u i) (v i) s t := by
  simp only [hasDerivWithinAt_iff_hasFDerivWithinAt,hasFDerivWithinAt_piLp]
  apply forall_congr'
  intro i
  rfl

theorem continuousCoords {α : Type*} [TopologicalSpace α] {s : Set α} {f : α → E n} :
    ContinuousOn f s ↔ ∀ i, ContinuousOn (fun z => f z i) s := by
  constructor
  · exact fun c i => (coord i).continuous.comp_continuousOn c
  intro c
  rw [continuousOn_iff_continuous_restrict]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun i => (c i).restrict)

theorem p071_l19 (γ v : ℝ → E n) :
    Velocity γ v a b ↔ ∀ i, COne (fun t => γ t i) (fun t => v t i) a b := by
  unfold Velocity p071_l08 COne p203_l60 Lebl.BasicAnalysis1.Chapter04.DerivativesOn
  simp only [vectorWithin,continuousCoords]
  grind
abbrev ComponentwiseVelocity := @p071_l19 -- 71:19-20 Component C¹ data are equivalent to a continuous vector derivative.

abbrev p071_l21 := @Chapter08.exercise_8_2_6_a
abbrev VelocityOperatorNorm := @p071_l21 -- 71:21-29 The one-column operator has the Euclidean speed as its norm.

def definition_9_2_1 (γ : ℝ → V) (a b : ℝ) :=
  a < b ∧ ∃ v, Velocity γ v a b ∧ ∀ t ∈ Icc a b, v t ≠ 0
abbrev Regular := @definition_9_2_1 -- 71:30-33 A regular piece has a continuous nonzero velocity even at its ends.

def GoodCuts (γ : ℝ → V) (a b : ℝ) (s : Set ℝ) :=
  ∀ x y, a ≤ x → x < y → y ≤ b → (∀ t ∈ Ioo x y, t ∉ s) → Regular γ x y

def p071_l34 (γ : ℝ → V) (a b : ℝ) :=
  a < b ∧ ∃ s : Set ℝ, s.Finite ∧ GoodCuts γ a b s
abbrev Pieces := @p071_l34 -- 71:34-36 Finite break set; every positive closed subinterval avoiding breaks in its interior is regular.

def p071_l37 (γ : ℝ → V) (a b : ℝ) := γ a = γ b
abbrev ClosedPath := @p071_l37 -- 71:37-37 A closed traversal has identical endpoints.

def p071_l38 (γ : ℝ → V) (a b : ℝ) :=
  InjOn γ (Icc a b) ∨ InjOn γ (Ico a b) ∧ ClosedPath γ a b
abbrev SimplePath := @p071_l38 -- 71:38-39 No repeated value except a possible return at the last parameter.

abbrev p072_l12 (γ : ℝ → V) (a b : ℝ) := γ '' Icc a b
abbrev Trace := @p072_l12 -- 72:12-15 The trace is an image set, not a parametrized object.

theorem Regular.restrict (k : Regular γ a b) (l : a ≤ x) (e : x < y) (r : y ≤ b) :
    Regular γ x y := by
  obtain ⟨_,v,⟨j,c⟩,w⟩ := k
  have m := Icc_subset_Icc l r
  exact ⟨e,v,⟨fun t ht => (j t (m ht)).mono m,c.mono m⟩,fun t ht => w t (m ht)⟩

theorem Regular.pieces (k : Regular γ a b) : Pieces γ a b :=
  ⟨k.1,∅,finite_empty,fun _ _ l e r _ => k.restrict l e r⟩

theorem Pieces.restrict (k : Pieces γ a b) (l : a ≤ x) (e : x < y) (r : y ≤ b) :
    Pieces γ x y := by
  obtain ⟨_,s,i,j⟩ := k
  exact ⟨e,s,i,fun u v p q t => j u v (l.trans p) q (t.trans r)⟩

theorem Pieces.join (k : Pieces γ a b) (l : Pieces γ b c) : Pieces γ a c := by
  obtain ⟨p,s,i,j⟩ := k
  obtain ⟨q,t,u,w⟩ := l
  refine ⟨p.trans q,insert b (s ∪ t),(i.union u).insert _,fun x y l e r m => ?_⟩
  by_cases z : y ≤ b
  · exact j _ _ l e z fun a ha h => m _ ha (.inr (.inl h))
  have v : b ≤ x := le_of_not_gt fun h => m b ⟨h,lt_of_not_ge z⟩ (mem_insert ..)
  exact w _ _ v e r fun a ha h => m _ ha (.inr (.inr h))

theorem Pieces.congr (k : Pieces γ a b) (e : EqOn β γ (Icc a b)) : Pieces β a b := by
  obtain ⟨p,s,i,j⟩ := k
  refine ⟨p,s,i,fun x y l m r w => ?_⟩
  obtain ⟨_,v,⟨d,c⟩,z⟩ := j x y l m r w
  exact ⟨m,v,⟨fun t ht => (d t ht).congr_of_mem (fun _ h => e (Icc_subset_Icc l r h)) ht,c⟩,z⟩

theorem cutInduction {P : ℝ → ℝ → Prop} (p : a < b) {s : Set ℝ} (hs : s.Finite)
    (join : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z)
    (base : ∀ x y, a ≤ x → x < y → y ≤ b → (∀ t ∈ Ioo x y, t ∉ s) → P x y) : P a b := by
  refine finiteCuts (P := fun x y => x < y → P x y) p.le hs ?_
    (fun x y l _ r w e => base x y l e r w) p
  intro x y z l i j r u v e
  rcases i.eq_or_lt with h|h
  · subst x; exact v e
  rcases j.eq_or_lt with k|k
  · subst z; exact u h
  exact join x y z l h k r (u h) (v k)

theorem Pieces.induct {P : ℝ → ℝ → Prop} (k : Pieces γ a b)
    (join : ∀ x y z, a ≤ x → x < y → y < z → z ≤ b → P x y → P y z → P x z)
    (base : ∀ x y, a ≤ x → y ≤ b → Regular γ x y → P x y) : P a b := by
  obtain ⟨p,s,i,j⟩ := k
  exact cutInduction p i join fun x y l e r m => base x y l r (j x y l e r m)

theorem exercise_9_2_1 (k : Pieces γ a b) : ContinuousOn γ (Icc a b) := by
  refine k.induct (P := fun x y => ContinuousOn γ (Icc x y)) ?_ ?_
  · intro x y z _ _ _ _ u v
    exact (u.union_of_isClosed v isClosed_Icc isClosed_Icc).mono
      fun t h => (le_total t y).imp (fun j => ⟨h.1,j⟩) (fun j => ⟨j,h.2⟩)
  · rintro x y _ _ ⟨_,v,⟨d,_⟩,_⟩ t ht
    exact (d t ht).continuousWithinAt
abbrev PiecewisePathContinuous := @exercise_9_2_1 -- 80:82-83 Closed pieces agree at their shared endpoints, so their union is continuous.

def definition_9_2_5 (h : ℝ → ℝ) (c d a b : ℝ) :=
  Regular h c d ∧ BijOn h (Icc c d) (Icc a b)
abbrev SmoothChange := definition_9_2_5 -- 73:27-29 A regular scalar bijection acts on smooth paths by precomposition.

def p073_l30 (h : ℝ → ℝ) (c d a b : ℝ) :=
  Pieces h c d ∧ BijOn h (Icc c d) (Icc a b)
abbrev Change := p073_l30 -- 73:30-32 Each side of each break of the bijection has nonzero velocity.

abbrev p073_l33 (h : ℝ → ℝ) (c d : ℝ) := StrictMonoOn h (Icc c d)
abbrev Preserves := p073_l33 -- 73:33-34 Strict increase preserves orientation; its negation reverses it.

theorem p073_l35 (k : Change h c d a b) (γ : ℝ → V) :
    Trace (γ ∘ h) c d = Trace γ a b := by
  unfold Trace p072_l12
  rw [image_comp,k.2.image_eq]
abbrev SameTrace := @p073_l35 -- 73:35-37 Surjectivity removes the inner map from the image.

theorem p073_l41 (k : Change h c d a b) :
    StrictMonoOn h (Icc c d) ∨ StrictAntiOn h (Icc c d) :=
  (exercise_9_2_1 k.1).strictMonoOn_of_injOn_Icc' k.1.1.le k.2.injOn
abbrev OrientationDichotomy := @p073_l41 -- 73:38-41 Continuity and injectivity on an interval force one strict order direction.

theorem p073_l42 {v : ℝ → ℝ} (p : x < y) (j : Velocity h v x y)
    (nz : ∀ t ∈ Icc x y, v t ≠ 0) (t) (ht : t ∈ Icc x y) :
    (StrictMonoOn h (Icc x y) → 0 < v t) ∧ (StrictAntiOn h (Icc x y) → v t < 0) := by
  have e := (j.1 t ht).derivWithin (uniqueDiffOn_Icc p t ht)
  exact ⟨fun i => lt_of_le_of_ne (e ▸ i.monotoneOn.derivWithin_nonneg) (nz t ht).symm,
    fun i => lt_of_le_of_ne (e ▸ i.antitoneOn.derivWithin_nonpos) (nz t ht)⟩
abbrev VelocitySign := @p073_l42 -- 73:42-44 On each closed piece the derivative has the strict sign of the orientation.

theorem endpoints (k : Change h c d a b) (p : a < b) :
    (Preserves h c d → h c = a ∧ h d = b) ∧
    (¬Preserves h c d → StrictAntiOn h (Icc c d) ∧ h c = b ∧ h d = a) := by
  have l := left_mem_Icc.mpr k.1.1.le
  have r := right_mem_Icc.mpr k.1.1.le
  obtain ⟨u,hu,e⟩ := k.2.surjOn (left_mem_Icc.mpr p.le)
  obtain ⟨v,hv,f⟩ := k.2.surjOn (right_mem_Icc.mpr p.le)
  constructor
  · intro i
    exact ⟨le_antisymm ((i.monotoneOn l hu hu.1).trans_eq e) (k.2.mapsTo l).1,
      le_antisymm (k.2.mapsTo r).2 (f.symm.trans_le (i.monotoneOn hv r hv.2))⟩
  · intro i
    have j := (p073_l41 k).resolve_left i
    exact ⟨j,le_antisymm (k.2.mapsTo l).2 (f.symm.trans_le (j.antitoneOn l hv hv.1)),
      le_antisymm ((j.antitoneOn hu r hu.2).trans_eq e) (k.2.mapsTo r).1⟩

end Lebl.BasicAnalysis2.Chapter09
