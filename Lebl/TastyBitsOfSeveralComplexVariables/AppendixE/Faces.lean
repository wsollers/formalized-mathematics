import Lebl.TastyBitsOfSeveralComplexVariables.AppendixE.Exposed
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
open Set Filter InnerProductSpace
open scoped Topology InnerProductSpace

private lemma strictInterior {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : StrongDual ℝ F} (ne : L ≠ 0) {s : Set F} {b : ℝ}
    (bound : ∀ y ∈ s, L y ≤ b) {x : F} (hx : x ∈ interior s) : L x < b := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < L z := by
    by_contra! h
    apply ne
    ext z
    exact le_antisymm (h z) (by simpa using h (-z))
  have t : Tendsto (fun r : ℝ => x + r • z) (𝓝[>] 0) (𝓝 x) := by
    have a : Continuous (fun r : ℝ => x + r • z) := by fun_prop
    simpa using (a.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have pos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,m⟩ := (pos.and
    (t.eventually (mem_interior_iff_mem_nhds.mp hx : ∀ᶠ y in 𝓝 x, y ∈ s))).exists
  have e := bound _ m
  rw [map_add,map_smul,smul_eq_mul] at e
  exact (lt_add_of_pos_right _ (mul_pos (show 0 < r from hr) hz)).trans_le e

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {S : Set E} {p : E}

-- Pull a set back along an affine retraction. Relative neighborhoods
-- then become actual neighborhoods, without changing values on the span.
private def retract (S : Set E) (p x : E) :=
  p + (affineSpan ℝ S).direction.starProjection (-p + x)

private lemma retract_eq (hp : p ∈ S) {x} (hx : x ∈ affineSpan ℝ S) : retract S p x = x := by
  have m : -p + x ∈ (affineSpan ℝ S).direction := by
    rw [add_comm,← sub_eq_add_neg]
    exact AffineSubspace.vsub_mem_direction hx (subset_affineSpan _ _ hp)
  rw [retract,Submodule.starProjection_eq_self_iff.mpr m]
  abel

private lemma retract_interior (hp : p ∈ intrinsicInterior ℝ S) :
    p ∈ interior (retract S p ⁻¹' S) := by
  obtain ⟨y,hy,rfl⟩ := mem_intrinsicInterior.mp hp
  let P : E → affineSpan ℝ S := fun z => ⟨retract S y z, by
    rw [retract,add_comm]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (Submodule.starProjection_apply_mem _ _) y.property⟩
  have e : P y = y := Subtype.ext (retract_eq (S := S) (p := y.val) (interior_subset hy : y ∈ Subtype.val ⁻¹' S) y.property)
  have c : Continuous P := by
    apply Continuous.subtype_mk
    unfold retract
    fun_prop
  exact preimage_interior_subset_interior_preimage c
    (show P y ∈ interior ((↑) ⁻¹' S : Set (affineSpan ℝ S)) by rwa [e])

-- A point omitted by the ordinary convex hull belongs to a proper
-- exposed face. The closed-hull version of Krein–Milman suffices here.
private lemma smallerFace (k : IsCompact S) (c : Convex ℝ S) (hp : p ∈ S)
    (miss : p ∉ convexHull ℝ (S.extremePoints ℝ)) :
    ∃ T, IsExposed ℝ S T ∧ p ∈ T ∧
      Module.finrank ℝ (affineSpan ℝ T).direction < Module.finrank ℝ (affineSpan ℝ S).direction := by
  let B := convexHull ℝ (S.extremePoints ℝ)
  have cb : Convex ℝ B := convex_convexHull _ _
  have cl : closure B = S := closure_convexHull_extremePoints k c
  have nb : B.Nonempty := closure_nonempty_iff.mp (cl.symm ▸ (show S.Nonempty from ⟨p,hp⟩))
  obtain ⟨y,hy⟩ := nb.intrinsicInterior cb
  let G := retract B y ⁻¹' B
  have cg : Convex ℝ G :=
    ((cb.translate_preimage_right y).linear_preimage
      (affineSpan ℝ B).direction.starProjection.toLinearMap).translate_preimage_right (-y)
  have same {x} (hx : x ∈ S) : retract B y x = x :=
    retract_eq (intrinsicInterior_subset hy)
      (closure_minimal (subset_affineSpan ℝ B) (affineSpan ℝ B).closed_of_finiteDimensional
        (cl.symm ▸ hx : x ∈ closure B))
  have ip : p ∉ interior G := fun h =>
    miss (same hp ▸ (show retract B y p ∈ B from (interior_subset h : p ∈ G)))
  obtain ⟨L,n,h⟩ := geometric_hahn_banach_of_nonempty_interior_point cg ip ⟨y,retract_interior hy⟩
  have le (x) (hx : x ∈ S) : L x ≤ L p := by
    refine closure_minimal (s := B) (t := {z | L z ≤ L p}) ?_ (isClosed_le L.continuous continuous_const)
      (cl.symm ▸ hx : x ∈ closure B)
    intro z hz
    apply h
    change retract B y z ∈ B
    rw [same (cl ▸ (subset_closure hz : z ∈ closure B))]
    exact hz
  let T := {x ∈ S | ∀ z ∈ S, L z ≤ L x}
  have face : IsExposed ℝ S T := fun _ => ⟨L,rfl⟩
  have tp : p ∈ T := ⟨hp,le⟩
  have lower : affineSpan ℝ T ≤ AffineSubspace.mk' p (LinearMap.ker L.toLinearMap) := by
    apply affineSpan_le.mpr
    intro x hx
    change L (x - p) = 0
    rw [map_sub, (le x hx.1).antisymm (hx.2 p hp),sub_self]
  have lt : affineSpan ℝ T < affineSpan ℝ S := by
    refine lt_of_le_not_ge (affineSpan_mono _ face.subset) fun rev => ?_
    have ys : y ∈ S := cl ▸ (subset_closure (intrinsicInterior_subset hy) : y ∈ closure B)
    have v := AffineSubspace.mem_mk'.mp (lower (rev (subset_affineSpan ℝ S ys)))
    change L (y - p) = 0 at v
    rw [map_sub,sub_eq_zero] at v
    exact (strictInterior n h (retract_interior hy)).ne v
  exact ⟨T,face,tp,Submodule.finrank_lt_finrank_of_lt
    (AffineSubspace.direction_lt_of_nonempty lt ⟨p,subset_affineSpan _ _ tp⟩)⟩

theorem theorem_E_2_5 (k : IsCompact S) (c : Convex ℝ S) :
    S = convexHull ℝ (S.extremePoints ℝ) := by
  suffices aux : ∀ n : ℕ, ∀ T : Set E, IsCompact T → Convex ℝ T →
      Module.finrank ℝ (affineSpan ℝ T).direction ≤ n → T ⊆ convexHull ℝ (T.extremePoints ℝ) from
    (aux _ S k c le_rfl).antisymm (convexHull_min extremePoints_subset c)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro T kt ct hn x hx
    by_contra miss
    obtain ⟨F,face,xf,lt⟩ := smallerFace kt ct hx miss
    exact miss (convexHull_mono face.isExtreme.extremePoints_subset_extremePoints
      (ih _ (lt.trans_le hn) F (face.isCompact kt) (face.convex ct) le_rfl xf))
abbrev CompactConvexHullOfExtremePoints := @theorem_E_2_5

variable {f : E → ℝ}

theorem p234_l14 (c : Convex ℝ S) : ConvexOn ℝ S f ↔
    ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Icc (0 : ℝ) 1,
      f ((1-t) • x + t • y) ≤ (1-t) * f x + t * f y := by
  constructor
  · exact fun h _ hx _ hy _ ht => h.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  · refine fun h => ⟨c,?_⟩
    intro x hx y hy a b ha hb e
    rw [show a = 1 - b by linarith]
    exact h x hx y hy b ⟨hb,by linarith⟩
abbrev ConvexFunctionByChords := @p234_l14

def p234_l19 (S : Set E) (f : E → ℝ) : Set (E × ℝ) := {z | z.1 ∈ S ∧ f z.1 ≤ z.2}
abbrev Epigraph := @p234_l19

theorem p234_l20 : ConvexOn ℝ S f ↔ Convex ℝ (Epigraph S f) := convexOn_iff_convex_epigraph
abbrev ConvexEpigraphCriterion := @p234_l20

theorem p234_l29 :
    ConvexOn ℝ univ (fun x : ℝ => |x|) ∧
    ∃ g h : ℝ → ℝ, g ≠ h ∧ g 0 = |(0 : ℝ)| ∧ h 0 = |(0 : ℝ)| ∧
      (∀ x, g x ≤ |x| ∧ h x ≤ |x|) ∧
      (∀ x, g x = p233_l54 1 0 x) ∧ ∀ x, h x = p233_l54 (-1) 0 x := by
  refine ⟨by
      change ConvexOn ℝ univ (norm : ℝ → ℝ)
      exact convexOn_norm convex_univ,
    id,Neg.neg,fun e => ?_,by simp,by simp,fun x => ⟨le_abs_self _,neg_le_abs _⟩,
    by simp [p233_l54],by simp [p233_l54]⟩
  have h := congrFun e 1
  norm_num at h
abbrev TwoTangentsToAbsoluteValue := p234_l29

theorem proposition_E_2_6 (c : ConvexOn ℝ S f) (hp : p ∈ interior S) :
    ∃ a b, (∀ x ∈ S, p233_l54 a b x ≤ f x) ∧ p233_l54 a b p = f p := by
  let G := Epigraph S f
  have m : p ∈ S := interior_subset hp
  have out : (p,f p) ∉ interior G := by
    intro h
    have e : (fun t : ℝ => (p,t)) ⁻¹' G = Ici (f p) := by ext; simp [G,Epigraph,p234_l19,m]
    have u : f p ∈ interior ((fun t : ℝ => (p,t)) ⁻¹' G) :=
      preimage_interior_subset_interior_preimage (by fun_prop) h
    rw [e,interior_Ici] at u
    exact lt_irrefl (f p) u
  have hit : (p,f p + 1) ∈ interior G := by
    have a := c.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hp)
    have l : ContinuousAt (fun z : E × ℝ => f z.1) (p,f p+1) := a.comp continuousAt_fst
    have r : ContinuousAt (fun z : E × ℝ => z.2) (p,f p+1) := continuousAt_snd
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
      (mem_interior_iff_mem_nhds.mp hp),l.eventually_lt r (lt_add_one _)] with z hz hu
    exact ⟨hz,hu.le⟩
  obtain ⟨L,n,h⟩ := geometric_hahn_banach_of_nonempty_interior_point c.convex_epigraph out
    ⟨_,hit⟩
  let M := L.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let d := -L (0,1)
  have split (x : E) (t : ℝ) : L (x,t) = M x - d*t := by
    rw [show (x,t) = (x,0) + t • ((0,1) : E × ℝ) by simp,map_add,map_smul,smul_eq_mul]
    change L (x,0) + t * L (0,1) = L (x,0) - -L (0,1)*t
    ring
  have pos : 0 < d := by
    have u := strictInterior n h hit
    rw [split,split] at u
    linarith
  let a := (toDual ℝ E).symm (d⁻¹ • M)
  have val (x : E) : ⟪a,x⟫_ℝ = M x / d := by
    rw [show a = (toDual ℝ E).symm (d⁻¹ • M) from rfl,toDual_symm_apply]
    exact (div_eq_inv_mul _ _).symm
  refine ⟨a,f p - M p / d,fun x hx => ?_,by rw [p233_l54,val]; ring⟩
  have u := h (x,f x) ⟨hx,le_rfl⟩
  rw [split,split] at u
  rw [p233_l54,val]
  have v : (M x - M p) / d ≤ f x - f p := (div_le_iff₀ pos).mpr (by linarith)
  rw [sub_div] at v
  linarith
abbrev AffineSupportAtInteriorPoint := @proposition_E_2_6

theorem p234_l34 (S : Set E) : intrinsicInterior ℝ S =
    (↑) '' interior ((↑) ⁻¹' S : Set (affineSpan ℝ S)) := rfl
abbrev RelativeInterior := @p234_l34

theorem p234_l35 (c : ConvexOn ℝ S f) (hp : p ∈ intrinsicInterior ℝ S) :
    ∃ a b, (∀ x ∈ S, p233_l54 a b x ≤ f x) ∧ p233_l54 a b p = f p := by
  have cv : ConvexOn ℝ (retract S p ⁻¹' S) (f ∘ retract S p) :=
    ((c.translate_right p).comp_linearMap
      (affineSpan ℝ S).direction.starProjection.toLinearMap).translate_right (-p)
  obtain ⟨a,b,h,e⟩ := proposition_E_2_6 cv (retract_interior hp)
  have fix {x} (hx : x ∈ S) := retract_eq (intrinsicInterior_subset hp) (subset_affineSpan ℝ S hx)
  refine ⟨a,b,fun x hx => ?_,by simpa [fix (intrinsicInterior_subset hp)] using e⟩
  have v : x ∈ retract S p ⁻¹' S := by change retract S p x ∈ S; rwa [fix hx]
  simpa [fix hx] using h x v
abbrev RelativeAffineSupport := @p234_l35

theorem p234_l37 (c : ConvexOn ℝ S f) (hp : p ∈ intrinsicInterior ℝ S) :
    f p = sSup {r | ∃ a b, (∀ x ∈ S, p233_l54 a b x ≤ f x) ∧ p233_l54 a b p = r} := by
  obtain ⟨a,b,h,e⟩ := p234_l35 c hp
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨a,b,h,e⟩,?_⟩
  rintro _ ⟨u,v,l,rfl⟩
  exact l p (intrinsicInterior_subset hp)
abbrev SupremumOfAffineMinorants := @p234_l37

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixE
