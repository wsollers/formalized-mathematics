import Laures.ABasicCourseInTopology.Chapter09.BundleIsomorphisms
import Mathlib.Topology.PartitionOfUnity

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Module Submodule Set Topology InnerProductSpace
open scoped InnerProductSpace Classical

variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {m n k : ℕ}
variable {V W : B → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
  [TopologicalSpace (Σ b, V b)] [∀ b, AddCommGroup (W b)] [∀ b, Module ℝ (W b)]
  [TopologicalSpace (Σ b, W b)]

-- A continuous map from the total space, linear and injective on every fiber.
structure GaussMap (V : B → Type*) [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [TopologicalSpace (Σ b, V b)] (n : ℕ) where
  map : (b : B) → V b →ₗ[ℝ] Coord ℝ n
  injective : ∀ b, Function.Injective (map b)
  continuous : Continuous fun point : Σ b, V b => map point.1 point.2

namespace GaussMap

def plane (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n) (b : B) : Planes ℝ n k :=
  ⟨LinearMap.range (g.map b),(LinearMap.finrank_range_of_inj (g.injective b)).trans (bundleRank bundle b)⟩

lemma continuousPlane (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n) :
    Continuous (g.plane bundle) := by
  rw [continuous_iff_continuousAt]
  intro center
  obtain ⟨p,inside⟩ := frameCover bundle center
  refine ContinuousOn.continuousAt ?_ (p.isOpen.mem_nhds inside)
  rw [continuousOn_iff_continuous_restrict]
  let vectors (b : ↥p.region) (i : Fin k) : Coord ℝ n := g.map b.val (p.frame b.val i)
  have independent (b) : LinearIndependent ℝ (vectors b) :=
    (p.frame b.val).linearIndependent.map' (g.map b.val) (LinearMap.ker_eq_bot.mpr (g.injective b.val))
  have continuousVectors (i) : Continuous fun b => vectors b i := by
    have sections : Continuous fun b : ↥p.region => writeFrame V p.frame (b.val,Pi.single i (1:ℝ)) :=
      p.chart.2.comp_continuous (continuous_subtype_val.prodMk continuous_const) fun b => b.property
    refine (g.continuous.comp sections).congr fun b => ?_
    change g.map b.val ((p.frame b.val).equivFun.symm (Pi.single i (1:ℝ))) = g.map b.val (p.frame b.val i)
    congr 1
    simp [Basis.equivFun_symm_apply]
  let frames (b : ↥p.region) : Frame ℝ n k := ⟨_,gramSchmidtNormed_orthonormal (independent b)⟩
  have continuousFrames : Continuous frames := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    have orthogonal := continuousGramSchmidt vectors continuousVectors independent i
    exact (orthogonal.norm.inv₀ fun b => norm_ne_zero_iff.mpr
      (gramSchmidt_ne_zero i (independent b))).smul orthogonal
  refine ((p101_l04 (K := ℝ) (n := n) (k := k)).continuous.comp continuousFrames).congr fun b => ?_
  apply Subtype.ext
  change span ℝ (range (gramSchmidtNormed ℝ (vectors b))) = LinearMap.range (g.map b.val)
  rw [span_gramSchmidtNormed_range,span_gramSchmidt,LinearMap.range_eq_map,← (p.frame b.val).span_eq,
    Submodule.map_span,← range_comp]
  rfl

def classify (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n) : C(B,Planes ℝ n k) :=
  ⟨g.plane bundle,g.continuousPlane bundle⟩

lemma isomorphic (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n) :
    BundlesIsomorphic V (Pulled PlaneFiber (g.classify bundle)) := by
  refine isomorphicOfMap bundle (pulledBundle _ _ planeBundle (g.classify bundle).continuous)
    (fun b => LinearEquiv.ofInjective (g.map b) (g.injective b)) ?_
  refine intoPulled _ _ bundle.1 (continuous_induced_rng.mpr ?_)
  exact (((g.continuousPlane bundle).comp bundle.1).prodMk g.continuous).subtype_mk _

def ofMap (f : C(B,Planes ℝ n k)) : GaussMap (Pulled PlaneFiber f) n where
  map b := (f b).val.subtype
  injective b := (f b).val.injective_subtype
  continuous := (continuous_subtype_val.snd.comp tautologicalTotal.continuous).comp
    (continuousPulled PlaneFiber f).snd

def compose (e : (b : B) → V b ≃ₗ[ℝ] W b)
    (forward : Continuous fun point : Σ b, V b => (⟨point.1,e point.1 point.2⟩ : Σ b, W b))
    (g : GaussMap W n) : GaussMap V n where
  map b := g.map b ∘ₗ (e b).toLinearMap
  injective b := (g.injective b).comp (e b).injective
  continuous := g.continuous.comp forward

lemma classifyCompose (source : FixedRankVectorBundle V ℝ k) (target : FixedRankVectorBundle W ℝ k)
    (e : (b : B) → V b ≃ₗ[ℝ] W b)
    (forward : Continuous fun point : Σ b, V b => (⟨point.1,e point.1 point.2⟩ : Σ b, W b))
    (g : GaussMap W n) : (g.compose e forward).classify source = g.classify target := by
  ext1 b
  exact Subtype.ext (LinearMap.range_comp_of_range_eq_top _ (e b).range)

lemma classifyOfMap (f : C(B,Planes ℝ n k)) (bundle : FixedRankVectorBundle (Pulled PlaneFiber f) ℝ k) :
    (ofMap f).classify bundle = f := by
  ext1 b
  exact Subtype.ext (f b).val.range_subtype

end GaussMap

-- Place coordinates in selected slots of a larger space.
def spread (slots : Fin n ↪ Fin m) : Coord ℝ n →ₗ[ℝ] Coord ℝ m :=
  (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toLinearMap ∘ₗ
    LinearMap.funLeft ℝ ℝ id ∘ₗ Function.ExtendByZero.linearMap ℝ slots ∘ₗ
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

lemma spreadSlot (slots : Fin n ↪ Fin m) (x : Coord ℝ n) (i : Fin n) : spread slots x (slots i) = x i :=
  slots.injective.extend_apply _ _ _

lemma spreadOutside (slots : Fin n ↪ Fin m) (x : Coord ℝ n) (j : Fin m) (outside : j ∉ range slots) :
    spread slots x j = 0 :=
  Function.extend_apply' _ _ _ outside

lemma spreadInjective (slots : Fin n ↪ Fin m) : Function.Injective (spread slots) := by
  intro x y same
  ext i
  rw [← spreadSlot slots x i,same,spreadSlot]

namespace GaussMap

def spreadOut (slots : Fin n ↪ Fin m) (g : GaussMap V n) : GaussMap V m where
  map b := spread slots ∘ₗ g.map b
  injective b := (spreadInjective slots).comp (g.injective b)
  continuous := (spread slots).continuous_of_finiteDimensional.comp g.continuous

-- Gauss maps occupying separate slots are joined by the straight segment.
def segment {l : ℕ} (g : GaussMap V n) (h : GaussMap V m) (first : Fin n ↪ Fin l)
    (second : Fin m ↪ Fin l) (separate : Disjoint (range first) (range second)) :
    GaussMap (Pulled V (Prod.snd : unitInterval × B → B)) l where
  map point := (1-(point.1:ℝ)) • (spread first ∘ₗ g.map point.2) +
    (point.1:ℝ) • (spread second ∘ₗ h.map point.2)
  injective := by
    rintro ⟨t,b⟩
    rw [injective_iff_map_eq_zero]
    intro v zero
    have entry (j : Fin l) : (1-(t:ℝ)) * spread first (g.map b v) j +
        (t:ℝ) * spread second (h.map b v) j = 0 := congrArg (fun vector : Coord ℝ l => vector j) zero
    by_cases last : 1-(t:ℝ) = 0
    · apply (injective_iff_map_eq_zero (h.map b)).mp (h.injective b)
      ext i
      have value := entry (second i)
      have one : (t:ℝ) = 1 := by linarith
      rw [spreadSlot,last,one,zero_mul,zero_add,one_mul] at value
      exact value
    · apply (injective_iff_map_eq_zero (g.map b)).mp (g.injective b)
      ext i
      have value := entry (first i)
      rw [spreadSlot,spreadOutside second _ _ (disjoint_left.mp separate ⟨i,rfl⟩),mul_zero,add_zero] at value
      exact (mul_eq_zero.mp value).resolve_left last
  continuous := by
    have time : Continuous fun point : Σ a, Pulled V (Prod.snd : unitInterval × B → B) a =>
        (point.1.1:ℝ) := continuous_subtype_val.comp (continuousPulled V _).fst.fst
    have over := (continuousPulled V (Prod.snd : unitInterval × B → B)).snd
    exact ((continuous_const.sub time).smul ((g.spreadOut first).continuous.comp over)).add
      (time.smul ((h.spreadOut second).continuous.comp over))

lemma segmentHomotopic {l : ℕ} (bundle : FixedRankVectorBundle V ℝ k) (g : GaussMap V n)
    (h : GaussMap V m) (first : Fin n ↪ Fin l) (second : Fin m ↪ Fin l)
    (separate : Disjoint (range first) (range second)) :
    ((g.spreadOut first).classify bundle).Homotopic ((h.spreadOut second).classify bundle) := by
  let cylinder := pulledBundle V (Prod.snd : unitInterval × B → B) bundle continuous_snd
  refine ⟨⟨(g.segment h first second separate).classify cylinder,fun b => ?_,fun b => ?_⟩⟩
  · apply Subtype.ext
    change LinearMap.range ((1-((0:unitInterval):ℝ)) • (spread first ∘ₗ g.map b) +
      ((0:unitInterval):ℝ) • (spread second ∘ₗ h.map b)) = LinearMap.range (spread first ∘ₗ g.map b)
    simp
  · apply Subtype.ext
    change LinearMap.range ((1-((1:unitInterval):ℝ)) • (spread first ∘ₗ g.map b) +
      ((1:unitInterval):ℝ) • (spread second ∘ₗ h.map b)) = LinearMap.range (spread second ∘ₗ h.map b)
    simp

-- Weighted local coordinates over a finite cover separate vectors in every fiber.
theorem exists_of_compact [CompactSpace B] [T2Space B] (bundle : FixedRankVectorBundle V ℝ k) :
    ∃ n, Nonempty (GaussMap V n) := by
  choose p inside using frameCover bundle
  obtain ⟨centers,covers⟩ := CompactSpace.elim_nhds_subcover (fun b => (p b).region)
    fun b => (p b).isOpen.mem_nhds (inside b)
  obtain ⟨weight,subordinate⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set B)) isClosed_univ
    (fun b : ↥centers => (p b.val).region) (fun b => (p b.val).isOpen) (by
      intro b _
      have member : b ∈ ⋃ x ∈ centers, (p x).region := by rw [covers]; trivial
      obtain ⟨x,chosen,contains⟩ := mem_iUnion₂.mp member
      exact mem_iUnion.mpr ⟨⟨x,chosen⟩,contains⟩)
  let count := Fintype.card (↥centers × Fin k)
  let slot : ↥centers × Fin k ≃ Fin count := Fintype.equivFin _
  let coordinates (b : B) : V b →ₗ[ℝ] (Fin count → ℝ) := LinearMap.pi fun j =>
    weight (slot.symm j).1 b • (LinearMap.proj (slot.symm j).2 ∘ₗ
      ((p (slot.symm j).1.val).frame b).equivFun.toLinearMap)
  refine ⟨count,⟨⟨fun b => (WithLp.linearEquiv 2 ℝ (Fin count → ℝ)).symm.toLinearMap ∘ₗ coordinates b,
    fun b => (WithLp.linearEquiv 2 ℝ (Fin count → ℝ)).symm.injective.comp ?_,?_⟩⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro v zero
    obtain ⟨i,positive⟩ := weight.exists_pos (mem_univ b)
    apply ((p i.val).frame b).equivFun.injective
    rw [map_zero]
    funext j
    have entry := congrFun zero (slot (i,j))
    have entry : weight (slot.symm (slot (i,j))).1 b *
      ((p (slot.symm (slot (i,j))).1.val).frame b).equivFun v (slot.symm (slot (i,j))).2 = 0 := entry
    rw [slot.symm_apply_apply] at entry
    exact (mul_eq_zero.mp entry).resolve_left positive.ne'
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    let i := (slot.symm j).1
    change Continuous fun point : Σ b, V b => weight i point.1 *
      readFrame V (p i.val).frame point (slot.symm j).2
    apply continuous_of_tsupport
    intro point supported
    have contained : tsupport (fun point : Σ b, V b => weight i point.1 *
        readFrame V (p i.val).frame point (slot.symm j).2) ⊆ Sigma.fst ⁻¹' tsupport (weight i) := by
      refine closure_minimal (fun point nonzero => subset_closure fun zero => nonzero ?_)
        ((isClosed_tsupport _).preimage bundle.1)
      change weight i point.1 * _ = 0
      rw [zero,zero_mul]
    have region := subordinate i (contained supported)
    exact (((weight i).continuous.comp bundle.1).continuousAt).mul
      ((continuous_apply (slot.symm j).2).continuousAt.comp
        ((p i.val).chart.1.continuousAt (((p i.val).isOpen.preimage bundle.1).mem_nhds region)))

end GaussMap
end Laures.ABasicCourseInTopology.Chapter09
