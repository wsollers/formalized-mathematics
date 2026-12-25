import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.StokesPartition

/-!
## The integral of an intrinsic top form, pp. 218, 221 and 224

In degree equal to the dimension, change of variables multiplies
the coefficient by the determinant of the transition derivative.
To compare two decompositions over an oriented atlas, localize both
by one smooth partition. After changing charts, sum all contributions
inside each partition window. The result depends only on the form.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic FaceStokes AtlasChange
open scoped ContDiff Topology
variable {n k : ℕ} {M K : Set (R n)} {a : Orientation M k}

namespace Intrinsic

lemma transformTop (u : Fiber k k) (L : R k →L[ℝ] R k) :
    u (L ∘ axes k) = L.det • u (axes k) := by
  have real (f : ℂ →ₗ[ℝ] ℝ) :
      f (u (L ∘ axes k)) = f (L.det • u (axes k)) := by
    let b := Pi.basisFun ℝ (Fin k)
    let g := f.compAlternatingMap u.toAlternatingMap
    have basis : axes k = ⇑b := by funext i; simp [b, axes]
    rw [basis, map_smul, smul_eq_mul]
    change g (L.toLinearMap ∘ b) = LinearMap.det L.toLinearMap * g b
    conv_lhs => rw [g.eq_smul_basis_det b]
    rw [AlternatingMap.smul_apply, Module.Basis.det_comp, Module.Basis.det_self,
      mul_one, smul_eq_mul, mul_comm]
  exact Complex.ext (real Complex.reLm) (real Complex.imLm)

/-- Evaluation on the ordered coordinate frame is linear in the form. -/
def top (c : Patch M k) (x : R k) : forms M k k →ₗ[ℝ] ℂ where
  toFun u := u.val c x (axes k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def patchValue (c : Patch M k) (u : forms M k k) := ∫ x in source c, top c x u

lemma chartChange (u : forms M k k) (c d : Patch M k) (pos : positive c d) :
    ∫ x in Overlap c d, top c x u = ∫ y in Overlap d c, top d y u := by
  have derivative : ∀ x ∈ Overlap c d, HasFDerivWithinAt (Transition c d)
      (transitionDerivative c d x) (Overlap c d) x := fun x hx =>
    ((p218_l35 c d x hx).differentiableWithinAt (by simp)).hasFDerivWithinAt
  rw [← imageOverlap c d, integral_image_eq_integral_abs_det_fderiv_smul volume
    (measurableOverlap c d) derivative (inverseOverlap c d).injOn]
  apply setIntegral_congr_fun (measurableOverlap c d)
  intro x hx
  have sign : 0 < (transitionDerivative c d x).det := pos x hx
  dsimp only
  rw [abs_of_pos sign]
  change u.val c x (axes k) = _
  rw [u.property.2.2 c d x hx]
  exact transformTop _ _

def compactIn (u : forms M k k) (c : Patch M k) :=
  ∃ K, IsCompact K ∧ K ⊆ M ∩ c.W ∧ supportedIn u K

lemma compactIn.integrable {u : forms M k k} {c : Patch M k} (h : compactIn u c) :
    IntegrableOn (fun x => top c x u) (source c) := by
  obtain ⟨K, compact, sub, loc⟩ := h
  have image := compact.image_of_continuousOn (c.backCont.mono sub)
  have inside : c.back '' K ⊆ source c := image_subset_iff.mpr fun _ hp => c.onto (sub hp)
  have cont : ContinuousOn (fun x => top c x u) (source c) :=
    (ContinuousAlternatingMap.apply ℝ (R k) ℂ (axes k)).continuous.comp_continuousOn
      (smoothComponent u c).continuousOn
  refine ((cont.mono inside).integrableOn_compact image).of_forall_sdiff_eq_zero
    (source_measurable c) ?_
  intro x hx
  have outside : c.φ x ∉ K := fun hp => hx.2 ⟨_, hp, c.left hx.1⟩
  change u.val c x (axes k) = 0
  rw [loc c x hx.1 outside]
  rfl

lemma overlapValue {u : forms M k k} (c : Patch M k) {d : Patch M k} (h : compactIn u d) :
    patchValue c u = ∫ x in Overlap c d, top c x u := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (source_measurable c)
    (show Overlap c d ⊆ source c from inter_subset_left)
  obtain ⟨K, _, sub, loc⟩ := h
  intro x hx
  have outside : c.φ x ∉ K := fun hp => hx.2 ⟨hx.1, sub hp⟩
  change u.val c x (axes k) = 0
  rw [loc c x hx.1 outside]
  rfl

lemma patchChange {u : forms M k k} {c d : Patch M k} (pos : positive c d)
    (hc : compactIn u c) (hd : compactIn u d) : patchValue c u = patchValue d u := by
  rw [overlapValue c hd, overlapValue d hc, chartChange u c d pos]

lemma compactIn.part {u : forms M k k} {c : Patch M k} (h : compactIn u c)
    (P : WeightCover a) (i : a.atlas) : compactIn (P.part u i) c := by
  obtain ⟨K, compact, sub, loc⟩ := h
  refine ⟨K, compact, sub, ?_⟩
  intro d x hx outside
  change P.weight i (d.φ x) • u.val d x = 0
  rw [loc d x hx outside]
  ext
  simp

lemma WeightCover.compactPart (P : WeightCover a) (compact : IsCompact M) (u : forms M k k)
    (i : a.atlas) : compactIn (P.part u i) i.val :=
  ⟨P.block i, P.compactBlock compact i, P.inChart i, P.localized u i⟩

variable {ι : Type}

lemma patchSum (c : Patch M k) (I : Finset ι) (u : ι → forms M k k)
    (loc : ∀ i ∈ I, compactIn (u i) c) :
    patchValue c (∑ i ∈ I, u i) = ∑ i ∈ I, patchValue c (u i) := by
  unfold patchValue
  simp_rw [map_sum]
  exact integral_finsetSum _ (fun i hi => (loc i hi).integrable)

lemma WeightCover.partSum (P : WeightCover a) (j : a.atlas) (I : Finset ι)
    (u : ι → forms M k k) : P.part (∑ i ∈ I, u i) j = ∑ i ∈ I, P.part (u i) j := by
  apply Subtype.ext
  funext c x
  change P.weight j (c.φ x) • (∑ i ∈ I, u i).val c x = _
  rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, Finset.smul_sum,
    Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply]
  rfl

/-- A finite decomposition into forms compactly supported within
oriented charts. The decomposition can arise from a partition of
unity or by differentiating each summand in a decomposition. -/
def HasTopIntegral (a : Orientation M k) (u : forms M k k) (z : ℂ) :=
  ∃ (ι : Type) (I : Finset ι) (chart : ι → Patch M k) (v : ι → forms M k k),
    (∀ i ∈ I, chart i ∈ a.atlas ∧ compactIn (v i) (chart i)) ∧
    (∑ i ∈ I, v i) = u ∧ (∑ i ∈ I, patchValue (chart i) (v i)) = z

def WeightCover.integral (P : WeightCover a) (u : forms M k k) :=
  ∑ j ∈ P.indices, patchValue j.val (P.part u j)

lemma WeightCover.hasIntegral (P : WeightCover a) (compact : IsCompact M) (u : forms M k k) :
    HasTopIntegral a u (P.integral u) :=
  ⟨a.atlas, P.indices, Subtype.val, P.part u,
    fun j _ => ⟨j.property, P.compactPart compact u j⟩, P.sumParts u, rfl⟩

/-- Refine each piece with the same smooth weights. Pass to the
weight's chart and sum all contributions there. -/
lemma HasTopIntegral.equal {b : Orientation M k} {u : forms M k k} {z : ℂ}
    (h : HasTopIntegral a u z) (P : WeightCover b) (compact : IsCompact M)
    (agree : ∀ c ∈ a.atlas, ∀ d ∈ b.atlas, positive c d) : z = P.integral u := by
  obtain ⟨ι, I, c, v, loc, rfl, rfl⟩ := h
  calc
    _ = ∑ i ∈ I, ∑ j ∈ P.indices, patchValue (c i) (P.part (v i) j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← patchSum (c i) P.indices (P.part (v i))
        (fun j _ => (loc i hi).2.part P j), P.sumParts]
    _ = ∑ i ∈ I, ∑ j ∈ P.indices, patchValue j.val (P.part (v i) j) := by
      refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j _ => ?_
      exact patchChange (agree _ (loc i hi).1 _ j.property)
        ((loc i hi).2.part P j) (P.compactPart compact (v i) j)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [P.partSum]
      exact (patchSum j.val I _ (fun i _ => P.compactPart compact (v i) j)).symm

lemma HasTopIntegral.unique {a b : Orientation M k} {u : forms M k k} {z y : ℂ}
    (h : HasTopIntegral a u z) (g : HasTopIntegral b u y) (compact : IsCompact M)
    (agree : ∀ c ∈ a.atlas, ∀ d ∈ b.atlas, positive c d) : z = y := by
  obtain ⟨P⟩ := existsWeights b compact
  exact (h.equal P compact agree).trans (g.equal P compact b.compatible).symm

end Intrinsic

/-- For Stokes' theorem, the sum of the integrals of the differentiated
pieces represents the intrinsic integral of the exterior derivative. -/
lemma interiorSumIntegral {a : Orientation M (k + 1)} (P : WeightCover a)
    (compact : IsCompact M) (w : forms M (k + 1) k) :
    HasTopIntegral a (Intrinsic.differential M (k + 1) k w) (interiorSum P w) := by
  refine ⟨a.atlas, P.indices, Subtype.val,
    fun i => Intrinsic.differential M (k + 1) k (P.part w i), ?_, P.sumDifferentials w, rfl⟩
  intro i _
  have small := P.compactBlock compact i
  exact ⟨i.property, P.block i, small, P.inChart i,
    (P.localized w i).derivative small.isClosed⟩

/-- Every intrinsic top form on a compact oriented manifold has
a unique integral. Compatible oriented atlases give the same value. -/
theorem p224_l03_atlas (a : Orientation M k) (compact : IsCompact M) (u : forms M k k) :
    ∃ z, HasTopIntegral a u z ∧
      ∀ b : Orientation M k, (∀ c ∈ a.atlas, ∀ d ∈ b.atlas, positive c d) →
        ∀ y, HasTopIntegral b u y → z = y := by
  obtain ⟨P⟩ := existsWeights a compact
  have has := P.hasIntegral compact u
  exact ⟨_, has, fun _ agree _ g => has.unique g compact agree⟩

abbrev IntrinsicOrientedIntegration := @p224_l03_atlas

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
