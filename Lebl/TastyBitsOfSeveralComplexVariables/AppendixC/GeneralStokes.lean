import Lebl.TastyBitsOfSeveralComplexVariables.AppendixC.OrientedBoundary

/-!
## Stokes' theorem, p. 224

The remaining case in the supplied proof is a curve. As on pp. 218–219,
an initial point has negative sign and a terminal point positive sign.
A chart reaches at most one endpoint, and the empty product of measures
in the face integral has mass one. Sum the signed point contributions
of the localized forms, then apply the partition argument.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
open Set Function MeasureTheory Filter Intrinsic FaceStokes
open scoped ContDiff Topology
variable {n k : ℕ} {M : Set (R n)}

namespace FaceStokes

/-- Evaluate an intrinsic degree-zero form at a point, using any chart. -/
def point (h : EmbeddedWithBoundary M 0) (p : M) : forms M 0 0 →ₗ[ℝ] ℂ :=
  let c := (h p p.property).choose
  top c (c.back p)

lemma pointInChart (h : EmbeddedWithBoundary M 0) (p : M) (c : Patch M 0)
    (hp : p.val ∈ c.W) (u : forms M 0 0) : point h p u = top c (c.back p) u := by
  let d := (h p p.property).choose
  have window : p.val ∈ d.W := (h p p.property).choose_spec
  have inverse := d.right ⟨p.property, window⟩
  have mem : d.back p ∈ Overlap d c :=
    ⟨d.onto ⟨p.property, window⟩, by rw [mem_preimage, inverse]; exact ⟨p.property, hp⟩⟩
  have same := u.property.2.2 d c _ mem
  rw [Transition, p218_l12, comp_apply, inverse] at same
  change u.val d (d.back p) (axes 0) = u.val c (c.back p) (axes 0)
  rw [same]
  apply congrArg (u.val c (c.back p))
  exact Subsingleton.elim _ _

lemma pointZero (h : EmbeddedWithBoundary M 0) (p : M) {K : Set (R n)}
    {u : forms M 0 0} (loc : supportedIn u K) (outside : p.val ∉ K) : point h p u = 0 := by
  obtain ⟨c,hw⟩ := h p p.property
  rw [pointInChart h p c hw]
  have target : p.val ∈ M ∩ c.W := ⟨p.property, hw⟩
  change u.val c (c.back p) (axes 0) = 0
  rw [loc c _ (c.onto target) (by rw [c.right target]; exact outside)]
  rfl

lemma integralOnPoint (f : R 0 → ℂ) (y : R 0) : (∫ x, f x) = f y := by
  have same : f = fun _ => f y := funext fun x => congrArg f (Subsingleton.elim x y)
  conv_lhs => rw [same, integral_const]
  simp [Measure.real, volume_pi]

variable {a : Orientation M 1} {ε : PointOrientation (Boundary M 1)}

def endpointValue (a : Orientation M 1) (p : Boundary M 1) : forms M 1 0 →ₗ[ℝ] ℂ :=
  (point p218_l03.1 p).comp (boundaryTrace (covered a) 0)

/-- A nonempty face of a curve chart has just one point. Its
orientation is read directly from the initial or terminal model. -/
lemma pointPiece (induced : InducedEndpointSigns a ε) (c : Patch M 1) (hc : c ∈ a.atlas)
    (u : forms M 1 0) {K : Set (R n)} (sub : K ⊆ M ∩ c.W) (loc : supportedIn u K) :
    HasPointIntegral (Boundary M 1) ε (fun p => endpointValue a p u)
      (faceSign c.model * ∫ y in faceDomain c, faceDensity u c y) := by
  have outside (p : Boundary M 1) (hp : p.val ∉ c.W) : endpointValue a p u = 0 :=
    pointZero p218_l03.1 p
      (Restriction.supported (fun _ h => h.1) (covered a) loc)
      (fun h => hp (sub h.2).2)
  unfold HasPointIntegral p219_l05
  by_cases meets : ∃ p : Boundary M 1, p.val ∈ c.W
  · obtain ⟨p,hw⟩ := meets
    have target : p.val ∈ M ∩ c.W := ⟨p.property.1,hw⟩
    have hx := c.onto target
    have edge := (boundary_in_chart c hx).mp (by rw [c.right target]; exact p.property)
    let r := p218_l04 c hx edge
    have inside : p.val ∈ Boundary M 1 ∩ r.W := ⟨p.property,hw⟩
    have face : r.back p.val ∈ faceDomain c := by
      rw [restrictedSource c hx edge]
      exact r.onto inside
    have whole : faceDomain c = univ := eq_univ_of_forall fun y =>
      (Subsingleton.elim (r.back p.val) y) ▸ face
    have sign : faceSign c.model = weight (ε p) := by
      rcases induced c hc p hw with ⟨model,pol⟩ | ⟨model,pol⟩ <;>
        simp [model, pol, faceSign, weight]
    have value : faceDensity u c (r.back p.val) = endpointValue a p u := by
      change _ = point p218_l03.1 p (boundaryTrace (covered a) 0 u)
      rw [pointInChart p218_l03.1 p r hw]
      change _ = (boundaryTrace (covered a) 0 u).val (p218_l04 c hx edge) (r.back p.val) (axes 0)
      rw [p224_l03_restriction _ _ _ hx edge face]
      rfl
    rw [whole, setIntegral_univ, integralOnPoint _ (r.back p.val), sign, value]
    apply hasSum_single p
    intro q ne
    have away : q.val ∉ c.W := by
      intro w
      apply ne
      apply Subtype.ext
      have eq := congrArg r.φ (Subsingleton.elim (r.back q.val) (r.back p.val))
      rw [r.right ⟨q.property,w⟩, r.right inside] at eq
      exact eq
    simp [outside q away]
  have empty : faceDomain c = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact meets ⟨⟨_, (boundary_in_chart c hy.1).mpr hy.2⟩, (c.into hy.1).2⟩
  rw [empty, setIntegral_empty, mul_zero]
  exact hasSum_zero.congr_fun fun p => by
    simp [outside p (fun hp => meets ⟨p,hp⟩)]

lemma signedSum (induced : InducedEndpointSigns a ε) (P : WeightCover a) (u : forms M 1 0) :
    HasPointIntegral (Boundary M 1) ε (fun p => endpointValue a p u) (faceSum P u) := by
  let f (i : a.atlas) (p : Boundary M 1) := weight (ε p) * endpointValue a p (P.part u i)
  let v (i : a.atlas) := faceSign i.val.model *
    ∫ y in faceDomain i.val, faceDensity (P.part u i) i.val y
  have piece (i : a.atlas) : HasSum (f i) (v i) :=
    pointPiece induced i.val i.property (P.part u i) (P.inChart i) (P.localized u i)
  apply (hasSum_sum (s := P.indices) (fun i _ => piece i)).congr_fun
  intro p
  unfold f
  rw [← Finset.mul_sum, ← map_sum, P.sumParts]

end FaceStokes

/-- Lebl uses point signs in dimension zero and an oriented atlas
in positive dimension. The indices enforce the dimension in each case. -/
inductive BoundaryOrientation (M : Set (R n)) : ℕ → Type
  | points (ε : PointOrientation (Boundary M 1)) : BoundaryOrientation M 0
  | charts {k : ℕ} (b : Orientation (Boundary M (k + 1)) k) : BoundaryOrientation M k

def BoundaryOrientation.induced : {k : ℕ} → BoundaryOrientation M k →
    Orientation M (k + 1) → Prop
  | _, .points ε, a => InducedEndpointSigns a ε
  | _, .charts b, a => OutwardFirstBoundary a b

def BoundaryOrientation.hasIntegral : {k : ℕ} → BoundaryOrientation M k →
    forms (Boundary M (k + 1)) k k → ℂ → Prop
  | _, .points ε, w, z => HasPointIntegral _ ε (fun p => point p218_l03.1 p w) z
  | _, .charts b, w, z => HasTopIntegral b w z

/-- Theorem C.6. On a compact oriented embedded manifold with boundary,
the induced boundary integral of a smooth form and the integral of
its exterior derivative exist and have the same unique value. -/
theorem theorem_C_6 {a : Orientation M (k + 1)} {b : BoundaryOrientation M k}
    (induced : b.induced a) (compact : IsCompact M) (u : forms M (k + 1) k) :
    ∃ z, b.hasIntegral (boundaryTrace (covered a) k u) z ∧
      HasTopIntegral a (Intrinsic.differential M (k + 1) k u) z ∧
      (∀ y, b.hasIntegral (boundaryTrace (covered a) k u) y → y = z) ∧
      (∀ y, HasTopIntegral a (Intrinsic.differential M (k + 1) k u) y → y = z) := by
  cases b with
  | charts b => exact p224_l03_boundary (a := a) (b := b) induced compact u
  | points ε =>
    obtain ⟨P⟩ := existsWeights a compact
    have boundary := signedSum (ε := ε) induced P u
    have interior := interiorSumIntegral P compact u
    rw [sumCharts P u compact] at interior
    refine ⟨_, boundary, interior, ?_, fun _ h => h.unique interior compact a.compatible⟩
    intro y h
    exact HasSum.unique h boundary

abbrev GeneralStokesTheorem := @theorem_C_6

end Lebl.TastyBitsOfSeveralComplexVariables.AppendixC
