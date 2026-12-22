import Kinsey.TopologyOfSurfaces.Chapter02.Stereographic
import Kinsey.TopologyOfSurfaces.Chapter04.Cells
import Kinsey.TopologyOfSurfaces.Chapter04.Diagrams

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Module Metric Chapter03
noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def RoundAt (n : ℕ) (x : X) :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Disc n)

def definition_4_5 (n : ℕ) (X : Type*) [TopologicalSpace X] :=
  T2Space X ∧ ∀ x : X, RoundAt n x
abbrev Manifold := definition_4_5

abbrev p070_l20 (X : Type*) [TopologicalSpace X] := Manifold 2 X
abbrev Surface := p070_l20

theorem p071_l04 {n : ℕ} (x : X) :
    RoundAt n x ↔ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      Nonempty (U ≃ₜ Chapter02.Point n) := by
  constructor
  · rintro ⟨U,hU,hx,⟨e⟩⟩
    exact ⟨U,hU,hx,⟨e.trans Homeomorph.unitBall.symm⟩⟩
  · rintro ⟨U,hU,hx,⟨e⟩⟩
    exact ⟨U,hU,hx,⟨e.trans Homeomorph.unitBall⟩⟩
abbrev LocalEuclideanCriterion := @p071_l04

theorem p071_l07 (n : ℕ) : Manifold n (Chapter02.Point n) :=
  ⟨inferInstance,fun x => (p071_l04 x).mpr
    ⟨univ,isOpen_univ,trivial,⟨Homeomorph.Set.univ _⟩⟩⟩
abbrev EuclideanManifold := p071_l07

lemma roundOfChart {n : ℕ} (x : X) (e : OpenPartialHomeomorph X Y)
    (hx : x ∈ e.source) (he : e.target = univ) (f : Y ≃ₜ Chapter02.Point n) :
    RoundAt n x := by
  refine (p071_l04 x).mpr ⟨e.source,e.open_source,hx,⟨?_⟩⟩
  exact ((e.toHomeomorphSourceTarget.trans (Homeomorph.setCongr he)).trans
    (Homeomorph.Set.univ Y)).trans f

theorem p071_l13 : Surface Chapter02.UnitTwoSphere := by
  letI : Fact (finrank ℝ (Chapter02.Point 3) = 2 + 1) :=
    ⟨by simp [Chapter02.Point,Chapter02.p013_l25]⟩
  refine ⟨inferInstance,fun x => roundOfChart x (stereographic' 2 (-x)) ?_
    (stereographic'_target _) (Homeomorph.refl _)⟩
  simpa using ne_neg_of_mem_unit_sphere ℝ x
abbrev SphereIsSurface := p071_l13

theorem p071_l16 (x : Chapter02.UnitTwoSphere) (U : Set Chapter02.UnitTwoSphere) :
    U ∈ 𝓝 x ↔ ∃ r > 0, ∀ y : Chapter02.UnitTwoSphere, ‖y.val - x.val‖ < r → y ∈ U := by
  rw [Metric.mem_nhds_iff]
  simp only [Set.subset_def,Metric.mem_ball,Subtype.dist_eq,dist_eq_norm]
abbrev SphereRelativeBallBasis := p071_l16

theorem p071_l27 : Surface Torus := by
  letI : Fact (finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let chart (x : Circle) : OpenPartialHomeomorph Circle (Chapter02.Point 1) :=
    stereographic' 1 (-x : sphere (0 : ℂ) 1)
  have mem (x : Circle) : x ∈ (chart x).source := by
    change x ∈ (stereographic' 1 (-x : sphere (0 : ℂ) 1)).source
    rw [stereographic'_source]
    exact (Circle.neg_ne_self x).symm
  have full (x : Circle) : (chart x).target = univ := stereographic'_target _
  let e : (Chapter02.Point 1 × Chapter02.Point 1) ≃L[ℝ] Chapter02.Point 2 :=
    ContinuousLinearEquiv.ofFinrankEq (by
      simp [Module.finrank_prod,Chapter02.Point,Chapter02.p013_l25])
  refine ⟨inferInstance,fun x => roundOfChart x ((chart x.1).prod (chart x.2))
    ⟨mem x.1,mem x.2⟩ ?_ e.toHomeomorph⟩
  change (chart x.1).target ×ˢ (chart x.2).target = univ
  rw [full,full,univ_prod_univ]
abbrev TorusIsSurface := p071_l27

theorem figure_4_19 (p : Square) :
    torusMap p = torusMap (0,0) ↔ (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  rw [figure_4_13.1]
  simp [ends]
abbrev FourCornersOneVertex := figure_4_19

/-- Positive dimension `k+1`, with the last coordinate distinguished. -/
def half (k : ℕ) (r : ℝ) : Set (Chapter02.Point (k+1)) :=
  {p | ‖p‖ < r ∧ 0 ≤ p (Fin.last k)}

def p072_l11 (k : ℕ) (x : X) :=
  ∃ (r : ℝ) (_ : 0 < r) (U : Set X) (_ : IsOpen U) (h : x ∈ U)
    (e : U ≃ₜ half k r), (e ⟨x,h⟩).val = 0
abbrev BoundaryPoint := @p072_l11

def definition_4_6 (k : ℕ) (X : Type*) [TopologicalSpace X] :=
  ∀ x : X, RoundAt (k+1) x ∨
    ∃ r : ℝ, 0 < r ∧ ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ half k r)
abbrev LocalManifoldWithBoundary := definition_4_6

def p073_l06 (p q : Square) : Prop :=
  (ends p.1 q.1 ∧ p.2 = q.2) ∨
    (((p.2 = 0 ∧ q.2 = 1) ∨ (p.2 = 1 ∧ q.2 = 0)) ∧
      ends (unitInterval.symm p.1) q.1)
abbrev KleinSeams := p073_l06

abbrev figure_4_21 := Quotient (Relation.EqvGen.setoid KleinSeams)
abbrev KleinBottle := figure_4_21

theorem figure_4_22_plane :
    ¬ IsPreconnected ((univ : Set ℝ) ×ˢ ({0} : Set ℝ))ᶜ :=
  Chapter01.p008_l21.2.1
abbrev LineSeparatesPlane := figure_4_22_plane

theorem figure_4_22_space (a b c d : ℝ) (hb : b < 0) (hd : 0 < d) :
    ∃ f : unitInterval → (ℝ × ℝ) × ℝ, Continuous f ∧ f 0 = ((a,b),0) ∧
    f 1 = ((c,d),0) ∧ ∀ t, (f t).1.2 ≠ 0 ∨ (f t).2 ≠ 0 := by
  let f (t : unitInterval) := (((1-t.val)*a+t.val*c,(1-t.val)*b+t.val*d),t.val*(1-t.val))
  refine ⟨f,by unfold f; fun_prop,by simp [f],by simp [f],?_⟩
  intro t
  by_cases e : t.val = 0
  · left; simpa [f,e] using hb.ne
  by_cases e' : t.val = 1
  · left; simpa [f,e'] using hd.ne'
  exact Or.inr (mul_ne_zero e (sub_ne_zero.mpr (Ne.symm e')))
abbrev ArchAvoidingLine := figure_4_22_space

def definition_4_7 (X : Type*) [TopologicalSpace X] :=
  ∃ f : MobiusBand → X, IsEmbedding f
abbrev ContainsMobiusBand := definition_4_7

theorem p074_l19 (e : X ≃ₜ Y) : ContainsMobiusBand X ↔ ContainsMobiusBand Y :=
  ⟨fun ⟨f,h⟩ => ⟨e ∘ f,e.isEmbedding.comp h⟩,
   fun ⟨g,h⟩ => ⟨e.symm ∘ g,e.symm.isEmbedding.comp h⟩⟩
abbrev NonorientabilityInvariant := @p074_l19

theorem table_4_1_band : ContainsMobiusBand MobiusBand :=
  ⟨id,.id⟩
abbrev MobiusContainsItself := table_4_1_band

end
end Kinsey.TopologyOfSurfaces.Chapter04
