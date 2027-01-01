import Laures.ABasicCourseInTopology.Chapter03.QuotientSeparation
import Laures.ABasicCourseInTopology.Chapter04.OnePoint
import Laures.ABasicCourseInTopology.Chapter05.Lines
import Laures.ABasicCourseInTopology.Chapter09.Lens
import Laures.ABasicCourseInTopology.Chapter09.BundleLifting
import Laures.ABasicCourseInTopology.Chapter09.FibrationSequence

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter09
open Chapter02 Chapter05 Chapter07 Chapter08 Bundle Set Topology Projectivization
open scoped Classical

namespace Hopf
abbrev Line := ComplexProjective 1
abbrev Total := ↥(UnitVectors ℂ 2)
abbrev Phase := ↥(Metric.sphere (0 : ℂ) 1)
abbrev proj : Total → Line := p101_l15

private def pair (z w : ℂ) : ComplexPair := WithLp.toLp 2 ![z,w]

private def pole : Line := mk ℂ (pair 0 1) (by
  intro h
  exact one_ne_zero (congrArg (fun v : ComplexPair => v 1) h : (1 : ℂ) = 0))

private lemma affine_ne (z : ℂ) : pair 1 z ≠ 0 := by
  intro h
  exact one_ne_zero (congrArg (fun v : ComplexPair => v 0) h : (1 : ℂ) = 0)

private def affine (z : ℂ) : Line := mk ℂ (pair 1 z) (affine_ne z)

private lemma offPole (v : ComplexPair) (hv : v ≠ 0) :
    mk ℂ v hv ≠ pole ↔ v 0 ≠ 0 := by
  apply not_congr
  rw [pole,mk_eq_mk_iff']
  constructor
  · rintro ⟨a,rfl⟩
    change a * (0 : ℂ) = 0
    exact mul_zero _
  intro h
  refine ⟨v 1,?_⟩
  ext i : 1
  fin_cases i
  · change v 1 * 0 = v 0
    rw [mul_zero,h]
  · change v 1 * 1 = v 1
    exact mul_one _

-- The inverse affine coordinate is continuous on the quotient, not just
-- for a particular choice of homogeneous representatives.
def lineSphere : Line ≃ₜ ↥(UnitSphere 2) := by
  letI : T2Space Line := Chapter03.exercise_3_2_62_complex 1
  letI : CompactSpace Line := p101_l22 (K := ℂ) (n := 2)
  let U : Set Line := {pole}ᶜ
  let q : {v : ComplexPair // v ≠ 0} → Line := mk' ℂ
  let f : ℂ → U := fun z => ⟨affine z,(offPole _ (affine_ne z)).mpr one_ne_zero⟩
  have cont : Continuous (fun z : ℂ => pair 1 z) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp
      (show Continuous (fun z : ℂ => ![(1 : ℂ),z]) from ?_)
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_const
    · exact continuous_id
  have cf : Continuous f :=
    ((lineProjection ℂ ComplexPair).continuous.comp (cont.subtype_mk affine_ne)).subtype_mk _
  let D := q ⁻¹' U
  let ratio (x : D) := x.val.val 1 / x.val.val 0
  have nz (x : D) : x.val.val 0 ≠ 0 := (offPole _ x.val.property).mp x.property
  have coord (i : Fin 2) : Continuous (fun x : D => x.val.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_subtype_val.subtype_val
  have cr : Continuous ratio := (coord 1).div (coord 0) nz
  have fq : IsQuotientMap f := by
    apply IsQuotientMap.of_comp cr cf
    have same : f ∘ ratio = U.restrictPreimage q := by
      funext x
      apply Subtype.ext
      apply (mk_eq_mk_iff' ℂ _ _ _ _).mpr
      refine ⟨(x.val.val 0)⁻¹,?_⟩
      ext i : 1
      fin_cases i
      · change (x.val.val 0)⁻¹ * x.val.val 0 = 1
        exact inv_mul_cancel₀ (nz x)
      · change (x.val.val 0)⁻¹ * x.val.val 1 = x.val.val 1 / x.val.val 0
        exact (div_eq_inv_mul _ _).symm
    rw [same]
    exact (lineProjection ℂ ComplexPair).restrictPreimage_isOpen isClosed_singleton.isOpen_compl
  have inj : Function.Injective f := by
    intro z w eq
    have e : affine z = affine w := congrArg Subtype.val eq
    obtain ⟨a,h⟩ := (mk_eq_mk_iff' ℂ _ _ _ _).mp e
    have ha : a * 1 = 1 := congrArg (fun v : ComplexPair => v 0) h
    have hw : a * w = z := congrArg (fun v : ComplexPair => v 1) h
    rw [mul_one] at ha
    simpa [ha] using hw.symm
  have emb : IsEmbedding affine := IsEmbedding.subtypeVal.comp
    (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨fq,inj⟩).isEmbedding
  have image : range affine = U := by
    ext b
    constructor
    · rintro ⟨z,rfl⟩
      exact (f z).property
    intro hb
    obtain ⟨z,hz⟩ := fq.surjective ⟨b,hb⟩
    exact ⟨z,congrArg Subtype.val hz⟩
  exact (OnePoint.equivOfIsEmbeddingOfRangeEq pole affine emb image).symm.trans
    (Complex.orthonormalBasisOneI.repr.toHomeomorph.onePointCongr.trans (Chapter04.p070_l26 2))

private def read (i : Fin 2) (x : Total) : Phase :=
  if h : x.val i ≠ 0 then ⟨NormedSpace.normalize (x.val i),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize h)⟩ else 1

private lemma read_mul (i : Fin 2) (a : Phase) (x : Total) (h : x.val i ≠ 0) :
    read i (a • x) = a * read i x := by
  have ne : (a • x).val i ≠ 0 := mul_ne_zero (ne_zero_of_mem_unit_sphere a) h
  unfold read
  rw [dif_pos ne,dif_pos h]
  apply Subtype.ext
  change ‖a.val * x.val i‖⁻¹ • (a.val * x.val i) = a.val * (‖x.val i‖⁻¹ • x.val i)
  rw [norm_mul,mem_sphere_zero_iff_norm.mp a.property,one_mul,mul_smul_comm]

theorem charts : LocallyTrivial Phase proj := by
  have quotient : IsQuotientMap proj := unitProjection
  choose rep over using quotient.surjective
  intro b
  obtain ⟨i,hi⟩ : ∃ i, (rep b).val i ≠ 0 := by
    by_contra! h
    exact ne_zero_of_mem_unit_sphere (rep b) (by ext i : 1; exact h i)
  let U := {y : Line | (rep y).val i ≠ 0}
  have shift (a : Phase) (x : Total) : proj (a • x) = proj x :=
    (p101_l16 _ _).mpr ⟨a,rfl⟩
  have active (x : Total) : proj x ∈ U ↔ x.val i ≠ 0 := by
    obtain ⟨a,ha⟩ := (p101_l16 _ _).mp (over (proj x))
    change (rep (proj x)).val i ≠ 0 ↔ _
    rw [← ha]
    change a.val * x.val i ≠ 0 ↔ _
    simp [ne_zero_of_mem_unit_sphere a]
  have coord : Continuous (fun x : Total => x.val i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℂ) i).comp continuous_subtype_val
  have opened : IsOpen U := by
    apply quotient.isCoinducing.isOpen_preimage.mp
    rw [show proj ⁻¹' U = {x : Total | x.val i ≠ 0} from Set.ext active]
    exact isOpen_ne_fun coord continuous_const
  have cr : ContinuousOn (read i) (proj ⁻¹' U) := by
    rw [continuousOn_iff_continuous_restrict]
    have h (x : ↥(proj ⁻¹' U)) := (active x.val).mp x.property
    have c := coord.comp (continuous_subtype_val (p := fun x => x ∈ proj ⁻¹' U))
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact ((c.norm.inv₀ fun x => norm_ne_zero_iff.mpr (h x)).smul c).congr fun x => by
      change NormedSpace.normalize (x.val.val i) = (read i x.val).val
      rw [read,dif_pos (h x)]
  let s (y : Line) := (read i (rep y))⁻¹ • rep y
  have projects (y) : proj (s y) = y := (shift _ _).trans (over y)
  have formula (x : Total) (hx : proj x ∈ U) : s (proj x) = (read i x)⁻¹ • x := by
    obtain ⟨a,ha⟩ := (p101_l16 _ _).mp (over (proj x))
    unfold s
    rw [← ha,read_mul _ _ _ ((active x).mp hx),mul_inv_rev]
    exact (mul_smul (read i x)⁻¹ (a⁻¹ : Phase) (a • x)).trans
      (congrArg (fun y : Total => (read i x)⁻¹ • y) (inv_smul_smul (a : Phase) x))
  have cs : ContinuousOn s U := by
    rw [continuousOn_iff_continuous_restrict]
    apply (quotient.restrictPreimage_isOpen opened).continuous_iff.mpr
    exact (continuousOn_iff_continuous_restrict.mp
      (cr.inv.smul continuousOn_id)).congr fun x => (formula x.val x.property).symm
  let chart : Trivialization Phase proj := {
    source := proj ⁻¹' U
    target := U ×ˢ univ
    baseSet := U
    open_source := opened.preimage quotient.continuous
    open_target := opened.prod isOpen_univ
    open_baseSet := opened
    source_eq := rfl
    target_eq := rfl
    toFun x := (proj x,read i x)
    invFun t := t.2 • s t.1
    proj_toFun _ _ := rfl
    map_source' _ hx := ⟨hx,trivial⟩
    map_target' := by
      intro t ht
      rw [mem_preimage,shift,projects]
      exact ht.1
    left_inv' := by
      intro x hx
      change read i x • s (proj x) = x
      rw [formula x hx,smul_inv_smul]
    right_inv' := by
      rintro ⟨y,a⟩ ⟨hy,_⟩
      refine Prod.ext ((shift _ _).trans (projects y)) ?_
      change read i (a • s y) = a
      have nz : (s y).val i ≠ 0 := (active _).mp (by rwa [projects])
      rw [read_mul _ _ _ nz]
      unfold s
      rw [read_mul _ _ _ hy,inv_mul_cancel,mul_one]
    continuousOn_toFun := quotient.continuous.continuousOn.prodMk cr
    continuousOn_invFun := continuous_snd.continuousOn.smul
      (cs.comp continuous_fst.continuousOn fun _ h => h.1) }
  exact ⟨chart,hi⟩

def coordinates : ↥(UnitSphere 3) ≃ₜ Total :=
  realSphereModel.symm.trans (Homeomorph.setCongr (by ext; exact mem_sphere_zero_iff_norm.symm))

def projection : C(↥(UnitSphere 3),↥(UnitSphere 2)) :=
  ⟨lineSphere ∘ proj ∘ coordinates,
    lineSphere.continuous.comp ((locallyTrivialContinuous charts).comp coordinates.continuous)⟩

theorem bundle : LocallyTrivial Phase projection := by
  intro y
  obtain ⟨chart,hy⟩ := charts (lineSphere.symm y)
  exact ⟨(chart.compHomeomorph coordinates).homeomorphComp lineSphere,hy⟩

private theorem vanish (x : UnitSphere 3) (n : ℕ) :
    Subsingleton (HigherGroup (n+2) (markedPoint projection x)) := by
  obtain ⟨chart,h⟩ := bundle (projection x)
  let e : Fiber projection (projection x) ≃ₜ Circle :=
    (chart.preimageSingletonHomeomorph h).trans
      (show Phase ≃ₜ Circle from Homeomorph.refl Phase)
  let y := markedPoint projection x
  let f : C(Fiber projection (projection x),Circle) := ⟨e,e.continuous⟩
  let g : C(Circle,Fiber projection (projection x)) := ⟨e.symm,e.symm.continuous⟩
  have inverse : Function.LeftInverse (inducedAt g (x := f y) (y := y)
      (e.symm_apply_apply y) (n+2)) (inducedMap f y (n+2)) := by
    intro c
    obtain ⟨a,rfl⟩ := Quotient.exists_rep c
    exact congrArg Quotient.mk' (show imageAt g (e.symm_apply_apply y) (loopImage f a) = a
      from GenLoop.ext _ _ fun z => e.symm_apply_apply _)
  letI := p211_l29 (f y) n
  exact ⟨fun a b => inverse.injective (Subsingleton.elim _ _)⟩

theorem bijective (x : UnitSphere 3) : Function.Bijective (p210_l05 projection x 2) := by
  have lift : SerreFibration projection := theorem_9_5_4 bundle
  constructor
  · apply (injective_iff_map_eq_one (p210_l05 projection x 2)).mpr
    intro c hc
    obtain ⟨d,rfl⟩ := ((theorem_9_5_9 lift x 3).2.1 c).mpr hc
    have eq := (vanish x 1).elim d (baseClass 3 (markedPoint projection x))
    rw [eq]
    rfl
  · intro c
    exact ((theorem_9_5_9 lift x 2).2.2.1 c).mpr ((vanish x 0).elim _ _)
end Hopf

def exercise_9_5_160 (x : UnitSphere 3) :
    HigherGroup 3 (Hopf.projection x) ≃* HigherGroup 3 x :=
  (MulEquiv.ofBijective (p210_l05 Hopf.projection x 2) (Hopf.bijective x)).symm
abbrev HopfThirdGroupIso := exercise_9_5_160

end Laures.ABasicCourseInTopology.Chapter09
