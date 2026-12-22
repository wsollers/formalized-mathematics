import Laures.ABasicCourseInTopology.Chapter10.Pullback
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter10
open CategoryTheory TopologicalSpace Opposite Filter
open scoped Topology

namespace Taylor

abbrev line := TopCat.of ℝ
abbrev ConvergentSeries := {series : FormalMultilinearSeries ℝ ℝ ℝ // 0 < series.radius}

/-- Sections on open subtypes are tested using ambient extensions only near
the point in question. No condition is imposed away from that neighborhood. -/
def analytic : TopCat.LocalPredicate fun _ : line => ℝ where
  pred {region} value := ∀ point : region,
    ∃ (extension : ℝ → ℝ) (patch : Opens line) (_ : point.val ∈ patch)
      (inside : patch ≤ region), AnalyticAt ℝ extension point.val ∧
        ∀ test : patch, extension test.val = value ⟨test.val, inside test.property⟩
  res := by
    intro small large inclusion value localExpansions point
    obtain ⟨extension, patch, member, inside, atPoint, agrees⟩ :=
      localExpansions ⟨point.val, inclusion.le point.property⟩
    exact ⟨extension, patch ⊓ small, ⟨member, point.property⟩, inf_le_right,
      atPoint, fun test => agrees ⟨test.val, test.property.1⟩⟩
  locality := by
    intro region value locally point
    obtain ⟨zone, member, inclusion, onZone⟩ := locally point
    obtain ⟨extension, patch, contains, inside, atPoint, agrees⟩ := onZone ⟨point, member⟩
    exact ⟨extension, patch, contains, inside.trans inclusion.le, atPoint, agrees⟩

abbrev functions := TopCat.subsheafToTypes analytic
abbrev family := functions.presheaf

def Expands (center : ℝ) (germ : Stalk family center) (series : ConvergentSeries) : Prop :=
  ∃ (extension : ℝ → ℝ) (region : Opens line) (member : center ∈ region)
    (value : Sections family region), HasFPowerSeriesAt extension series.val center ∧
      (∀ point : region, extension point.val = value.val point) ∧
      family.germ region center member value = germ

lemma expansion_exists (center : ℝ) (germ : Stalk family center) :
    ∃ series, Expands center germ series := by
  obtain ⟨region, member, value, rfl⟩ := family.exists_germ_eq germ
  obtain ⟨extension, patch, contains, inside, ⟨series, expansion⟩, agrees⟩ :=
    value.property ⟨center, member⟩
  exact ⟨⟨series, expansion.radius_pos⟩, extension, patch, contains,
    RestrictSection family inside value, expansion, agrees,
    family.germ_res_apply (homOfLE inside) center contains value⟩

lemma expansion_unique {center : ℝ} {germ : Stalk family center} {first second : ConvergentSeries}
    (left : Expands center germ first) (right : Expands center germ second) : first = second := by
  obtain ⟨west, firstOpen, firstMember, firstValue, firstSeries, onFirst, firstGerm⟩ := left
  obtain ⟨east, secondOpen, secondMember, secondValue, secondSeries, onSecond, secondGerm⟩ := right
  obtain ⟨patch, member, toFirst, toSecond, same⟩ :=
    family.germ_eq center firstMember secondMember firstValue secondValue
      (firstGerm.trans secondGerm.symm)
  apply Subtype.ext
  apply firstSeries.eq_formalMultilinearSeries_of_eventually secondSeries
  filter_upwards [patch.isOpen.mem_nhds member] with point inside
  let test : patch := ⟨point, inside⟩
  exact (onFirst ⟨test.val, toFirst.le test.property⟩).trans
    ((congrArg (fun value : Sections family patch => value.val test) same).trans
      (onSecond ⟨test.val, toSecond.le test.property⟩).symm)

lemma germ_unique {center : ℝ} {first second : Stalk family center} {series : ConvergentSeries}
    (left : Expands center first series) (right : Expands center second series) : first = second := by
  obtain ⟨west, firstOpen, firstMember, firstValue, firstSeries, onFirst, rfl⟩ := left
  obtain ⟨east, secondOpen, secondMember, secondValue, secondSeries, onSecond, rfl⟩ := right
  have agree : west =ᶠ[𝓝 center] east := by
    filter_upwards [firstSeries.eventually_hasSum_sub, secondSeries.eventually_hasSum_sub]
      with point leftSum rightSum using leftSum.unique rightSum
  obtain ⟨zone, equal, openZone, inside⟩ := mem_nhds_iff.mp agree
  let patch : Opens line := ⟨zone, openZone⟩
  apply family.germ_ext (patch ⊓ (firstOpen ⊓ secondOpen)) ⟨inside, firstMember, secondMember⟩
    (homOfLE (inf_le_right.trans inf_le_left)) (homOfLE (inf_le_right.trans inf_le_right))
  apply Subtype.ext
  funext test
  exact (onFirst ⟨test, test.property.2.1⟩).symm.trans
    ((show west test = east test from equal test.property.1).trans
      (onSecond ⟨test, test.property.2.2⟩))

lemma germ_exists (center : ℝ) (series : ConvergentSeries) :
    ∃ germ, Expands center germ series := by
  let translated := fun point => series.val.sum (point - center)
  have atZero : HasFPowerSeriesAt series.val.sum series.val 0 :=
    ⟨_, series.val.hasFPowerSeriesOnBall series.property⟩
  have atCenter : HasFPowerSeriesAt translated series.val center := by
    simpa only [zero_add] using atZero.comp_sub center
  obtain ⟨zone, analyticOn, openZone, inside⟩ :=
    mem_nhds_iff.mp atCenter.analyticAt.eventually_analyticAt
  let region : Opens line := ⟨zone, openZone⟩
  let value : Sections family region := ⟨fun point => translated point.val, fun point =>
    ⟨translated, region, point.property, le_rfl, analyticOn point.property, fun _ => rfl⟩⟩
  exact ⟨family.germ region center inside value, translated, region, inside, value,
    atCenter, fun _ => rfl, rfl⟩

def coefficients (center : ℝ) : Stalk family center ≃ ConvergentSeries where
  toFun germ := (expansion_exists center germ).choose
  invFun series := (germ_exists center series).choose
  left_inv germ := germ_unique (germ_exists center _).choose_spec
    (expansion_exists center germ).choose_spec
  right_inv series := expansion_unique (expansion_exists center _).choose_spec
    (germ_exists center series).choose_spec

end Taylor

def exercise_10_2_166 (domain : Opens Taylor.line) (center : domain) :
    Stalk ((RestrictionToOpen domain).obj Taylor.functions).presheaf center ≃
      Taylor.ConvergentSeries :=
  let restriction := (OpenPullbackIsRestriction domain).app Taylor.functions
  let domainSpace := (Opens.toTopCat Taylor.line).obj domain
  let onStalks := (TopCat.Sheaf.forget (Type 0) domainSpace ⋙
    TopCat.Presheaf.stalkFunctor (X := domainSpace) (Type 0) center).mapIso restriction.symm
  onStalks.toEquiv.trans ((stalkOnPullback domain.inclusion' Taylor.functions center).trans
    (Taylor.coefficients center.val))
abbrev AnalyticGermsAreConvergentSeries := exercise_10_2_166

end Laures.ABasicCourseInTopology.Chapter10
