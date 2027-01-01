import Laures.ABasicCourseInTopology.Chapter08.Category
import Laures.ABasicCourseInTopology.Chapter06.Degree
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

noncomputable section
namespace Laures.ABasicCourseInTopology.Chapter08
open Chapter06 Set Topology

variable (n : ℤ) [NeZero n]

theorem example_8_1_3_power : Covering (PowerMap n) :=
  (Circle.isQuotientCoveringMap_zpow n).isCoveringMap
abbrev CirclePowerCover := example_8_1_3_power

abbrev PowerKernel (n : ℤ) := (zpowGroupHom (α := Circle) n).ker

private theorem absPower (z : Circle) : z ^ n.natAbs = 1 ↔ z ^ n = 1 := by
  cases n with
  | ofNat k => simp
  | negSucc k => simp [zpow_negSucc]

def kernelEquivRoots : PowerKernel n ≃* rootsOfUnity n.natAbs Circle where
  toFun z := ⟨toUnits z.val,(mem_rootsOfUnity' _ _).mpr ((absPower n z.val).mpr z.property)⟩
  invFun z := ⟨z.val.val,(absPower n _).mp ((mem_rootsOfUnity' _ _).mp z.property)⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Units.ext rfl)
  map_mul' _ _ := Subtype.ext (Units.ext rfl)

def cyclicKernel : Multiplicative (ZMod n.natAbs) ≃* PowerKernel n := by
  letI : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr (NeZero.ne n)⟩
  let rootCharacter := ZMod.rootsOfUnityAddChar n.natAbs
  let rootsEquivalence : Multiplicative (ZMod n.natAbs) ≃* rootsOfUnity n.natAbs Circle := {
    toEquiv := Equiv.ofBijective (fun a => rootCharacter a.toAdd) (bijective_rootsOfUnityAddChar _)
    map_mul' := fun a b => rootCharacter.map_add_eq_mul a.toAdd b.toAdd }
  exact rootsEquivalence.trans (kernelEquivRoots n).symm

-- The count is the absolute value of `n` because of Errata Laures-020.
theorem p163_l32 (z : Circle) : Nat.card (Fiber (PowerMap n) z) = n.natAbs := by
  let powerQuotient := Circle.isQuotientCoveringMap_zpow n
  obtain ⟨x,rootEquation⟩ := powerQuotient.surjective z
  letI : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr (NeZero.ne n)⟩
  exact (Nat.card_congr ((powerQuotient.fiberEquivGroup (x := z) ⟨x,rootEquation⟩).trans
    (kernelEquivRoots n).toEquiv)).trans (HasEnoughRootsOfUnity.natCard_rootsOfUnity Circle _)
abbrev AbsolutePowerDegree := p163_l32

theorem p163_l32_signed_counterexample (z : Circle) :
    Covering (PowerMap (-1)) ∧ Nat.card (Fiber (PowerMap (-1)) z) = 1 ∧
      (Nat.card (Fiber (PowerMap (-1)) z) : ℤ) ≠ -1 := by
  letI : NeZero (-1 : ℤ) := ⟨by decide⟩
  have size : Nat.card (Fiber (PowerMap (-1)) z) = 1 := p163_l32 (-1) z
  exact ⟨example_8_1_3_power (-1),size,by rw [size]; norm_num⟩
abbrev InversionHasOneSheet := p163_l32_signed_counterexample

-- The identity has one sheet over the entire circle. The inner double
-- cover cannot be trivial there: its total space is connected.
theorem p164_l39_counterexample :
    Covering (PowerMap 2) ∧ Covering (id : Circle → Circle) ∧
    Nonempty (Sheets (id : Circle → Circle) univ Unit) ∧
    ¬ Nonempty (Sheets (id ∘ PowerMap 2) univ (Fiber (PowerMap 2) 1)) := by
  refine ⟨example_8_1_3_power 2,example_8_1_3_homeo (Homeomorph.refl Circle),
    ⟨⟨fun _ => Subtype.val,fun _ => continuous_subtype_val,
      fun _ => isOpen_univ.isOpenMap_subtype_val,fun _ _ => rfl,
      fun _ _ h => ⟨(),h.symm,fun _ _ => rfl⟩⟩⟩,?_⟩
  rintro ⟨sheets⟩
  letI := (example_8_1_3_power 2 1).1
  have size : Nat.card (Fiber (PowerMap 2) 1) = 2 := p163_l32 2 1
  letI : Finite (Fiber (PowerMap 2) 1) := Nat.finite_of_card_ne_zero (by omega)
  letI : Nontrivial (Fiber (PowerMap 2) 1) :=
    Finite.one_lt_card_iff_nontrivial.mp (by omega)
  let chart := sheets.chart isOpen_univ (PowerMap 2).continuous
  let total := (Homeomorph.Set.univ Circle).symm.trans chart.symm
  exact (p164_l15 (X := Circle) (B := ↥(univ : Set Circle))
    (F := Fiber (PowerMap 2) 1)).false total
abbrev CompositeRequiresSmallerChart := p164_l39_counterexample

theorem figure_8_2 (z : Circle) : Nat.card (Fiber (PowerMap 3) z) = 3 := p163_l32 3 z
abbrev TripleCircle := figure_8_2

def example_8_1_3_exponential (z : Circle) : Fiber Wrap z ≃ ℤ := by
  let a := (wrap_surj z).choose
  have projects : Wrap a = z := (wrap_surj z).choose_spec
  refine (Equiv.ofBijective (fun k : ℤ =>
    (⟨a+k,((p125_l36 (a+k) a).mpr ⟨k,by ring⟩).trans projects⟩ : Fiber Wrap z)) ⟨?_,?_⟩).symm
  · intro i j sameLift
    have sameTranslate : a + (i : ℝ) = a + (j : ℝ) := congrArg Subtype.val sameLift
    exact_mod_cast add_left_cancel sameTranslate
  · rintro ⟨t,sameAngle⟩
    change Wrap t = z at sameAngle
    obtain ⟨k,integerDifference⟩ := (p125_l36 t a).mp (sameAngle.trans projects.symm)
    exact ⟨k,Subtype.ext (show a + (k : ℝ) = t by linarith)⟩
abbrev CountableExponentialFiber := example_8_1_3_exponential

-- A continuous argument on a short arc gives a section; translate it through the kernel.
def turnArc (a r : ℝ) := Wrap '' Ioo a (a+r)

private theorem chooseContinuousArgument (a r : ℝ) (shortArc : r ≤ 1) :
    IsOpen (turnArc a r) ∧ ∃ g : C(turnArc a r,ℝ), ∀ z, Wrap (g z) = z.val := by
  have missesCut (z : turnArc a r) : z.val ≠ Wrap a := by
    obtain ⟨t,⟨aboveStart,belowEnd⟩,angleEquation⟩ := z.property
    rw [← angleEquation]
    intro sameAngle
    obtain ⟨k,integerDifference⟩ := (p125_l36 _ _).mp sameAngle
    have positiveDifference : 0 < (k : ℝ) := by linarith
    have lessThanOne : (k : ℝ) < 1 := by linarith
    norm_cast at positiveDifference lessThanOne
    omega
  let cutChart := p125_l38 a
  let includeArc : C(turnArc a r,{z : Circle // z ≠ Wrap a}) :=
    ⟨fun z => ⟨z.val,missesCut z⟩,continuous_subtype_val.subtype_mk _⟩
  exact ⟨figure_6_6.isOpenMap _ isOpen_Ioo,
    ⟨fun z => (cutChart.symm (includeArc z)).val,continuous_subtype_val.comp (cutChart.symm.continuous.comp includeArc.continuous)⟩,
    fun z => congrArg Subtype.val (cutChart.apply_symm_apply (includeArc z))⟩

private def sheetsFromSections {X B : Type*} [TopologicalSpace X] [TopologicalSpace B]
    {p : X → B} (coveringMap : Covering p) {U : Set B} (openDomain : IsOpen U) {F : Type*}
    (sections : F → U → X) (continuousSections : ∀ i, Continuous (sections i)) (sectionsOverBase : ∀ i u, p (sections i u) = u.val)
    (uniqueSection : ∀ (x : X) (u : U), p x = u.val → ∃! i, sections i u = x) : Sheets p U F where
  branch := sections
  continuousBranch := continuousSections
  openBranch i := (coveringMap.isLocalHomeomorph.isOpenEmbedding_of_comp
    (show IsOpenEmbedding (p ∘ sections i) by
      rw [show p ∘ sections i = Subtype.val from funext (sectionsOverBase i)]
      exact openDomain.isOpenEmbedding_subtypeVal) (continuousSections i)).isOpenMap
  over := sectionsOverBase
  unique := uniqueSection

theorem p163_l36 (a r : ℝ) (shortArc : r < 1) : Nonempty (Sheets Wrap (turnArc a r) ℤ) := by
  obtain ⟨openArc,argument,wrapArgument⟩ := chooseContinuousArgument a r shortArc.le
  refine ⟨sheetsFromSections figure_6_6 openArc (fun k z => argument z + k) (fun _ => argument.continuous.add continuous_const)
    (fun k z => ((p125_l36 _ _).mpr ⟨k,by ring⟩).trans (wrapArgument z)) ?_⟩
  intro t z projectsToPoint
  obtain ⟨k,integerDifference⟩ := (p125_l36 t (argument z)).mp (projectsToPoint.trans (wrapArgument z).symm)
  refine ⟨k,by linarith,fun j otherTranslate => ?_⟩
  exact_mod_cast (show (j : ℝ) = k by linarith)
abbrev ArcOfLessThanOneTurn := p163_l36

theorem p163_l33 (a r : ℝ) (shortArc : r < 1 / (n.natAbs : ℝ)) :
    Nonempty (Sheets (PowerMap n) (turnArc a r) (PowerKernel n)) := by
  have degreeAtLeastOne : (1 : ℝ) ≤ n.natAbs := by exact_mod_cast Int.natAbs_pos.mpr (NeZero.ne n)
  obtain ⟨openArc,argument,wrapArgument⟩ := chooseContinuousArgument a r (shortArc.le.trans (div_le_self zero_le_one degreeAtLeastOne))
  let root (z : turnArc a r) := Wrap (argument z / n)
  have rootEquation (z) : root z ^ n = z.val := by
    have nonzeroDegree : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    unfold root; rw [wrap_exp,← Circle.exp_zsmul,zsmul_eq_mul,← wrapArgument z,wrap_exp]
    congr 1; field_simp
  refine ⟨sheetsFromSections (example_8_1_3_power n) openArc (fun i z => i.val * root z)
    (by intro i; unfold root; fun_prop) (fun i z => ?_) ?_⟩
  · change (i.val * root z) ^ n = _
    rw [mul_zpow,show i.val ^ n = 1 from i.property,one_mul,rootEquation]
  · intro x z projects
    have powerEquation : x ^ n = z.val := projects
    refine ⟨⟨x / root z,show (x / root z) ^ n = 1 by rw [div_zpow,powerEquation,rootEquation,div_self']⟩,
      div_mul_cancel _ _,fun j otherRoot => Subtype.ext (eq_div_iff_mul_eq'.mpr otherRoot)⟩
abbrev PowerArcSheets := p163_l33

theorem exercise_8_1_133_iso : ∃ e : Circle ≃ₜ Circle, ∀ z, PowerMap (-n) (e z) = PowerMap n z :=
  ⟨Homeomorph.inv Circle,fun z => by change (z⁻¹) ^ (-n) = z ^ n; simp⟩
abbrev InversionReversesDegree := exercise_8_1_133_iso

def exercise_8_1_133_group : Multiplicative (ZMod n.natAbs) ≃* Deck (PowerMap n) := by
  let rotate : PowerKernel n →* Deck (PowerMap n) := {
    toFun := fun i => ⟨Homeomorph.mulLeft i.val,fun x => by
      change (i.val * x) ^ n = x ^ n
      rw [mul_zpow,show i.val ^ n = 1 from i.property,one_mul]⟩
    map_one' := Subtype.ext (Homeomorph.ext fun x => one_mul x)
    map_mul' := fun i j => Subtype.ext (Homeomorph.ext fun x => mul_assoc i.val j.val x) }
  refine (cyclicKernel n).trans (MulEquiv.ofBijective rotate ⟨?_,?_⟩)
  · intro i j e
    exact Subtype.ext (mul_right_cancel (show i.val * 1 = j.val * 1 from
      congrArg (fun f : Deck (PowerMap n) => f.val 1) e))
  · intro f
    have liesInKernel : f.val 1 ^ n = 1 := (f.property 1).trans (one_zpow _)
    exact ⟨⟨f.val 1,liesInKernel⟩,deckDeterminedAt (example_8_1_3_power n) 1 (mul_one _)⟩
abbrev CyclicPowerDeck := exercise_8_1_133_group

theorem exercise_8_1_133_count : Nat.card (Deck (PowerMap n)) = n.natAbs := by
  letI : NeZero n.natAbs := ⟨Int.natAbs_ne_zero.mpr (NeZero.ne n)⟩
  rw [← Nat.card_congr (exercise_8_1_133_group n).toEquiv]
  change Nat.card (ZMod n.natAbs) = _
  rw [Nat.card_eq_fintype_card,ZMod.card]
abbrev PowerDeckOrder := exercise_8_1_133_count

end Laures.ABasicCourseInTopology.Chapter08
