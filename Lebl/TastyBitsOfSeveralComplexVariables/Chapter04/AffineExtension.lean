import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.GraphHull

/-!
# Extension from affine sections, p. 146

Lebl states the extension property without proof here. We supply the
vanishing needed by the affine flag argument (pp. 148–150). For every
compact holomorphic hull in U, a finite graph embeds it in a compact
set saturated for entire functions, with projection back into a given
neighborhood. We use this twice. The additive Cousin problem on a
region cut out by finitely many entire functions gives local primitives.
Entire approximation on the graph gives the holomorphic corrections
in the exhaustion argument. Finally descend through a coordinate flag.
-/

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan
open Chapter01 Chapter02 Set Filter Function Metric Complex
open scoped Topology ContDiff
variable {n : ℕ} {U V K : Set (Space n)}

lemma chartHull (op : IsOpen U) (full : Full U K) (v : IsOpen V) (inside : K ⊆ V) :
    ∃ (m : ℕ) (S : Set (Space m)) (G : Space n → Space m) (L : Space m → Space n),
      Full univ S ∧ DifferentiableOn ℂ G U ∧ Differentiable ℂ L ∧ LeftInverse L G ∧
      MapsTo G K S ∧ MapsTo L S V := by
  classical
  obtain ⟨A,ca,insideA,small⟩ := exists_compact_between full.compact (op.inter v)
    (subset_inter full.sub inside)
  have sub := small.trans inter_subset_left
  obtain ⟨m,r,G,L,dG,dL,left,insideBox,edge⟩ := encloseGraph op full ca sub insideA
  refine ⟨_,_,G,L,fullGraph op ca sub r G dG L dL left edge,dG,dL,left,?_,?_⟩
  · exact fun z hz => ⟨z,⟨interior_subset (insideA hz),subset_closure (insideBox hz)⟩,rfl⟩
  rintro _ ⟨z,hz,rfl⟩
  rw [left z]
  exact (small hz.1).2

-- Split the pullback of a on the two open patches above V and W.
-- Restrict the two solutions to the graph to split a itself.
lemma separation (op : IsOpen U) : Separate U := by
  intro K full f _ _ V W vo wo left right a da
  have cover : K ⊆ V ∪ W := by
    intro z hz
    rcases le_total ‖f z‖ 1 with small|large
    · exact Or.inl (left ⟨hz,small⟩)
    exact Or.inr (right ⟨hz,large⟩)
  obtain ⟨m,S,G,L,sat,dG,dL,inverse,toS,fromS⟩ := chartHull op full (vo.union wo) cover
  obtain ⟨k,P,valid,hit,inside⟩ := surround sat ((vo.union wo).preimage dL.continuous) fromS
  let A := P ∩ L ⁻¹' V
  let B := P ∩ L ⁻¹' W
  have oa : IsOpen A := (valid.vanish 0).choose.inter (vo.preimage dL.continuous)
  have ob : IsOpen B := (valid.vanish 0).choose.inter (wo.preimage dL.continuous)
  have ab : P = A ∪ B := by
    unfold A B
    rw [← inter_union_distrib_left]
    exact (inter_eq_self_of_subset_left inside).symm
  obtain ⟨b,c,db,dc,agree⟩ := splitOnRegion valid oa ob ab
    (da.comp dL.differentiableOn (fun _ hz => ⟨hz.1.2,hz.2.2⟩))
  refine ⟨U ∩ G ⁻¹' A,U ∩ G ⁻¹' B,b ∘ G,c ∘ G,
    dG.continuousOn.isOpen_inter_preimage op oa,dG.continuousOn.isOpen_inter_preimage op ob,
    ?_,?_,?_,?_,db.comp (dG.mono inter_subset_left) (fun _ h => h.2),
    dc.comp (dG.mono inter_subset_left) (fun _ h => h.2),?_⟩
  · intro z hz
    simpa only [inverse z] using (show L (G z) ∈ V from hz.2.2)
  · intro z hz
    simpa only [inverse z] using (show L (G z) ∈ W from hz.2.2)
  · intro z hz
    exact ⟨full.sub hz.1,hit (toS hz.1),by change L (G z) ∈ V; rw [inverse z]; exact left hz⟩
  · intro z hz
    exact ⟨full.sub hz.1,hit (toS hz.1),by change L (G z) ∈ W; rw [inverse z]; exact right hz⟩
  intro z hz
  simpa only [Pi.sub_apply,comp_apply,inverse z] using agree
    (show G z ∈ A ∩ B from ⟨hz.1.2,hz.2.2⟩)

-- An entire approximant on the graph restricts to a holomorphic
-- function on all of U.
lemma approximate (domain : definition_2_1_1 U) : Approximation U := by
  intro K ck sub V op inside f df ε pos
  obtain ⟨m,S,G,L,sat,dG,dL,inverse,toS,fromS⟩ := chartHull domain.1.1
    (fullHull domain ck sub) op inside
  obtain ⟨g,dg,error⟩ := entireApproximation S sat.compact sat.sub (L ⁻¹' V) (op.preimage dL.continuous)
    (sat.saturated.trans fromS) (f ∘ L) (df.comp dL.differentiableOn (mapsTo_preimage _ _)) ε pos
  refine ⟨g ∘ G,(differentiableOn_univ.mp dg).comp_differentiableOn dG,fun z hz => ?_⟩
  simpa only [comp_apply,inverse z] using error (G z) (toS (subsetHull sub hz))

theorem scalarVanishing (domain : definition_2_1_1 U) (q : ℕ) (positive : 1 ≤ q) :
    Subsingleton (Dolbeault domain.1.1 0 q) :=
  reduction domain (compactSolve domain (separation domain.1.1)) (approximate domain) q positive

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cartan

namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Set
variable {n k : ℕ} {U : Set (Space n)}

/-- Theorem 4.4.2, p. 139. The forward implication uses the supplied
vanishing proof above. For the reverse implication Lebl refers to the
coordinate Bézout argument of Theorem 4.5.6. -/
theorem theorem_4_4_2 (domain : Chapter00.p006_l08 U) :
    definition_2_1_1 U ↔
      ∀ q, 1 ≤ q → q ≤ n - 1 → Subsingleton (Dolbeault domain.1 0 q) := by
  constructor
  · intro holomorphy q positive _
    exact Cartan.scalarVanishing holomorphy q positive
  intro vanishing
  exact theorem_4_4_2_reverse domain (fun q positive below =>
    vanishing q positive (by omega))
abbrev DomainOfHolomorphyIffIntermediateVanishing := @theorem_4_4_2

/-- Page 139, lines 42–43. Lebl omits the proof. Use scalar vanishing
in every positive barred degree, then apply Exercise 4.4.6 to the
coefficients indexed by the unbarred differentials. -/
theorem p139_l42 (domain : definition_2_1_1 U) (p q : ℕ) (positive : 1 ≤ q) :
    Subsingleton (Dolbeault domain.1.1 p q) :=
  (exercise_4_4_6 domain.1.1).mp (Cartan.scalarVanishing domain q positive) p
abbrev DolbeaultVanishingOnDomainsOfHolomorphy := @p139_l42

/-- Page 146, lines 16–17. Every function holomorphic on an affine
section of a domain of holomorphy extends holomorphically to the domain. -/
theorem p146_l16 (domain : definition_2_1_1 U) (A : AffineChart k n) : p146_l12 A U := by
  have rankBound := LinearMap.finrank_le_finrank_of_injective (f := A.axes.toLinearMap) A.left.injective
  have small : k ≤ n := by
    simpa only [Space,p013_l04,Module.finrank_pi,Fintype.card_fin] using rankBound
  exact extensionThroughCodimension A small domain.1.1 (fun j pos _ => Cartan.scalarVanishing domain j pos)
abbrev AffineExtensionOnDomainsOfHolomorphy := @p146_l16

/-- Remark 4.5.8(viii), p. 151, repeats both implications of Theorem
4.4.2, with the same range of intermediate barred degrees. -/
abbrev remark_4_5_8_viii := @theorem_4_4_2
abbrev IntermediateDolbeaultCriterion := @remark_4_5_8_viii

/-- Remark 4.5.8(ix), p. 151. The nonzero direction identifies a
one-coordinate chart with the parametrized line. For the converse
use Lebl's pole at a point of contact from Theorem 4.5.7. -/
theorem remark_4_5_8_ix (domain : Chapter00.p006_l08 U) :
    definition_2_1_1 U ↔ p150_l24 U := by
  refine ⟨?_,theorem_4_5_7 domain⟩
  intro holomorphy a v nonzero f hol
  let axis : Space 1 →ₗ[ℂ] Space n := (LinearMap.proj 0).smulRight v
  have injective : Function.Injective axis := by
    intro x y same
    have difference : (x 0 - y 0) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr same
    have equal := sub_eq_zero.mp ((smul_eq_zero.mp difference).resolve_right nonzero)
    funext i
    fin_cases i
    exact equal
  obtain ⟨projection,left⟩ := axis.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr injective)
  let chart : AffineChart 1 n := ⟨a,axis.toContinuousLinearMap,projection.toContinuousLinearMap,
    fun z => DFunLike.congr_fun left z⟩
  have intrinsic : p146_l07 chart U (fun z => f (z 0)) :=
    hol.comp (f := fun z : Space 1 => z 0) (by fun_prop) (fun _ hz => hz)
  obtain ⟨F,dF,agree⟩ := p146_l16 holomorphy chart _ intrinsic
  exact ⟨F,dF,fun t ht => agree (show (fun _ => t) ∈ place chart ⁻¹' U from ht)⟩
abbrev DomainOfHolomorphyIffLineExtension := @remark_4_5_8_ix

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
