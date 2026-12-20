import Zorich.MathematicalAnalysis1.AppendixF.Regularity
import Zorich.MathematicalAnalysis1.Chapter08.Tangent
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace Zorich.MathematicalAnalysis1.AppendixF
noncomputable section
open Chapter07 Chapter08 Filter Topology Set Module
open scoped ContDiff
variable {m n k : ℕ}

theorem problem_f_6_a_scalar {F : ℝ × ℝ → ℝ} {a b : ℝ} {W : Set (ℝ × ℝ)}
    (w : W ∈ 𝓝 (a,b)) (z : F (a,b) = 0) (c : ContinuousAt F (a,b))
    (d : ∀ p ∈ W, DifferentiableAt ℝ (fun t => F (p.1,t)) p.2)
    (v : ContinuousAt (fun q => vertical F q 1) (a,b)) (i : vertical F (a,b) 1 ≠ 0) :
    ∃ (g : ℝ → ℝ) (U V : Set ℝ), U ∈ 𝓝 a ∧ V ∈ 𝓝 b ∧ U ×ˢ V ⊆ W ∧
      MapsTo g U V ∧ g a = b ∧ ContinuousAt g a ∧
      (∀ x y, ((x,y) ∈ U ×ˢ V ∧ F (x,y) = 0) ↔ x ∈ U ∧ y = g x) ∧
      (DifferentiableAt ℝ F (a,b) →
        HasDerivAt g (-horizontal F (a,b) 1 / vertical F (a,b) 1) a) := by
  have vary : ContinuousAt (vertical F) (a,b) := by
    apply continuousAt_clm_apply.mpr
    intro t
    have scale (q) : vertical F q t = t * vertical F q 1 := by
      simpa using (vertical F q).map_smul t 1
    simp_rw [scale]
    exact continuousAt_const.mul v
  have h : Regular F (a,b) := ⟨z,c,Eventually.mono w d,vary,scalarUnit _ i⟩
  obtain ⟨g,U,V,uo,vo,p,sub,maps,base,ct,graph⟩ := equation_f_9 h w
  have u := uo.mem_nhds p.1
  have r := vo.mem_nhds p.2
  refine ⟨g,U,V,u,r,sub,maps,base,ct,graph,fun df => ?_⟩
  have br := Branch.of_graph u r base ct graph
  have der := (equation_f_14 br (by rw [base]; exact df)
    (by rw [base]; exact h.unit)).hasDerivAt
  rw [base] at der
  convert! der using 1
  simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply, neg_div]
  congr 1
  symm
  rw [h.unit.inverse_apply_eq]
  have e (t : ℝ) : vertical F (a,b) t = t * vertical F (a,b) 1 := by
    simpa using (vertical F (a,b)).map_smul t 1
  rw [e, div_mul_cancel₀ _ i]
abbrev SingleEquationInTwoScalars := @problem_f_6_a_scalar

def dependentMatrix (F : Point m × Point n → Point n) (p : Point m × Point n) :=
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  LinearMap.toMatrix e e (vertical F p).toLinearMap

theorem p614_l32 (F : Point m × Point n → Point n) (p : Point m × Point n)
    (i j : Fin n) : dependentMatrix F p i j = vertical F p (p447_l32 j) i := by
  simp [dependentMatrix, LinearMap.toMatrix_apply, p447_l32]
abbrev DependentJacobianEntry := @p614_l32

theorem p614_l32_cont (F : Point m × Point n → Point n) (p : Point m × Point n) :
    ContinuousAt (vertical F) p ↔
      ∀ i j, ContinuousAt (fun q => dependentMatrix F q i j) p := by
  simp_rw [p614_l32]
  rw [continuousAt_clm_apply]
  constructor
  · exact fun h i j => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.continuousAt.comp (h (p447_l32 j))
  · intro h u
    have col (j : Fin n) : ContinuousAt (fun q => vertical F q (p447_l32 j)) p := by
      let e : Point n ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
      rw [e.toHomeomorph.isInducing.continuousAt_iff]
      exact continuousAt_pi.mpr fun i => h i j
    have lin : ContinuousAt (fun q => ∑ j, u j • vertical F q (p447_l32 j)) p :=
      tendsto_finsetSum _ fun j _ => ((continuousAt_const (y := u j)).smul (col j)).tendsto
    rw [← p447_l39 u]
    simp_rw [map_sum, map_smul]
    exact lin
abbrev ContinuityOfEveryDependentEntry := @p614_l32_cont

theorem problem_f_6_a_system {F : Point m × Point n → Point n} {p : Point m × Point n}
    {W : Set (Point m × Point n)} (w : W ∈ 𝓝 p) (z : F p = 0) (c : ContinuousAt F p)
    (d : ∀ q ∈ W, DifferentiableAt ℝ (fun y => F (q.1,y)) q.2)
    (v : ∀ i j, ContinuousAt (fun q => dependentMatrix F q i j) p)
    (det : (dependentMatrix F p).det ≠ 0) :
    ∃ (g : Point m → Point n) (U : Set (Point m)) (V : Set (Point n)),
      U ∈ 𝓝 p.1 ∧ V ∈ 𝓝 p.2 ∧ U ×ˢ V ⊆ W ∧ MapsTo g U V ∧ g p.1 = p.2 ∧
      ContinuousAt g p.1 ∧
      (∀ x y, ((x,y) ∈ U ×ˢ V ∧ ∀ i, F (x,y) i = 0) ↔ x ∈ U ∧ ∀ j, y j = g x j) ∧
      (DifferentiableAt ℝ F p → DifferentiableAt ℝ g p.1 ∧ ∀ i : Fin n, ∀ j : Fin m,
        (∑ k, dependentMatrix F p i k * fderiv ℝ g p.1 (p447_l32 j) k) =
          -horizontal F p (p447_l32 j) i) := by
  unfold dependentMatrix at det
  simp only [LinearMap.det_toMatrix] at det
  have inv : (vertical F p).IsInvertible :=
    ⟨(vertical F p).toContinuousLinearEquivOfDetNeZero det, by simp⟩
  have h : Regular F p := ⟨z,c,Eventually.mono w d,(p614_l32_cont F p).mpr v,inv⟩
  obtain ⟨g,U,V,uo,vo,mbr,sub,maps,base,ct,graph⟩ := equation_f_9 h w
  have u := uo.mem_nhds mbr.1
  have r := vo.mem_nhds mbr.2
  refine ⟨g,U,V,u,r,sub,maps,base,ct,?_,fun df => ?_⟩
  · intro x y
    have eq (z t : Point n) : (∀ i, z i = t i) ↔ z = t :=
      ⟨fun k => by ext i; exact k i, by rintro rfl i; rfl⟩
    simpa only [← eq, PiLp.zero_apply] using graph x y
  · have br := Branch.of_graph u r base ct graph
    have der := equation_f_14 br (by rw [base]; exact df) (by rw [base]; exact inv)
    rw [base] at der
    refine ⟨der.differentiableAt, fun i j => ?_⟩
    let t := fderiv ℝ g p.1 (p447_l32 j)
    have e : vertical F p t = -horizontal F p (p447_l32 j) := by
      unfold t
      rw [der.fderiv, ContinuousLinearMap.neg_apply, ContinuousLinearMap.comp_apply,
        map_neg, inv.self_apply_inverse]
    calc
      _ = vertical F p (∑ k, t k • p447_l32 k) i := by
        let pr : Point n →L[ℝ] ℝ := EuclideanSpace.proj i
        change _ = pr (vertical F p (∑ k, t k • p447_l32 k))
        rw [map_sum, map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [p614_l32, map_smul, map_smul, smul_eq_mul, mul_comm]
        <;> rfl
      _ = _ := by rw [p447_l39, e] <;> rfl
abbrev CoordinateImplicitSystem := @problem_f_6_a_system

theorem problem_f_6_b_linear (A : Point m →L[ℝ] Point n) (mn : n < m)
    (rank : finrank ℝ A.range = n) :
    {x | A x = 0} = (A.ker : Set (Point m)) ∧
      finrank ℝ A.ker = m-n ∧ finrank ℝ (Point m ⧸ A.ker) = n := by
  have top : A.range = ⊤ := Submodule.eq_top_of_finrank_eq (rank.trans p447_l36.symm)
  have dim := p544_l35 (k := m-n) A top (by omega)
  have q := A.ker.finrank_quotient_add_finrank
  rw [p447_l36, dim] at q
  exact ⟨rfl, dim, by omega⟩
abbrev KernelDimensionAndQuotientCodimension := @problem_f_6_b_linear

private lemma splitTail (u : Point (k+n)) :
    (EuclideanSpace.finAddEquivProd (n := k) (m := n) u).2 = 0 ↔ slice k u := by
  have coord (j : Fin n) :
      (EuclideanSpace.finAddEquivProd (n := k) (m := n) u).2 j = u (Fin.natAdd k j) := by
    change u (finSumFinEquiv (Sum.inr j)) = _
    rw [finSumFinEquiv_apply_right]
  constructor
  · intro h i hi
    let j : Fin n := ⟨i.val-k,by omega⟩
    have e : i = Fin.natAdd k j := by ext; simp [j]; omega
    rw [e, ← coord, h] <;> rfl
  · intro h
    ext j
    rw [coord]
    exact h _ (by simp)

-- Complete a surjective row block with coordinates of the projection to its kernel.
-- No rank normal form or prior choice of a nonvanishing coordinate minor is needed.
theorem p614_l35 {F : Point (k+n) → Point n} {x : Point (k+n)}
    (d : DifferentiableAt ℝ F x) (r : finrank ℝ (fderiv ℝ F x).range = n) :
    ∃ P : Point (k+n) →L[ℝ] Point k,
      let φ := fun y => EuclideanSpace.finAddEquivProd.symm (P y, F y)
      (fderiv ℝ φ x).IsInvertible ∧ ∀ y, F y = 0 ↔ slice k (φ y) := by
  let A := fderiv ℝ F x
  have top : A.range = ⊤ := Submodule.eq_top_of_finrank_eq (r.trans p447_l36.symm)
  have dim : finrank ℝ A.ker = k := p544_l35 A top (by omega)
  obtain ⟨Q,hQ⟩ := A.ker_closedComplemented_of_finiteDimensional_range
  let e : A.ker ≃L[ℝ] Point k :=
    ((stdOrthonormalBasis ℝ A.ker).reindex (finCongr dim)).repr.toContinuousLinearEquiv
  let P := e.toContinuousLinearMap.comp Q
  let T : (Point k × Point n) ≃L[ℝ] Point (k+n) := EuclideanSpace.finAddEquivProd.symm
  let L := T.toContinuousLinearMap.comp (P.prod A)
  have inject : Function.Injective L := by
    intro u v h
    have eq : (P u,A u) = (P v,A v) := T.injective h
    have w : u-v ∈ A.ker := by
      change A (u-v) = 0
      have a : A u = A v := congrArg Prod.snd eq
      rw [map_sub, a, sub_self]
    have q : Q u = Q v := e.injective (congrArg Prod.fst eq)
    have nil : (⟨u-v,w⟩ : A.ker) = 0 := by
      rw [← hQ ⟨u-v,w⟩]
      change Q (u-v) = 0
      rw [map_sub,q,sub_self]
    exact sub_eq_zero.mp (congrArg Subtype.val nil)
  have bij : Function.Bijective L :=
    ⟨inject, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).mp inject⟩
  refine ⟨P, ?_⟩
  let φ := fun y => T (P y, F y)
  change (fderiv ℝ φ x).IsInvertible ∧ ∀ y, F y = 0 ↔ slice k (φ y)
  have der : HasFDerivAt φ L x :=
    T.toContinuousLinearMap.hasFDerivAt.comp x (P.hasFDerivAt.prodMk d.hasFDerivAt)
  refine ⟨⟨(LinearEquiv.ofBijective L.toLinearMap bij).toContinuousLinearEquiv,
    by rw [der.fderiv]; rfl⟩, fun y => ?_⟩
  rw [← splitTail]
  simp [φ, T]
abbrev CompleteIndependentRowsByLinearCoordinates := @p614_l35

private lemma smoothPatch {φ : Point m → Point m} {x : Point m} {s : Set (Point m)}
    {p : ℕ∞ω} (hp : p ≠ 0) (o : IsOpen s) (hx : x ∈ s) (c : ContDiffOn ℝ p φ s)
    (i : (fderiv ℝ φ x).IsInvertible) :
    ∃ U V g, x ∈ U ∧ U ⊆ s ∧ (∀ y ∈ U, (fderiv ℝ φ y).IsInvertible) ∧
      definition_8_6_1 p U V φ g := by
  have d := c.contDiffAt (o.mem_nhds hx)
  have near := (d.continuousAt_fderiv hp).eventually (p612_l21 i)
  obtain ⟨L,e⟩ := i
  have der : HasFDerivAt φ (L : Point m →L[ℝ] Point m) x := by
    rw [e]; exact (d.differentiableAt hp).hasFDerivAt
  let H := d.toOpenPartialHomeomorph φ der hp
  have sourceMem : H.source ∈ 𝓝 x := H.open_source.mem_nhds (d.mem_toOpenPartialHomeomorph_source der hp)
  obtain ⟨U,hU,u,ux⟩ := mem_nhds_iff.mp (inter_mem sourceMem (inter_mem (o.mem_nhds hx) near))
  have sub : U ⊆ H.source := fun _ h => (hU h).1
  have t : U ⊆ s := fun _ h => (hU h).2.1
  have left (y) (hy : y ∈ U) : H.symm (φ y) = y := H.left_inv (sub hy)
  refine ⟨U,φ '' U,H.symm,ux,t,fun _ h => (hU h).2.2,u,H.isOpen_image_of_subset_source u sub,
    mapsTo_image _ _,?_,left,?_,c.mono t,?_⟩
  · rintro _ ⟨y,hy,rfl⟩; rwa [left y hy]
  · rintro _ ⟨y,hy,rfl⟩; rw [left y hy]
  · rintro _ ⟨y,hy,rfl⟩
    have cy := c.contDiffAt (o.mem_nhds (t hy))
    obtain ⟨B,hB⟩ := (show (fderiv ℝ φ y).IsInvertible from (hU hy).2.2)
    have dy : HasFDerivAt H (B : Point m →L[ℝ] Point m) (H.symm (φ y)) := by
      rw [left y hy,hB]; exact (cy.differentiableAt hp).hasFDerivAt
    exact (H.contDiffAt_symm (H.map_source (sub hy)) dy (by rw [H.left_inv (sub hy)]; exact cy)).contDiffWithinAt

theorem p614_l35_patch {F : Point (k+n) → Point n} {x : Point (k+n)}
    {s : Set (Point (k+n))} {p : ℕ∞ω} (hp : p ≠ 0) (o : IsOpen s) (hx : x ∈ s)
    (c : ContDiffOn ℝ p F s) (rank : finrank ℝ (fderiv ℝ F x).range = n) :
    ∃ P : Point (k+n) →L[ℝ] Point k,
      let φ := fun y => EuclideanSpace.finAddEquivProd.symm (P y, F y)
      ∃ U V g, x ∈ U ∧ U ⊆ s ∧ (∀ y ∈ U, (fderiv ℝ φ y).IsInvertible) ∧
        definition_8_6_1 p U V φ g ∧ ∀ y, F y = 0 ↔ slice k (φ y) := by
  obtain ⟨P,i,eq⟩ := p614_l35 ((c.contDiffAt (o.mem_nhds hx)).differentiableAt hp) rank
  let T : (Point k × Point n) ≃L[ℝ] Point (k+n) := EuclideanSpace.finAddEquivProd.symm
  have d : ContDiffOn ℝ p (fun y => T (P y,F y)) s :=
    T.toContinuousLinearMap.contDiff.comp_contDiffOn (P.contDiff.contDiffOn.prodMk c)
  obtain ⟨U,V,g,h,t,u,e⟩ := smoothPatch hp o hx d i
  exact ⟨P,U,V,g,h,t,u,e,eq⟩
abbrev IndependentCompletionAcrossOneNeighborhood := @p614_l35_patch

theorem p614_l36 {F : Point m → Point n} {s : Set (Point m)} {p : ℕ∞ω}
    (hp : p ≠ 0) (mn : n ≤ m) (o : IsOpen s) (c : ContDiffOn ℝ p F s)
    (rank : ∀ x ∈ s, F x = 0 → finrank ℝ (fderiv ℝ F x).range = n) :
    definition_8_7_1 p (m-n) {x ∈ s | F x = 0} := by
  suffices ∀ k : ℕ, m = k+n → definition_8_7_1 p k {x ∈ s | F x = 0} from
    this (m-n) (by omega)
  intro k mk
  subst m
  apply p539_l14 (by omega)
  rintro x ⟨hx,z⟩
  obtain ⟨P,U,V,g,h,t,_,e,eq⟩ := p614_l35_patch hp o hx c (rank x hx z)
  refine ⟨U,V,_,g,h,e,fun y hy => ?_⟩
  exact (and_iff_right (t hy)).trans (eq y)
abbrev RegularLevelAsCubeSurface := @p614_l36

-- Put the prescribed block first, and append the kernel coordinates. The
-- coordinate permutation is linear, so no constant-rank normal form is needed.
theorem exercise_8_6_4_c {F : Point (k+n) → Point n} {x : Point (k+n)}
    {s : Set (Point (k+n))} (o : IsOpen s) (hx : x ∈ s)
    (c : ContDiffOn ℝ 1 F s) (rank : finrank ℝ (fderiv ℝ F x).range = n) :
    ∃ P : Point (k+n) →L[ℝ] Point k, ∀ᶠ y in 𝓝 x,
      let G := fun z => (F z, P z)
      (fderiv ℝ G y).IsInvertible ∧ definition_8_6_2 G y := by
  obtain ⟨P,U,V,g,xu,us,inv,chart,_⟩ := p614_l35_patch one_ne_zero o hx c rank
  let φ := fun y => EuclideanSpace.finAddEquivProd.symm (P y, F y)
  let T : Point (k+n) ≃L[ℝ] Point n × Point k :=
    EuclideanSpace.finAddEquivProd.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.prodComm ℝ _ _)
  let G := fun z => (F z, P z)
  have eq : G = T ∘ φ := by
    funext y
    simp [G, T, φ]
  refine ⟨P, ?_⟩
  filter_upwards [chart.1.mem_nhds xu] with y hy
  obtain ⟨L,hL⟩ := inv y hy
  have d : HasFDerivAt φ L.toContinuousLinearMap y := by
    rw [hL]
    exact ((chart.2.2.2.2.2.2.1.contDiffAt (chart.1.mem_nhds hy)).differentiableAt
      one_ne_zero).hasFDerivAt
  have dg : fderiv ℝ G y = (L.trans T).toContinuousLinearMap := by
    rw [eq]
    exact (T.hasFDerivAt.comp y d).fderiv
  refine ⟨⟨L.trans T, dg.symm⟩, proposition_8_6_1_a G y
    ((c.contDiffAt (o.mem_nhds (us hy))).prodMk P.contDiff.contDiffAt) ?_⟩
  unfold p523_l10
  have top : (fderiv ℝ G y).range = ⊤ := by
    rw [dg]
    exact LinearMap.range_eq_top.mpr (L.trans T).surjective
  rw [top, finrank_top]
abbrev AppendIndependentCoordinates := @exercise_8_6_4_c

-- Translation handles a regular level at an arbitrary target value.
theorem p540_l33 {F : Point m → Point n} {s : Set (Point m)} {p : ℕ∞ω}
    (hp : p ≠ 0) (mn : n ≤ m) (o : IsOpen s) (c : ContDiffOn ℝ p F s)
    (b : Point n) (rank : ∀ x ∈ s, F x = b → finrank ℝ (fderiv ℝ F x).range = n) :
    definition_8_7_1 p (m-n) {x ∈ s | F x = b} := by
  have h := p614_l36 hp mn o (c.sub (contDiffOn_const (c := b))) (by
    intro x hx e
    change finrank ℝ (fderiv ℝ (fun y => F y - b) x).range = n
    rw [fderiv_sub_const]
    exact rank x hx (sub_eq_zero.mp e))
  simpa only [sub_eq_zero] using h
abbrev RegularConstraintSurface := @p540_l33

theorem problem_f_6_b_smooth {F : Point m → Point n} {p : ℕ∞ω} (mn : n < m)
    (hp : p ≠ 0) (c : ContDiff ℝ p F)
    (z : F 0 = 0) (rank : ∀ x, finrank ℝ (fderiv ℝ F x).range = n) :
    (F ⁻¹' {0}).Nonempty ∧ definition_8_7_1 p (m-n) (F ⁻¹' {0}) ∧
      m-(m-n) = n ∧ ∀ x ∈ F ⁻¹' {0},
        finrank ℝ (fderiv ℝ F x).ker = m-n ∧
        finrank ℝ (Point m ⧸ (fderiv ℝ F x).ker) = n := by
  have h := p614_l36 hp mn.le isOpen_univ c.contDiffOn
    (fun x _ _ => rank x)
  refine ⟨⟨0,z⟩, ?_, by omega, fun x _ => (problem_f_6_b_linear _ mn (rank x)).2⟩
  simpa only [mem_univ, true_and, preimage, mem_singleton_iff] using h
abbrev SmoothZeroSetDimensionAndCodimension := @problem_f_6_b_smooth

end
end Zorich.MathematicalAnalysis1.AppendixF
