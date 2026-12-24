import Lebl.TastyBitsOfSeveralComplexVariables.Chapter06.SheetMultiplicity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
open Set Filter Chapter01 SheetSelection ComponentRecovery Polynomial Metric
open scoped Topology

namespace ExceptionalSet

variable {n l : ℕ} {V X Y : Set (Space (n+1))} {p : Space (n+1)}

/-- The argument at the end of the proof of Theorem 6.6.5.
An n-dimensional patch in a hypersurface agrees somewhere
with the whole regular locus, by Exercise 6.6.4. -/
lemma smaller (analytic : Subvariety V X) (pure : PureDimension X n)
    (inc : Y ⊆ X) (dense : X ⊆ closure (X \ Y)) (chart : GraphAt Y p l) : l < n := by
  have full : GlobalDimension X n := by
    obtain ⟨z,m⟩ := (lemma_6_5_10_nonempty analytic ⟨p,inc chart.1⟩).1
    exact ⟨⟨z,pure z m⟩,fun k ⟨x,h⟩ => chart_dimension_le h (pure x ⟨k,h⟩)⟩
  have le : l ≤ n := by
    by_contra bad
    have dim := dimension_bound chart
    obtain rfl : l = n+1 := by omega
    obtain ⟨_,i,g,h,_⟩ := chart
    have onto : Function.Surjective i := Finite.injective_iff_surjective.mp i.injective
    have interior : X ∈ 𝓝 p := by
      filter_upwards [(axes i).continuous.continuousAt.eventually h] with x hx
      have e : g (axes i x) = x := by
        funext j
        obtain ⟨r,rfl⟩ := onto j
        exact congrFun hx.2.2 r
      exact inc (e ▸ hx.2.1)
    exact Nat.not_succ_le_self n (full.2 ⟨p,interior_chart interior⟩)
  apply lt_of_le_of_ne le
  intro eq
  subst l
  let M := {z | GraphAt Y z n}
  have manifold : ComplexSubmanifold M n := by
    intro z h
    apply graph_germ _ h
    filter_upwards [p185_l17 h] with w hw
    exact propext ⟨hw,fun hz => hz.1⟩
  obtain ⟨O,_,near,agree⟩ := exercise_6_6_4 analytic full (show M ⊆ X from
    fun _ h => inc h.1) manifold
  obtain ⟨z,hz⟩ := closure_nonempty_iff.mp (show (closure (M ∩ O)).Nonempty from
    ⟨p,near chart⟩)
  have reg : z ∈ Reg X := Eq.mp (agree z hz).self_of_nhds hz.1
  obtain ⟨k,g⟩ := reg
  exact (mem_closure_iff_frequently.mp (dense g.1))
    (((agree z hz).and (p185_l17 g)).mono fun w h hw =>
      hw.2 (show w ∈ M from Eq.mpr h.1 ⟨k,h.2 hw.1⟩).1)

lemma singular (analytic : Subvariety V X) (pure : PureDimension X n)
    (chart : GraphAt (Sing X) p l) : l < n := by
  apply smaller analytic pure sdiff_subset ?_ chart
  intro z hz
  apply closure_mono _ (regular_accumulates (analytic.2.2 _ (analytic.2.1 hz)) hz)
  rintro w ⟨k,h⟩
  exact ⟨h.1,fun m => m.2 ⟨k,h⟩⟩


def above (Z : Set (Space n)) (D : Set ℂ) (P : Space n → ℂ[X]) :=
  {z ∈ tube Z D | (P (base z)).eval (z 0) = 0}

/-- Away from collisions, restrict the sheets to a coordinate
patch of the base. At collisions choose a smaller patch of
maximal geometric count first. -/
lemma lift {Z U : Set (Space n)} {D : Set ℂ} {P : Space n → ℂ[X]} {m : ℕ}
    (poly : WeierstrassPolynomial U m P) (d : IsOpen D) (sub : Z ⊆ U)
    (hit : ∀ x ∈ Z, ∃ w ∈ D, (P x).eval w = 0)
    {x : Space n} (chart : GraphAt Z x l) : ∃ z, GraphAt (above Z D P) z l := by
  classical
  obtain ⟨member,i,g,h,left⟩ := chart
  obtain ⟨V,hV,o,a⟩ := _root_.mem_nhds_iff.mp
    (h.and ((h.self_of_nhds.1.continuousAt).eventually
      (show ∀ᶠ z in 𝓝 (g (axes i x)), ∀ᶠ w in 𝓝 z, w ∈ Z → g (axes i w) = w by
        rw [left.self_of_nhds member]
        exact eventually_eventually_nhds.mpr left)))
  let F := fun y : Space l × ℂ => (P (g y.1)).eval y.2
  have diff : DifferentiableOn ℂ F (V ×ˢ D) := by
    intro y hy
    exact (((weier_diff poly D).differentiableAt ((poly.1.prod d).mem_nhds
      ⟨sub (hV hy.1).1.2.1,hy.2⟩)).comp y
      (((hV hy.1).1.1.comp y differentiableAt_fst).prodMk differentiableAt_snd)).differentiableWithinAt
  have roots (y) (mbr : y ∈ V) : zerosAt F D y ⊆ ((P (g y)).roots.toFinset : Set ℂ) :=
    fun _ h => Multiset.mem_toFinset.mpr
      ((mem_roots (poly.2.2.1 _ (sub (hV mbr).1.2.1)).1.ne_zero).mpr h.2)
  have fin (y) (mbr : y ∈ V) := (Finset.finite_toSet _).subset (roots y mbr)
  let c := fun y => (zerosAt F D y).ncard
  have bound : BddAbove (c '' V) := by
    refine ⟨m,?_⟩
    rintro _ ⟨y,b,rfl⟩
    have le := ncard_le_ncard (roots y b) (Finset.finite_toSet _)
    rw [ncard_coe_finset] at le
    exact le.trans ((Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans_eq (poly.2.2.1 _ (sub (hV b).1.2.1)).2))
  obtain ⟨k,⟨y,b,rfl⟩,max⟩ := bound.exists_isGreatest_of_nonempty
    (show (c '' V).Nonempty from ⟨_,_,a,rfl⟩)
  let A := {t ∈ V | c y ≤ c t}
  have openA : IsOpen A := p179_l03_open o d diff fin (c y)
  have onA (t) (ht : t ∈ A) : (zerosAt F D t).Finite ∧ c t = c y :=
    ⟨fin t ht.1,le_antisymm (max (mem_image_of_mem c ht.1)) ht.2⟩
  obtain ⟨W,T,α,_,_,w,my,inc,_,images,data⟩ := exercise_6_3_2 openA d
    (diff.mono (Set.prod_mono (show A ⊆ V from inter_subset_left) Subset.rfl))
    (show y ∈ A from ⟨b,le_rfl⟩) onA
  obtain ⟨t,mt,e⟩ := hit _ (hV b).1.2.1
  obtain ⟨j,_⟩ := (images _ my).subset (show t ∈ zerosAt F D y from ⟨mt,e⟩)
  let L := fun z => (Fin.cons (α j z) (g z) : Space (n+1))
  let I : Fin l ↪ Fin (n+1) := i.trans ⟨Fin.succ,Fin.succ_injective _⟩
  have img (z) (hz : z ∈ W) : L z ∈ above Z D P := by
    have root := (images _ hz).symm.subset (mem_range_self j)
    have pos : base (L z) = g z := project (fun _ => α j z) _
    exact ⟨⟨pos.symm ▸ (hV (inc hz).1).1.2.1,root.1⟩,by rw [pos]; exact root.2⟩
  have identity (z) (hz : z ∈ W) : axes I (L z) = z := (hV (inc hz).1).1.2.2
  refine ⟨L y,img y my,I,L,?_,?_⟩
  · rw [identity y my]
    filter_upwards [w.1.eventually_mem my] with z hz
    have da := (data j).2.2.2.1.differentiableAt (w.1.mem_nhds hz)
    refine ⟨differentiableAt_pi.mpr ?_,img z hz,identity z hz⟩
    intro a
    cases a using Fin.cases with
    | zero => exact da
    | succ a => exact differentiableAt_pi.mp (hV (inc hz).1).1.1 a
  · have position := (data j).2.2.1 my
    have loc : ∀ᶠ z in 𝓝 (L y), axes I z ∈ W :=
      (axes I).continuous.continuousAt.eventually (w.1.eventually_mem ((identity y my).symm ▸ my))
    have ht : ∀ᶠ z in 𝓝 (L y), z 0 ∈ T j :=
      (continuous_apply 0).continuousAt.eventually ((data j).1.eventually_mem position)
    have back : ∀ᶠ z in 𝓝 (L y), base z ∈ Z → g (axes I z) = base z := by
      have lim : Tendsto base (𝓝 (L y)) (𝓝 (g y)) := by
        rw [← show base (L y) = g y from project (fun _ => α j y) _]
        exact base.continuous.tendsto _
      exact lim.eventually (show ∀ᶠ z in 𝓝 (g y), z ∈ Z → g (axes i z) = z from
        (hV b).2)
    filter_upwards [loc,ht,back] with z hz ht' eq
    intro mem
    have b := eq mem.1.1
    have van : F (axes I z,z 0) = 0 := by simp only [F,b]; exact mem.2
    obtain ⟨_,ne,fac⟩ := (data j).2.2.2.2.2 _ hz _ ht'
    rw [van] at fac
    have height := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp fac.symm).resolve_left ne))
    unfold L
    rw [b,← height,ComponentFactor.join_base]


end ExceptionalSet

open ExceptionalSet SheetMultiplicity

/-- Example 6.6.4. In a prepared cylinder the exceptional
set contains the singular locus. The codimension assertion
applies when the exceptional set is nonempty. -/
theorem p190_l28 {n m k : ℕ} {U : Set (Space n)} {D : Set ℂ}
    {P : Space n → ℂ[X]} {Δ : Space n → ℂ}
    (u : Chapter00.Domain U) (d : Chapter00.Domain D)
    (poly : WeierstrassPolynomial U m P)
    (inside : ∀ x ∈ U, ∀ t ∈ (P x).roots, t ∈ D)
    (discr : p178_l09 U D (fun z => (P z.1).eval z.2) k Δ) :
    let Y := {z ∈ locus U D P | Δ (base z) = 0}
    Sing (locus U D P) ⊆ Y ∧ Subvariety (tube U D) Y ∧ (Y = ∅ ∨ Codimension Y 2) := by
  intro Y
  obtain ⟨analytic,pure⟩ := regularLocus u d poly
  have sub : Y ⊆ locus U D P := fun _ h => h.1
  have smallerY {l : ℕ} {p} (chart : GraphAt Y p l) : l < n := by
    apply smaller analytic pure sub _ chart
    apply (awayDense u d discr.1 discr.2.1 poly analytic pure (fun _ h => h.2)).trans
    exact closure_mono fun _ h => ⟨h.1,fun a => h.2.1.2 a.2⟩
  refine ⟨?_,?_,?_⟩
  · rintro p ⟨hp,sing⟩
    refine ⟨hp,?_⟩
    by_contra ne
    have mem : p ∈ locus U D P ∩ tube (regularSet U Δ) D := ⟨hp,⟨hp.1.1,ne⟩,hp.1.2⟩
    exact sing ⟨n,(p188_l23 analytic pure u d.1 Subset.rfl (weier_diff poly D)
      (fun _ _ h => h.2) discr mem).1 (mem_connectedComponentIn mem)⟩
  · let f : Bool → Space (n+1) → ℂ :=
      fun b z => if b then (P (base z)).eval (z 0) else Δ (base z)
    refine eqns (openTube u.1 d.1) (fun _ h => h.1.1) f ?_ ?_
    · rintro (_|_)
      · exact discr.1.comp base.differentiable.differentiableOn fun _ h => h.1
      · exact (weier_diff poly D).comp
          (base.differentiable.prodMk (differentiable_apply 0)).differentiableOn fun _ h => h
    · intro z hz
      refine ⟨fun h b => ?_,fun h => ⟨⟨hz,h true⟩,h false⟩⟩
      cases b
      · exact h.2
      · exact h.1.2
  rcases Y.eq_empty_or_nonempty with empty | ⟨p,hp⟩
  · exact Or.inl empty
  right
  let Z := {x ∈ U | Δ x = 0}
  have mem : base p ∈ Z := ⟨hp.1.1.1,hp.2⟩
  have pos : m ≠ 0 := by
    intro zero
    have mon := poly.2.2.1 _ mem.1
    have root := hp.1.2
    rw [mon.1.natDegree_eq_zero.mp (mon.2.trans zero),eval_one] at root
    exact one_ne_zero root
  have hit (x) (hx : x ∈ Z) : ∃ w ∈ D, (P x).eval w = 0 := by
    obtain ⟨mon,deg⟩ := poly.2.2.1 _ hx.1
    obtain ⟨w,root⟩ := IsAlgClosed.exists_root (P x) (by
      rw [degree_eq_natDegree mon.ne_zero,deg]; exact_mod_cast pos)
    exact ⟨w,inside _ hx.1 _ ((mem_roots mon.ne_zero).mpr root),root⟩
  have same : above Z D P = Y := by
    ext z
    exact ⟨fun h => ⟨⟨⟨h.1.1.1,h.1.2⟩,h.2⟩,h.1.1.2⟩,
      fun h => ⟨⟨⟨h.1.1.1,h.2⟩,h.1.1.2⟩,h.1.2⟩⟩
  cases n with
  | zero =>
    have e : EqOn Δ 0 U := fun x _ => (congrArg Δ (Subsingleton.elim x (base p))).trans mem.2
    exact (discr.2.1 e).elim
  | succ n =>
    have dense : Z ⊆ closure {x | GraphAt Z x n} :=
      (theorem_1_6_2 u (of_joint u.1 discr.1) discr.2.1).2.trans
        (closure_mono fun _ h => from_axis_graph h)
    obtain ⟨x,hx⟩ := closure_nonempty_iff.mp
      (show (closure {x | GraphAt Z x n}).Nonempty from ⟨_,dense mem⟩)
    obtain ⟨z,hz⟩ := ExceptionalSet.lift poly d.1 (show Z ⊆ U from inter_subset_left) hit hx
    rw [same] at hz
    exact ⟨n,⟨⟨z,hz⟩,fun _ ⟨_,h⟩ => Nat.le_of_lt_succ (smallerY h)⟩,rfl⟩
abbrev DiscriminantContainsSingularLocus := @p190_l28


end Lebl.TastyBitsOfSeveralComplexVariables.Chapter06
