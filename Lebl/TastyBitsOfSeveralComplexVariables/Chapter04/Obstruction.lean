import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Cousin
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter04.Consequences
import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.ThinSets

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
open Chapter01 Chapter02 Complex Set Function Filter Metric
open scoped ContDiff Topology ComplexConjugate
variable {n : ℕ} {U W V : Set (Space n)} {z w : Space n → ℂ}

def twoPatches (o : IsOpen U) (a : Differentiable ℂ z) (b : Differentiable ℂ w)
    (ne : ∀ x ∈ U, z x ≠ 0 ∨ w x ≠ 0) : Cover U Bool where
  W i := U ∩ {x | (if i then w x else z x) ≠ 0}
  op i := by
    cases i
    · exact o.inter (isOpen_ne_fun a.continuous continuous_const)
    exact o.inter (isOpen_ne_fun b.continuous continuous_const)
  sub _ := inter_subset_left
  hit x hx := (ne x hx).elim (fun h => ⟨false,hx,h⟩) fun h => ⟨true,hx,h⟩

def edge (z w : Space n → ℂ) (i j : Bool) (x : Space n) :=
  if i = j then 0 else if i then -(z x * w x)⁻¹ else (z x * w x)⁻¹

lemma good_edges (o : IsOpen U) (a : Differentiable ℂ z) (b : Differentiable ℂ w)
    (ne : ∀ x ∈ U, z x ≠ 0 ∨ w x ≠ 0) :
    definition_4_6_1 (twoPatches o a b ne) (edge z w) := by
  refine ⟨fun i j => ?_,fun i j x _ _ => ?_,fun i j k x _ _ _ => ?_⟩
  · cases i <;> cases j
    · exact differentiableOn_const (c := (0 : ℂ))
    · exact (a.mul b).differentiableOn.inv fun _ h => mul_ne_zero h.1.2 h.2.2
    · exact ((a.mul b).differentiableOn.inv fun _ h => mul_ne_zero h.2.2 h.1.2).neg
    exact differentiableOn_const (c := (0 : ℂ))
  · cases i <;> cases j <;> simp [edge]
  cases i <;> cases j <;> cases k <;> simp [edge]

lemma glue_pair (A : Cover U Bool) {f g : Space n → ℂ}
    (a : DifferentiableOn ℂ f (A.W false)) (b : DifferentiableOn ℂ g (A.W true))
    (e : EqOn f g (A.W false ∩ A.W true)) :
    ∃ F, DifferentiableOn ℂ F U ∧ EqOn F f (A.W false) ∧ EqOn F g (A.W true) := by
  let v (i : Bool) := if i then g else f
  obtain ⟨F,t⟩ := glue A.W v (by
    intro i j x hx
    cases i <;> cases j
    · rfl
    · exact e hx
    · exact (e ⟨hx.2,hx.1⟩).symm
    rfl)
  refine ⟨F,fun x hx => ?_,t false,t true⟩
  obtain ⟨i,hx⟩ := A.hit _ hx
  have d : DifferentiableOn ℂ (v i) (A.W i) := by cases i; exact a; exact b
  have u := (A.op i).mem_nhds hx
  exact ((d.differentiableAt u).congr_of_eventuallyEq
    ((t i).eventuallyEq_of_mem u)).differentiableWithinAt

theorem p153_l14 (o : IsOpen U) (a : Differentiable ℂ z) (b : Differentiable ℂ w)
    (ne : ∀ x ∈ U, z x ≠ 0 ∨ w x ≠ 0)
    (h : p151_l34 (twoPatches o a b ne) (edge z w)) :
    ∃ F G : Space n → ℂ, DifferentiableOn ℂ F U ∧ DifferentiableOn ℂ G U ∧
      ∀ x ∈ U, w x * F x - z x * G x = 1 := by
  let A := twoPatches o a b ne
  obtain ⟨f,d,t⟩ := h
  have e {x} (hx : x ∈ A.W false ∩ A.W true) :
      f false x - f true x = (z x * w x)⁻¹ := t false true hx
  have zi : DifferentiableOn ℂ (fun x => (z x)⁻¹) (A.W false) :=
    a.differentiableOn.inv fun _ h => h.2
  have wi : DifferentiableOn ℂ (fun x => (w x)⁻¹) (A.W true) :=
    b.differentiableOn.inv fun _ h => h.2
  obtain ⟨F,r,l,k⟩ := glue_pair A (a.differentiableOn.mul (d false))
    ((a.differentiableOn.mul (d true)).add wi) (by
      intro x hx
      have m : z x ≠ 0 := hx.1.2
      have n : w x ≠ 0 := hx.2.2
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
      rw [sub_eq_iff_eq_add.mp (e hx)]; field_simp; ring)
  obtain ⟨G,s,u,v⟩ := glue_pair A ((b.differentiableOn.mul (d false)).sub zi)
    (b.differentiableOn.mul (d true)) (by
      intro x hx
      have m : z x ≠ 0 := hx.1.2
      have n : w x ≠ 0 := hx.2.2
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
      rw [sub_eq_iff_eq_add.mp (e hx)]; field_simp; ring)
  refine ⟨F,G,r,s,fun x hx => ?_⟩
  rcases ne x hx with h|h
  · rw [l ⟨hx,h⟩,u ⟨hx,h⟩]; simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]; field_simp; ring
  rw [k ⟨hx,h⟩,v ⟨hx,h⟩]; simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]; field_simp; ring
abbrev SplitTransitionGivesBezout := @p153_l14

lemma obstruction (o : IsOpen U) (a : Differentiable ℂ z) (b : Differentiable ℂ w)
    (ne : ∀ x ∈ U, z x ≠ 0 ∨ w x ≠ 0) (p : patch U W V)
    {x} (hx : x ∈ W) (l : z x = 0) (t : w x = 0) :
    ¬ p151_l34 (twoPatches o a b ne) (edge z w) := by
  intro d
  obtain ⟨f,g,r,s,e⟩ := p153_l14 o a b ne d
  obtain ⟨v,⟨y,hy⟩,sub,u,k⟩ := p
  obtain ⟨F,i,j⟩ := k _ r
  obtain ⟨G,m,q⟩ := k _ s
  have eq : EqOn (fun y => w y * F y - z y * G y) (fun _ => 1) W := by
    apply p025_l23 u (of_joint u.1 ((b.differentiableOn.mul i).sub (a.differentiableOn.mul m)))
      (of_joint u.1 (differentiableOn_const _)) (sub hy).2
    filter_upwards [v.mem_nhds hy] with y h
    simp only [Pi.sub_apply,Pi.mul_apply]
    rw [j h,q h,e y (sub h).1]
  simpa [l,t] using eq hx

theorem exercise_4_4_10 {D : Set (Space 2)} (u : Chapter00.p006_l08 D)
    (h : Subsingleton (Dolbeault u.1 0 1)) : definition_2_1_1 D := by
  refine ⟨u,fun W V p x hx => ?_⟩
  by_contra no
  let z (y : Space 2) := y 0 - x 0
  let w (y : Space 2) := y 1 - x 1
  have ne : ∀ y ∈ D, z y ≠ 0 ∨ w y ≠ 0 := by
    intro y hy
    by_contra! e
    have : y = x := by
      funext i; fin_cases i
      · exact sub_eq_zero.mp e.1
      exact sub_eq_zero.mp e.2
    exact no (this ▸ hy)
  exact obstruction u.1 (z := z) (w := w) (by unfold z; fun_prop) (by unfold w; fun_prop)
    ne p hx (sub_self _) (sub_self _) (theorem_4_6_5 u.1 h (good_edges _ _ _ _))
abbrev FirstVanishingForcesPlanePairHolomorphy := @exercise_4_4_10

def puncture : Set (Space 2) := univ \ {0}
lemma puncture_domain : Chapter00.p006_l08 puncture := by
  have rank : 1 < Module.rank ℝ (Space 2) := by
    rw [← Module.finrank_eq_rank]
    have h : 1 < Module.finrank ℝ (Space 2) := by
      simp [Space,p013_l04,Module.finrank_pi_fintype,finrank_real_complex]
    exact_mod_cast h
  exact ⟨isOpen_univ.sdiff isClosed_singleton,
    by simpa [puncture,compl_eq_univ_sdiff] using isConnected_compl_singleton_of_one_lt_rank rank (0 : Space 2)⟩

lemma puncture_patch : patch puncture univ puncture := by
  refine ⟨puncture_domain.1,puncture_domain.2.nonempty,fun _ h => ⟨h,mem_univ _⟩,
    ⟨isOpen_univ,isConnected_univ⟩,fun f d => ?_⟩
  exact (corollary_2_1_5 le_rfl isOpen_univ 0 (mem_univ _) d).2

lemma coord_ne (x) (hx : x ∈ puncture) : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  by_contra! e
  apply hx.2
  change x = 0
  funext i; fin_cases i; exact e.1; exact e.2

def punctureCover := twoPatches puncture_domain.1
  (z := fun z => z 0) (w := fun z => z 1) (by fun_prop) (by fun_prop) coord_ne

theorem example_4_6_3 :
    let h := edge (fun z : Space 2 => z 0) (fun z => z 1)
    definition_4_6_1 punctureCover h ∧ ¬ p151_l34 punctureCover h := by
  exact ⟨good_edges _ _ _ _,obstruction _ _ _ _ puncture_patch (mem_univ 0) rfl rfl⟩
abbrev PunctureCousinObstruction := example_4_6_3

theorem p140_l07 (z w : ℂ) (a : z ≠ 0) (b : w ≠ 0) :
    let r := z * conj z + w * conj w
    conj w / (z*r) - (-conj z / (w*r)) = (z*w)⁻¹ := by
  have p : z * conj z + w * conj w ≠ 0 := by
    rw [mul_conj,mul_conj,← ofReal_add]
    exact ofReal_ne_zero.mpr (add_pos (normSq_pos.mpr a) (normSq_pos.mpr b)).ne'
  dsimp
  rw [← one_div]
  field_simp [p]
  <;> ring_nf
  rw [← add_mul, mul_inv_cancel₀]
  simpa [add_comm,mul_comm] using p
abbrev RadialSplittingIdentity := p140_l07

theorem example_4_4_3 : ¬ Subsingleton (Dolbeault puncture_domain.1 0 1) := by
  intro e
  exact example_4_6_3.2 (theorem_4_6_5 puncture_domain.1 e example_4_6_3.1)
abbrev FirstCohomologyOfPuncturedPair := example_4_4_3

def radialPrimitive (i : Bool) (x : Space 2) :=
  let r := x 0 * conj (x 0) + x 1 * conj (x 1)
  if i then -conj (x 0) / (x 1 * r) else conj (x 1) / (x 0 * r)

theorem p140_l15 :
    ∃ g : FormOne 2, (∀ i, ContDiffOn ℝ ∞ (g i) puncture) ∧ Compatible puncture g ∧
      (∀ i, Solves (punctureCover.W i) g (radialPrimitive i)) ∧
      ¬ ∃ u, Solves puncture g u := by
  let A := punctureCover
  let r (x : Space 2) := x 0 * conj (x 0) + x 1 * conj (x 1)
  have ne (x) (hx : x ∈ puncture) : r x ≠ 0 := by
    unfold r
    rw [mul_conj,mul_conj,← ofReal_add]
    apply ofReal_ne_zero.mpr
    rcases coord_ne x hx with h|h
    · exact (add_pos_of_pos_of_nonneg (normSq_pos.mpr h) (normSq_nonneg _)).ne'
    exact (add_pos_of_nonneg_of_pos (normSq_nonneg _) (normSq_pos.mpr h)).ne'
  have proj (j : Fin 2) : ContDiff ℝ ∞ (fun z : Space 2 => z j) := by fun_prop
  have smooth (j : Fin 2) : ContDiff ℝ ∞ (fun z : Space 2 => conj (z j)) :=
    conjCLE.contDiff.comp (proj j)
  have dr : ContDiff ℝ ∞ r := ((proj 0).mul (smooth 0)).add
    ((proj 1).mul (smooth 1))
  have d (i) : ContDiffOn ℝ ∞ (radialPrimitive i) (A.W i) := by
    cases i <;> unfold radialPrimitive <;> simp only [Bool.false_eq_true,if_false,if_true,div_eq_mul_inv]
    · exact (smooth 1).contDiffOn.mul (((proj 0).mul dr).contDiffOn.inv
        (fun x hx => mul_ne_zero hx.2 (ne x hx.1)))
    exact (smooth 0).neg.contDiffOn.mul (((proj 1).mul dr).contDiffOn.inv
      (fun x hx => mul_ne_zero hx.2 (ne x hx.1)))
  have eq (i j) : EqOn (fun x => radialPrimitive i x - radialPrimitive j x)
      (edge (fun x => x 0) (fun x => x 1) i j) (A.W i ∩ A.W j) := by
    intro x hx
    cases i <;> cases j
    · simp [edge]
    · exact p140_l07 _ _ hx.1.2 hx.2.2
    · exact (neg_sub _ _).symm.trans (congrArg Neg.neg (p140_l07 _ _ hx.2.2 hx.1.2))
    simp [edge]
  obtain ⟨g,s,c,t⟩ := p154_l06 A d fun i j => (example_4_6_3.1.1 i j).congr (eq i j)
  refine ⟨g,s,c,t,?_⟩
  rintro ⟨u,h⟩
  exact example_4_6_3.2 ⟨fun i x => radialPrimitive i x - u x,
    fun i => p145_l03 (A.op i) (t i) (solve_restrict h (A.sub i)),
    fun i j x hx => by dsimp only; rw [sub_sub_sub_cancel_right]; exact eq i j hx⟩
abbrev ExplicitNonexactRadialForm := p140_l15

theorem exercise_4_4_11_patch (o : IsOpen U) (p : patch U W V) (h : (0 : Space n) ∈ W)
    (i j : Fin n) (a : ∀ x ∈ U, x i ≠ 0 ∨ x j ≠ 0) :
    ¬ Subsingleton (Dolbeault o 0 1) := by
  have di : Differentiable ℂ (fun x : Space n => x i) := by fun_prop
  have dj : Differentiable ℂ (fun x : Space n => x j) := by fun_prop
  exact fun v => obstruction o di dj a p h rfl rfl (theorem_4_6_5 o v (good_edges o di dj a))
abbrev ExtensionPatchObstructsFirstVanishing := @exercise_4_4_11_patch

-- Any pair of coordinate axes works. Take the first two for the
-- statement on p. 140. A negative eigenvalue supplies a tangent
-- eigenvector with strictly negative Levi quadratic form.
theorem exercise_4_4_11 (smooth : SmoothBoundary U)
    {r : Space n → ℝ} (definer : oriented ∞ U 0 r)
    (negative : ∃ v ∈ ComplexTangent r 0, (ComplexHessian r 0 v v).re < 0)
    (i j : Fin n) (avoid : ∀ x ∈ U, x i ≠ 0 ∨ x j ≠ 0) :
    ¬ Subsingleton (Dolbeault smooth.1 0 1) := by
  obtain ⟨v,tangent,sign⟩ := negative
  obtain ⟨s,positive,V,continuation⟩ :=
    (theorem_2_3_11 smooth definer tangent sign).1
  exact exercise_4_4_11_patch smooth.1 continuation (mem_ball_self positive) i j avoid

abbrev NegativeLeviObstructsFirstVanishing := @exercise_4_4_11

theorem exercise_4_4_8_nonempty {D K : Set (Space 2)} (u : Chapter00.p006_l08 D)
    (k : IsCompact K) (s : K ⊆ D) (m : K.Nonempty) :
    ¬ Subsingleton (Dolbeault (u.1.sdiff k.isClosed) 0 1) := by
  obtain ⟨p,hp⟩ := m
  have o := u.1.sdiff k.isClosed
  intro b
  let z (y : Space 2) := y 0 - p 0
  let w (y : Space 2) := y 1 - p 1
  have ne (y) (hy : y ∈ D \ K) : z y ≠ 0 ∨ w y ≠ 0 := by
    by_contra! t
    have eq : y = p := by
      funext i; fin_cases i; exact sub_eq_zero.mp t.1; exact sub_eq_zero.mp t.2
    exact hy.2 (eq.symm ▸ hp)
  have a : Differentiable ℂ z := by unfold z; fun_prop
  have c : Differentiable ℂ w := by unfold w; fun_prop
  obtain ⟨F,G,d,e,eq⟩ := p153_l14 o a c ne (theorem_4_6_5 o b (good_edges _ _ _ _))
  obtain ⟨f,H,h,l,kH,x⟩ := p136_l03 le_rfl u.1 k s d
  obtain ⟨g,J,r,t,kJ,y⟩ := p136_l03 le_rfl u.1 k s e
  let A : Cover (univ : Set (Space 2)) Bool := {
    W := fun i => if i then Kᶜ else D
    op := by intro i; cases i; exact u.1; exact k.isClosed.isOpen_compl
    sub := fun _ => subset_univ _
    hit := by
      intro t _
      by_cases v : t ∈ K
      · exact ⟨false,s v⟩
      exact ⟨true,v⟩ }
  obtain ⟨L,dL,eL,mL⟩ := glue_pair A
    (((c.differentiableOn.mul h).sub (a.differentiableOn.mul r)).sub
      (differentiableOn_const (c := (1:ℂ))))
    ((c.differentiableOn.mul l).sub (a.differentiableOn.mul t)) (by
      intro v hv
      have t₀ : v ∈ D \ K := hv
      have i := eq v t₀
      rw [← x t₀,← y t₀] at i
      simp only [Pi.sub_apply,Pi.mul_apply,z,w] at i ⊢
      linear_combination i)
  have kc : HasCompactSupport L := by
    have hc : IsCompact (K ∪ (tsupport H ∪ tsupport J)) := k.union (IsCompact.union kH kJ)
    refine hc.of_isClosed_subset (isClosed_tsupport L) (closure_minimal ?_ hc.isClosed)
    intro v hv
    by_contra bad
    have i : v ∉ K := fun t => bad (Or.inl t)
    have j : H v = 0 := by
      by_contra ne
      exact bad (Or.inr (Or.inl (subset_closure (show v ∈ support H from ne))))
    have u : J v = 0 := by
      by_contra ne
      exact bad (Or.inr (Or.inr (subset_closure (show v ∈ support J from ne))))
    exact hv (by rw [mL i,Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,j,u]; ring)
  have zero := exterior_zero isOpen_univ isPreconnected_univ (unbounded_space (0 : Fin 2))
    dL kc (mem_univ p)
  rw [eL (s hp)] at zero
  simp [z,w] at zero
abbrev NonemptyHoleCreatesCohomology := @exercise_4_4_8_nonempty

theorem exercise_4_4_8_counterexample :
    let D := (univ : Set (Space 2))
    let K := (∅ : Set (Space 2))
    Chapter00.p006_l08 D ∧ IsCompact K ∧ K ⊆ D ∧
      ∃ o : IsOpen (D \ K), Subsingleton (Dolbeault o 0 1) :=
  ⟨⟨isOpen_univ,isConnected_univ⟩,isCompact_empty,empty_subset _,
    theorem_4_4_5 (a := 0) (by simpa using p141_l06 (0 : Space 2)) 0 le_rfl⟩
abbrev EmptyHoleException := exercise_4_4_8_counterexample

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter04
