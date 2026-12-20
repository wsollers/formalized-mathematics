import Lebl.TastyBitsOfSeveralComplexVariables.Chapter02.Hartogs

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
open Chapter01 Set Filter Metric Complex
open scoped Topology
variable {n : ℕ} {U D : Set (Space n)} {f : Space n → ℂ}

lemma flat_hole (o : IsOpen U) (d : IsOpen D) (s : D ⊆ U)
    {i j : Fin n} (ne : i ≠ j) {a b : ℂ}
    (hole : ∀ z ∈ U \ D, z i = a ∧ z j = b) (df : DifferentiableOn ℂ f D) :
    p048_l32 D U f := by
  have dense : ∀ x ∈ U, x ∈ closure (D ∩ {y | y j ≠ b}) := by
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro V ov xv
    let l := line x (Pi.single j 1)
    have c := (line_diff x (Pi.single j 1)).continuous.continuousAt (x := 0)
    have h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), l t j ≠ b := by
      by_cases e : x j = b
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa [l,line,e] using (show t ≠ 0 from ht)
      · exact (((continuous_apply j).continuousAt.comp c).eventually_ne
          (by simpa [line])).filter_mono nhdsWithin_le_nhds
    obtain ⟨t,ht,ht'⟩ := (h.and (mem_nhdsWithin_of_mem_nhds
      (c.preimage_mem_nhds ((ov.inter o).mem_nhds (by simpa [line] using And.intro xv hx))))).exists
    exact ⟨l t,ht'.1,Classical.byContradiction fun e => ht (hole _ ⟨ht'.2,e⟩).2,ht⟩
  let F (x : Space n) := limUnder (𝓝[D ∩ {y | y j ≠ b}] x) f
  have m (x) (hx : x ∈ U) := mem_closure_iff_nhdsWithin_neBot.mp (dense x hx)
  have e : EqOn F f D := by
    intro x hx
    haveI := m x (s hx)
    exact ((df.differentiableAt (d.mem_nhds hx)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).limUnder_eq
  refine ⟨s,F,fun x hx => ?_,e⟩
  apply DifferentiableAt.differentiableWithinAt
  by_cases h : x ∈ D
  · exact (df.differentiableAt (d.mem_nhds h)).congr_of_eventuallyEq
      ((eventually_mem_set.mpr (d.mem_nhds h)).mono fun _ hy => e hy)
  let v : Space n := Pi.single i 1
  have c : Continuous (fun z : Space n × ℂ => line z.1 v z.2) := by unfold line; fun_prop
  obtain ⟨r,hr,t⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((line_diff x v).continuous.continuousAt.preimage_mem_nhds
      (o.mem_nhds (show line x v 0 ∈ U by simpa [line])))
  have rim : MapsTo (line x v) (sphere 0 r) D := by
    intro z hz
    by_contra bad
    have eq := (hole _ ⟨t (sphere_subset_closedBall hz),bad⟩).1
    have z0 : z = 0 := by simpa [line,v,(hole x ⟨hx,h⟩).1] using eq
    simp [z0,mem_sphere,hr.ne] at hz
  have tube {K : Set ℂ} {V : Set (Space n)} (k : IsCompact K) (ov : IsOpen V)
      (hm : MapsTo (line x v) K V) : ∀ᶠ y in 𝓝 x, ∀ z ∈ K, line y v z ∈ V :=
    k.eventually_forall_of_forall_eventually fun _ hz =>
      c.continuousAt.preimage_mem_nhds (ov.mem_nhds (hm hz))
  have core := tube (isCompact_closedBall _ _) o (show MapsTo (line x v) (closedBall 0 r) U from t)
  have edge := tube (isCompact_sphere _ _) d rim
  refine (p041_l34 d (of_joint d df) hr rim).congr_of_eventuallyEq ?_
  filter_upwards [o.mem_nhds hx,edge,eventually_eventually_nhds.mpr core] with y hy hy' hy''
  haveI := m y hy
  apply Tendsto.limUnder_eq
  refine ((p041_l34 d (of_joint d df) hr (fun _ hz => hy' _ hz)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hy''] with w hw hw'
  have good (z) (hz : z ∈ closedBall (0 : ℂ) r) :
      DifferentiableAt ℂ (f ∘ line w v) z := by
    refine (df.differentiableAt (d.mem_nhds ?_)).comp z (line_diff w v z)
    by_contra hn
    exact hw.2 (by simpa [line,v,Pi.single_apply,ne.symm] using (hole _ ⟨hw' z hz,hn⟩).2)
  unfold p041_l22
  rw [circleAverage_of_differentiable_on_off_countable countable_empty
    (by rw [abs_of_pos hr]; exact fun z hz => (good z hz).continuousAt.continuousWithinAt)
    (by rw [abs_of_pos hr]; exact fun z hz => good z (ball_subset_closedBall hz.1))]
  simp [line]

theorem corollary_2_1_5 (hn : 2 ≤ n) (o : IsOpen U) (p : Space n) (hp : p ∈ U)
    (df : DifferentiableOn ℂ f (U \ {p})) : p048_l32 (U \ {p}) U f := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  apply flat_hole o (o.sdiff isClosed_singleton) sdiff_subset
    (i := i) (j := j) (a := p i) (b := p j) (by simp [i,j]) _ df
  intro z hz
  have e : z = p := by by_contra he; exact hz.2 ⟨hz.1,he⟩
  simp [e]
abbrev PunctureExtension := @corollary_2_1_5

theorem exercise_2_1_14 {i j : Fin n} (ne : i ≠ j)
    (df : DifferentiableOn ℂ f {z | z i ≠ 0 ∨ z j ≠ 0}) :
    p048_l32 {z | z i ≠ 0 ∨ z j ≠ 0} univ f := by
  refine flat_hole isOpen_univ ?_ (subset_univ _) ne (a := 0) (b := 0) ?_ df
  · exact (isOpen_ne_fun (continuous_apply _) continuous_const).union
      (isOpen_ne_fun (continuous_apply _) continuous_const)
  · intro z hz; simpa using hz.2
abbrev TwoMissingCoordinates := @exercise_2_1_14

theorem exercise_2_1_12_a (o : IsOpen U) (df : DifferentiableOn ℂ f U)
    (meet : ∀ z : Space n, z ≠ 0 → ∃ t : ℂ, t • z ∈ U)
    (inv : ∀ z ∈ U, ∀ t : ℂ, t • z ∈ U → f (t • z) = f z) :
    ∃ c, EqOn f (fun _ => c) U := by
  by_cases h : (0 : Space n) ∈ U
  · exact ⟨f 0,fun z hz => by simpa using (inv z hz 0 (by simpa)).symm⟩
  have nz (z) (hz : z ∈ U) : z ≠ 0 := by rintro rfl; contradiction
  by_cases hn : 2 ≤ n
  · let W := (univ : Set (Space n)) \ {0}
    choose t ht using meet
    let g (x : Space n) := if e : x ≠ 0 then f (t x e • x) else 0
    have val (x) (a : ℂ) (ha : a • x ∈ U) : g x = f (a • x) := by
      have e : x ≠ 0 := by rintro rfl; simp [h] at ha
      have an : a ≠ 0 := by rintro rfl; simp [h] at ha
      simp only [g,dif_pos e]
      simpa [smul_smul,div_mul_cancel₀ _ an] using inv _ ha (t x e / a) (by
        rw [smul_smul,div_mul_cancel₀ _ an]; exact ht x e)
    have dg : DifferentiableOn ℂ g W := by
      intro x hx
      let a := t x hx.2
      have d : DifferentiableAt ℂ (fun z : Space n => a • z) x := by fun_prop
      apply DifferentiableAt.differentiableWithinAt
      refine ((df.differentiableAt (o.mem_nhds (ht x hx.2))).comp x d).congr_of_eventuallyEq ?_
      filter_upwards [d.continuousAt.preimage_mem_nhds (o.mem_nhds (ht x hx.2))] with y hy
      exact val y a hy
    obtain ⟨_,G,dG,e⟩ := corollary_2_1_5 hn isOpen_univ 0 (mem_univ _) dg
    refine ⟨G 0,fun z hz => ?_⟩
    have lim : Tendsto (fun a : ℂ => G (a • z)) (𝓝[≠] 0) (𝓝 (G 0)) := by
      simpa [Function.comp_def] using ((dG.differentiableAt (univ_mem : univ ∈ 𝓝 ((0 : ℂ) • z))).continuousAt.tendsto.comp
        ((show ContinuousAt (fun a : ℂ => a • z) 0 by fun_prop).tendsto.mono_left
          (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))))
    have eq : (fun a : ℂ => G (a • z)) =ᶠ[𝓝[≠] 0] (fun _ => f z) := by
      filter_upwards [self_mem_nhdsWithin] with a ha
      have an : a ≠ 0 := ha
      rw [e (show a • z ∈ W from ⟨trivial,smul_ne_zero an (nz z hz)⟩)]
      simpa [inv_smul_smul₀ an] using val (a • z) a⁻¹ (by simpa [inv_smul_smul₀ an])
    exact tendsto_nhds_unique (lim.congr' eq) tendsto_const_nhds |>.symm
  · by_cases ne : U.Nonempty
    · obtain ⟨x,hx⟩ := ne
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (nz x hx)
      change x i ≠ 0 at hi
      refine ⟨f x,fun y hy => ?_⟩
      have eq : (y i / x i) • x = y := by
        funext j
        rw [show j = i by omega,Pi.smul_apply,smul_eq_mul,div_mul_cancel₀ _ hi]
      simpa [eq] using inv x hx (y i / x i) (by rwa [eq])
    · exact ⟨0,fun x hx => (ne ⟨x,hx⟩).elim⟩
abbrev ConstantOnProjectiveDirections := @exercise_2_1_12_a

theorem exercise_2_1_12_b_example :
    (∀ z : Space 2, ∀ c : ℂ, (c • z) 0 * z 1 = z 0 * (c • z) 1) ∧
    ¬ ∃ a : ℂ, ∀ z : Space 2, z 1 ≠ 0 → z 0 / z 1 = a := by
  refine ⟨by intros; simp; ring,?_⟩
  rintro ⟨a,h⟩
  have x := h ![0,1] (by simp)
  have y := h ![1,1] (by simp)
  simp at x y; exact zero_ne_one (x.trans y.symm)
abbrev ProjectiveQuotient := exercise_2_1_12_b_example

-- Move a small central disc in the second variable into the outer arm.
theorem exercise_2_1_13 {g : Space 3 → ℂ} :
    let A := {z ∈ UnitPolydisc 3 | 1/2 < ‖z 0‖ ∨ 1/2 < ‖z 1‖}
    DifferentiableOn ℂ g A → p048_l32 A (UnitPolydisc 3) g := by
  intro A dg
  let a : ℂ := (3/4 : ℝ)
  have ha : ‖a‖ < 1 := by norm_num [a]
  let T (z : Space 3) : Space 3 := ![z 0,p039_l44 a (z 1),z 2]
  have dT : DifferentiableOn ℂ T (UnitPolydisc 3) := by
    intro z hz
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp [T,p039_l44] <;> first | exact differentiableAt_apply _ _ | skip
    fun_prop (disch := exact (disc_shift ha (p013_l32.mp hz 1)).1)
  have m : MapsTo T (UnitPolydisc 3) (UnitPolydisc 3) := by
    intro z hz
    apply p013_l32.mpr
    intro i
    fin_cases i
    · exact p013_l32.mp hz 0
    · exact (disc_shift ha (p013_l32.mp hz 1)).2.1
    · exact p013_l32.mp hz 2
  have e (z) (hz : z ∈ UnitPolydisc 3) : T (T z) = z := by
    funext i; fin_cases i <;> simp [T,(disc_shift ha (p013_l32.mp hz 1)).2.2]
  have d : ContinuousAt (fun w => ‖p039_l44 a w‖) 0 := by
    unfold p039_l44
    exact (ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)).norm
  obtain ⟨r,hr,b⟩ := Metric.mem_nhds_iff.mp
    (d.eventually (lt_mem_nhds (show 1/2 < ‖p039_l44 a 0‖ by norm_num [p039_l44,a])))
  let H := p049_l09 {0} (1/2) (min r (1/2)) (n := 3)
  have sub : MapsTo T H A := by
    intro x hx
    refine ⟨m hx.1,?_⟩
    rcases hx.2 with l|l
    · exact Or.inl (l 0 rfl)
    · exact Or.inr (b (show x 1 ∈ ball 0 r by
        rw [mem_ball,dist_zero_right]; exact (lt_min_iff.mp (l 1 (by decide))).1))
  obtain ⟨_,F,dF,eq⟩ := theorem_2_1_4 {0} (1/2) (min r (1/2)) (by constructor <;> norm_num)
    ⟨lt_min hr (by norm_num),min_lt_of_right_lt (by norm_num)⟩
    (dg.comp (dT.mono (show H ⊆ UnitPolydisc 3 from fun _ h => h.1)) sub)
  let G := F ∘ T
  have dG := dF.comp dT m
  have left (z) (hz : z ∈ UnitPolydisc 3) (l : 1/2 < ‖z 0‖) : G z = g z := by
    have t : T z ∈ H := ⟨m hz,.inl fun i hi => by
      rw [show i = 0 from hi]; exact l⟩
    exact (eq t).trans (congrArg g (e z hz))
  refine ⟨fun _ hz => hz.1,G,dG,fun z hz => ?_⟩
  rcases hz.2 with l|l
  · exact left z hz.1 l
  let L := fun t => Function.update z 0 t
  have dL : Differentiable ℂ L := update_diff z 0
  have s : MapsTo L (ball 0 1) A := by
    intro t ht
    refine ⟨p013_l32.mpr fun i => ?_,Or.inr (by simpa [L] using l)⟩
    by_cases hi : i = 0
    · simpa [L,hi] using ht
    · simpa [L,hi] using p013_l32.mp hz.1 i
  have hit : a ∈ ball (0:ℂ) 1 := by simpa using ha
  have u := ((dG.comp dL.differentiableOn (s.mono_right (fun _ h => h.1))).analyticOnNhd
    isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      ((dg.comp dL.differentiableOn s).analyticOnNhd isOpen_ball)
      isPreconnected_ball hit (by
        filter_upwards [isOpen_ball.mem_nhds hit,continuous_norm.continuousAt.eventually
          (lt_mem_nhds (show 1/2 < ‖a‖ by norm_num [a]))] with t ht h
        exact left _ (s ht).1 (by simpa [L] using h))
  simpa [L,G] using u (show z 0 ∈ ball (0:ℂ) 1 by simpa using p013_l32.mp hz.1 0)
abbrev OuterArmsFillTridisc := @exercise_2_1_13

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter02
