import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Graphs
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Complex Metric
open scoped Topology ContDiff

-- In dimension one, look at the divided difference in two variables.
-- A zero off the diagonal violates injectivity; zeros confined to the
-- diagonal would force the ordinary derivative to vanish on an open disc.
theorem p044_l19 {D : Set ℂ} {g : ℂ → ℂ} {a : ℂ} (ho : IsOpen D)
    (hd : DifferentiableOn ℂ g D) (hi : InjOn g D) (ha : a ∈ D) : deriv g a ≠ 0 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (ho.mem_nhds ha) ((hd.continuousOn.continuousAt (ho.mem_nhds ha)
      ).preimage_mem_nhds (ball_mem_nhds (g a) one_pos)))
  let V := ball a (r/4)
  have haV : a ∈ V := mem_ball_self (by positivity)
  have hv : V ⊆ D := fun _ h => (hs (ball_subset_ball (by linarith) h)).1
  let S := {x : Space 2 | x 0 ∈ V ∧ x 1 ∈ V}
  let Q (x : Space 2) := dslope g (x 0) (x 1)
  have hS : IsOpen S := ((show IsOpen V from isOpen_ball).preimage (show Continuous (fun z : Space 2 => z 0) by fun_prop)).inter
    ((show IsOpen V from isOpen_ball).preimage (show Continuous (fun z : Space 2 => z 1) by fun_prop))
  have hh : definition_1_1_2 S Q := by
    refine ⟨fun x hx => ⟨2 / (r/2),?_⟩,fun x hx i => ?_⟩
    · filter_upwards [hS.mem_nhds hx] with z hz
      have hsub : ball (z 0) (r/2) ⊆ ball a r := fun w hw =>
        (dist_triangle w (z 0) a).trans_lt (by linarith [mem_ball.mp hw,mem_ball.mp hz.1])
      apply norm_dslope_le_div_of_mapsTo_ball (hd.mono (hsub.trans (fun _ h => (hs h).1)))
      · intro w hw
        apply (dist_triangle _ (g a) _).trans
        have he : z 0 ∈ ball a r := hsub (mem_ball_self (by positivity))
        linarith [mem_ball.mp (hs (hsub hw)).2,mem_ball.mp (hs he).2,dist_comm (g a) (g (z 0))]
      · exact (dist_triangle _ a _).trans_lt (by
          linarith [mem_ball.mp hz.1,mem_ball.mp hz.2,dist_comm a (z 0)])
    · have sym (u v : ℂ) : dslope g u v = dslope g v u := by
        by_cases e : u = v
        · rw [e]
        rw [dslope_of_ne _ (Ne.symm e),dslope_of_ne _ e,slope_comm]
      have H {u v} (hu : u ∈ V) (hv' : v ∈ V) : DifferentiableAt ℂ (dslope g u) v :=
        ((Complex.differentiableOn_dslope (ho.mem_nhds (hv hu))).mpr hd).differentiableAt
          (ho.mem_nhds (hv hv'))
      fin_cases i
      · erw [show slice Q x 0 = dslope g (x 1) by funext t; simp [slice,Q,sym t (x 1)]]
        exact H hx.2 hx.1
      · erw [show slice Q x 1 = dslope g (x 0) by funext t; simp [slice,Q]]
        exact H hx.1 hx.2
  intro hz
  let p : Space 2 := fun _ => a
  have hp : p ∈ S := ⟨haV,haV⟩
  have hq := exercise_1_2_21 le_rfl hS hh hp (by simp [p,Q,hz])
  rcases ((hd.deriv ho).analyticOnNhd ho a ha).eventually_eq_zero_or_eventually_ne_zero with he|he
  · obtain ⟨s,hs',hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds ha) he)
    have hb : ball a s ⊆ D := fun _ h => (hsub h).1
    obtain ⟨b,hb',hne⟩ := ((eventually_mem_set.mpr
      (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hs'))).and
      (eventually_mem_set.mpr (self_mem_nhdsWithin (s := {a}ᶜ)))).exists
    exact hne (hi (hb hb') ha (isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball _ _).isPreconnected (hd.mono hb) (fun _ h => (hsub h).2)
        hb' (mem_ball_self hs')))
  obtain ⟨W,hW,h⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp he
  apply hq
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hS.mem_nhds hp),
    mem_nhdsWithin_of_mem_nhds ((continuous_apply 0).continuousAt.preimage_mem_nhds hW)]
    with z hne hz' hw
  intro eq
  have e : z 1 = z 0 := hi (hv hz'.2) (hv hz'.1) (sub_eq_zero.mp (by
    rw [← sub_smul_dslope]; change _ • Q z = 0; rw [eq,smul_zero]))
  have hn : z 0 ≠ a := fun h' => hne (by funext j; fin_cases j <;> simp [p,e,h'])
  exact h ⟨hw,hn⟩ (by simpa [Q,e] using eq)
abbrev UnivalentDerivativeNonzero := @p044_l19

-- Normalize the unit factor before using the principal logarithm; the
-- original factor may take a negative real value at the base point.
theorem p044_l15 {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a)
    (hn : ¬ ∀ᶠ z in 𝓝 a, f z = f a) :
    ∃ (d : ℕ) (g G : ℂ → ℂ), 0 < d ∧ g a = 0 ∧ AnalyticAt ℂ g a ∧
      (∀ᶠ z in 𝓝 a, G (g z) = z ∧ f z = f a + g z ^ d) ∧
      (∀ᶠ w in 𝓝 0, g (G w) = w ∧ DifferentiableAt ℂ G w) ∧
      ((∃ V ∈ 𝓝 a, InjOn f V) ↔ d = 1) := by
  obtain ⟨d,u,hu,h₀,he⟩ :=
    (hf.sub (analyticAt_const (v := f a))).exists_eventuallyEq_pow_smul_nonzero_iff.mpr
      (by simpa [sub_eq_zero] using hn)
  have hd : d ≠ 0 := by
    intro e
    apply h₀; simpa [e] using he.self_of_nhds.symm
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  let b (z : ℂ) := exp ((log (u a) + log (u z / u a)) / d)
  let g (z : ℂ) := (z-a) * b z
  have ha : AnalyticAt ℂ (fun z => u z / u a) a := hu.div_const
  have hb : AnalyticAt ℂ b a :=
    (analyticAt_const.add (ha.clog (by simp [div_self h₀]))).div_const.cexp'
  have hg : AnalyticAt ℂ g a := (analyticAt_id.sub analyticAt_const).mul hb
  have hg₀ : g a = 0 := by simp [g]
  have hg' : HasDerivAt g (b a) a := by
    simpa [g,Pi.mul_def] using! ((hasDerivAt_id' a).sub_const a).mul hb.differentiableAt.hasDerivAt
  have eq : ∀ᶠ z in 𝓝 a, f z = f a + g z ^ d := by
    filter_upwards [he,hu.continuousAt.eventually_ne h₀] with z hz hz'
    have hb' : b z ^ d = u z := by
      rw [show b z = exp ((log (u a) + log (u z / u a)) / d) from rfl,
        ← Complex.exp_nat_mul, mul_div_cancel₀ _ hd', exp_add, exp_log h₀,
        exp_log (div_ne_zero hz' h₀), mul_div_cancel₀ _ h₀]
    change f z - f a = (z-a)^d • u z at hz
    simpa [g,mul_pow,hb',smul_eq_mul,add_comm] using sub_eq_iff_eq_add.mp hz
  obtain ⟨V,hV,ho,haV⟩ := _root_.mem_nhds_iff.mp hg.eventually_analyticAt
  let L := (b a) • (1 : ℂ →L[ℂ] ℂ)
  have hL : HasFDerivAt g L a := hasFDerivAt_iff_hasDerivAt.mpr (by simpa [L] using hg')
  obtain ⟨G,hl,hr⟩ := local_inverse ho
    (fun z hz => (hV hz).differentiableAt.differentiableWithinAt) haV hL
    (by
      intro x y h
      apply mul_left_cancel₀ (show b a ≠ 0 from exp_ne_zero _)
      simpa [L] using h)
  rw [hg₀] at hr
  refine ⟨d,g,G,Nat.pos_of_ne_zero hd,hg₀,hg,hl.and eq,hr,?_⟩
  constructor
  · rintro ⟨S,hS,hi⟩
    obtain ⟨W,hW,hw,hwa⟩ := _root_.mem_nhds_iff.mp (inter_mem hS hf.eventually_analyticAt)
    have hne := p044_l19 hw
      (fun z hz => (hW hz).2.differentiableAt.differentiableWithinAt)
      (hi.mono (fun _ h => (hW h).1)) hwa
    by_contra h
    apply hne
    rw [((hg'.pow d).const_add (f a) |>.congr_of_eventuallyEq eq).deriv]
    simp [hg₀,zero_pow (by omega : d-1 ≠ 0)]
  · intro h
    refine ⟨_,hl.and eq,?_⟩
    intro x hx y hy e
    have eg : g x = g y := by simpa [hx.2,hy.2,h] using e
    exact hx.1.symm.trans ((congrArg G eg).trans hy.1)
abbrev LocalPowerCoordinate := @p044_l15

variable {n : ℕ}
private def omitAxis (i : Fin (n+1)) : Space (n+1) →L[ℂ] Space n :=
  ContinuousLinearMap.pi (fun j => ContinuousLinearMap.proj (i.succAbove j))

private def insertZero (i : Fin (n+1)) : Space n →L[ℂ] Space (n+1) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => Fin.insertNth (α := fun _ => ℂ) i 0 x
      map_add' := by
        intro x y; funext k
        by_cases e : k = i
        · simp [e]
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
        simp
      map_smul' := by
        intro t x; funext k
        by_cases e : k = i
        · simp [e]
        obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq e
        simp }

private lemma split_eq {x y : Space (n+1)} (i : Fin (n+1)) (he : x i = y i)
    (ho : omitAxis i x = omitAxis i y) : x = y := by
  funext k
  by_cases h : k = i
  · rwa [h]
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq h
  exact congrFun ho j

private lemma insert_at (i : Fin (n+1)) (x : Space n) : insertZero i x i = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℂ) i 0 x

private lemma drop_insert (i : Fin (n+1)) (x : Space n) : omitAxis i (insertZero i x) = x :=
  funext fun j => Fin.insertNth_apply_succAbove (α := fun _ => ℂ) i 0 x j

-- Both sides of a chart are restrictions of ambient maps. This makes
-- compatibility on intersections a statement about ordinary derivatives.
structure GraphChart (X : Set (Space (n+1))) where
  U : Set (Space (n+1))
  B : Set (Space n)
  proj : Space (n+1) →L[ℂ] Space n
  graph : Space n → Space (n+1)
  openU : IsOpen U
  openB : IsOpen B
  diff : DifferentiableOn ℂ graph B
  forward : MapsTo proj (U ∩ {x | p042_l43 X x}) B
  backward : MapsTo graph B (U ∩ {x | p042_l43 X x})
  left : LeftInvOn graph proj (U ∩ {x | p042_l43 X x})
  right : LeftInvOn proj graph B

theorem p043_l03 (X : Set (Space (n+1))) :
    (∀ a, p042_l43 X a → ∃ c : GraphChart X, a ∈ c.U) ∧
    (∀ c d : GraphChart X, DifferentiableOn ℂ (d.proj ∘ c.graph) c.B ∧
      ContDiffOn ℝ ∞ (d.proj ∘ c.graph) c.B) ∧
    Module.finrank ℂ (Space n) = n ∧ Module.finrank ℝ (Space n) = 2*n := by
  refine ⟨?_,?_,by simp [Space,p013_l04,Module.finrank_pi],
    by simp [Space,p013_l04,Module.finrank_pi_fintype,Nat.mul_comm]⟩
  · rintro a ⟨_,i,g,V,W,hV,hW,ha,ha',hg,hm,he⟩
    let P := omitAxis i
    let A := fun x => a + insertZero i (x - P a)
    have dA : Differentiable ℂ A := by unfold A; fun_prop
    have pa (x) : P (A x) = x := by simp [A,P,drop_insert]
    have pu (z : Space (n+1)) (t) : P (update z i t) = P z :=
      funext fun j => update_of_ne (i.succAbove_ne j) _ _
    have eu (z : Space (n+1)) (t) : update (A (P z)) i t = update z i t :=
      split_eq i (by simp) (by change P _ = P _; rw [pu,pu,pa])
    let B := A ⁻¹' V
    let T := P ⁻¹' B
    let U := T ∩ (fun z => z i) ⁻¹' W
    let G := fun x => update (A x) i (g (A x))
    have hB : IsOpen B := hV.preimage dA.continuous
    have hT : IsOpen T := hB.preimage P.continuous
    have hU : IsOpen U := hT.inter (hW.preimage (continuous_apply i))
    have d : DifferentiableOn ℂ (g ∘ A) B :=
      (joint hV hg).comp dA.differentiableOn (mapsTo_preimage _ _)
    have dG : DifferentiableOn ℂ G B := by
      apply differentiableOn_pi.mpr
      intro j
      by_cases e : j = i
      · simpa [G,e,comp_def] using d
      · simp only [G,update_of_ne e]; exact differentiableOn_pi.mp dA.differentiableOn j
    have pg (x) : P (G x) = x := (pu _ _).trans (pa x)
    have eq (z) (hz : z ∈ T) (t) (ht : t ∈ W) :
        update z i t ∈ X ↔ t = g (A (P z)) := by
      rw [← eu z t]; exact he _ hz t ht
    refine ⟨⟨U,B,P,G,hU,hB,dG,fun _ hx => hx.1.1,?_,?_,fun x _ => pg x⟩,
      ⟨show A (P a) ∈ V by simpa [A],ha'⟩⟩
    · intro x hx
      have ht : G x ∈ T := show P (G x) ∈ B by rwa [pg]
      have hw : G x i ∈ W := by simpa [G] using hm hx
      have hx' : G x ∈ X := (he _ hx _ (hm hx)).mpr rfl
      exact ⟨⟨ht,hw⟩,hx',i,g ∘ A ∘ P,T,W,hT,hW,ht,hw,
        of_joint hT (d.comp P.differentiable.differentiableOn (mapsTo_preimage _ _)),
        fun _ hy => hm hy,eq⟩
    · rintro z ⟨⟨ht,hw⟩,hz⟩
      have e := (eq z ht _ hw).mp (by simpa using hz.1)
      unfold G
      rw [← e,eu,update_eq_self]
  · intro c d
    have h := d.proj.differentiable.comp_differentiableOn c.diff
    exact ⟨h,contDiffOn_pi.mpr fun j =>
      (proposition_1_1_3 c.openB ((map_iff c.openB).mpr h j)).1⟩
abbrev RegularLocusGraphAtlas := @p043_l03

private def regularIn (n : ℕ) :=
  ∀ {U : Set (Space n)} {F : Space n → Space n} {a : Space n},
    IsOpen U → DifferentiableOn ℂ F U → InjOn F U → a ∈ U → Injective (fderiv ℂ F a)

private lemma rank_step (ih : regularIn n) {U : Set (Space (n+1))}
    {F : Space (n+1) → Space (n+1)} {a} (ho : IsOpen U)
    (hd : DifferentiableOn ℂ F U) (hi : InjOn F U) (ha : a ∈ U)
    {i j : Fin (n+1)} (he : fderiv ℂ F a (Pi.single i 1) j ≠ 0) :
    Injective (fderiv ℂ F a) := by
  let D := fderiv ℂ F a
  let H (x) := update x i (F x j)
  let L : Space (n+1) →L[ℂ] Space (n+1) :=
    ContinuousLinearMap.pi fun k => if k = i then (ContinuousLinearMap.proj j).comp D
      else ContinuousLinearMap.proj k
  have dH : DifferentiableOn ℂ H U := by
    apply differentiableOn_pi.mpr
    intro k
    by_cases h : k = i
    · simpa [H,h] using differentiableOn_pi.mp hd j
    · simp only [H,update_of_ne h]; fun_prop
  have dL : HasFDerivAt H L a := by
    apply hasFDerivAt_pi.mpr
    intro k
    by_cases h : k = i
    · simpa [H,h,D,comp_def] using ((hasFDerivAt_apply (𝕜 := ℂ) j (F a)).comp a
        (hd.differentiableAt (ho.mem_nhds ha)).hasFDerivAt)
    · simp only [H,update_of_ne h,if_neg h]; exact hasFDerivAt_apply k a
  have iL : Injective L := by
    intro x y h
    have heq : x-y = (x i-y i) • Pi.single i (1:ℂ) := by
      funext k
      by_cases e : k = i
      · simp [e]
      have hxy : x k = y k := by simpa [L,e] using congrFun h k
      simp [Pi.single_apply,e,hxy]
    have h0 : D (x-y) j = 0 := by
      rw [map_sub,Pi.sub_apply,sub_eq_zero]; simpa [L] using congrFun h i
    rw [heq,map_smul,Pi.smul_apply,smul_eq_mul] at h0
    exact sub_eq_zero.mp (heq.trans (by rw [(mul_eq_zero.mp h0).resolve_right he,zero_smul]))
  obtain ⟨G,hl,hr⟩ := local_inverse ho dH ha dL iL
  let B := fderiv ℂ G (H a)
  have dG : HasFDerivAt G B (H a) := hr.self_of_nhds.2.hasFDerivAt
  have bg (v) : B (L v) = v := by
    have eq := (dG.comp a dL).unique ((hasFDerivAt_id (𝕜 := ℂ) a).congr_of_eventuallyEq hl)
    exact DFunLike.congr_fun eq v
  let A (x : Space n) := H a + insertZero i x
  have h0 : A 0 = H a := by simp [A]
  have dA : Differentiable ℂ A := by unfold A; fun_prop
  have eg : G (A 0) = a := by rw [h0]; exact hl.self_of_nhds
  have ev : ∀ᶠ x in 𝓝 (0 : Space n),
      G (A x) ∈ U ∧ H (G (A x)) = A x ∧ DifferentiableAt ℂ G (A x) := by
    have h := (dG.continuousAt.eventually (ho.eventually_mem
      (show G (H a) ∈ U by rwa [hl.self_of_nhds]))).and hr
    rw [← h0] at h
    exact (dA 0).continuousAt.eventually h
  obtain ⟨V,hV,hvo,hz⟩ := _root_.mem_nhds_iff.mp ev
  let P := omitAxis j ∘ F ∘ G ∘ A
  have dp : DifferentiableOn ℂ P V := by
    intro x hx
    exact ((omitAxis j).differentiableAt.comp x
      ((hd.differentiableAt (ho.mem_nhds (hV hx).1)).comp x
        ((hV hx).2.2.comp x (dA x)))).differentiableWithinAt
  have ip : InjOn P V := by
    intro x hx y hy e
    have same (t) (ht : t ∈ V) : F (G (A t)) j = H a i := by
      simpa only [H,update_self,A,Pi.add_apply,insert_at,add_zero] using congrFun (hV ht).2.1 i
    have eq := hi (hV hx).1 (hV hy).1 (split_eq j ((same x hx).trans (same y hy).symm) e)
    have e' : A x = A y := by rw [← (hV hx).2.1,← (hV hy).2.1,eq]
    simpa [A,drop_insert] using congrArg (omitAxis i) e'
  have inj := ih hvo dp ip hz
  have dP : HasFDerivAt P ((omitAxis j).comp (D.comp (B.comp (insertZero i)))) 0 := by
    have da : HasFDerivAt A (insertZero i) 0 := (insertZero i).hasFDerivAt.const_add _
    have dg : HasFDerivAt G B (A 0) := by rwa [h0]
    have df : HasFDerivAt F D (G (A 0)) := by
      rw [eg]; exact (hd.differentiableAt (ho.mem_nhds ha)).hasFDerivAt
    exact (omitAxis j).hasFDerivAt.comp 0 (df.comp 0 (dg.comp 0 da))
  rw [dP.fderiv] at inj
  have ker (v) (hv : D v = 0) : v = 0 := by
    have eq : insertZero i (omitAxis i (L v)) = L v :=
      split_eq i (by simp [insert_at,L,hv]) (drop_insert i _)
    have h : omitAxis i (L v) = 0 := inj (by simp only [ContinuousLinearMap.comp_apply,
      map_zero,eq,bg,hv])
    rw [h,map_zero] at eq
    exact iL (by rw [map_zero,eq])
  exact fun x y e => sub_eq_zero.mp (ker (x-y) (by rw [map_sub,sub_eq_zero]; exact e))

theorem p044_l05 {U : Set (Space n)} {F : Space n → Space n} (ho : IsOpen U)
    (hf : definition_1_3_4 U F) : definition_1_1_2 U (p031_l21 F) := by
  apply of_joint ho
  have h (j i : Fin n) : DifferentiableOn ℂ (fun x => p030_l63 F x j i) U :=
    joint ho (partial_holo ho (hf j) i)
  unfold p031_l21; simp only [Matrix.det_apply']
  apply DifferentiableOn.fun_sum; intro σ _
  apply DifferentiableOn.mul (differentiableOn_const _)
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h (σ i) i).mul ih
abbrev HolomorphicDeterminant := @p044_l05

private lemma det_criterion {U : Set (Space n)} {F : Space n → Space n} {a}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ F U) (ha : a ∈ U) :
    p031_l21 F a ≠ 0 ↔ Injective (fderiv ℂ F a) := by
  rw [p031_l21,matrix_eq ho ((map_iff ho).mpr hd) ha,LinearMap.det_toMatrix',
    Ne,LinearMap.det_eq_zero_iff_ker_ne_bot,not_not,LinearMap.ker_eq_bot]
  rfl

private lemma all_dimensions : ∀ n, regularIn n := by
  intro n
  induction n with
  | zero => exact fun _ _ _ _ => fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro U F a ho hd hi ha
    have hf := (map_iff ho).mpr hd
    by_cases hn : n = 0
    · subst n
      let g (t) := F (update a 0 t) 0
      let D := (fun t => update a 0 t) ⁻¹' U
      have hD : IsOpen D := ho.preimage (update_diff a 0).continuous
      have h0 : a 0 ∈ D := by simp [D,ha]
      have dg : DifferentiableOn ℂ g D :=
        (differentiableOn_pi.mp hd 0).comp (update_diff a 0).differentiableOn (mapsTo_preimage _ _)
      have ig : InjOn g D := by
        intro x hx y hy e
        have eq := hi hx hy (by funext j; fin_cases j; exact e)
        simpa using congrFun eq 0
      rw [← det_criterion ho hd ha,p031_l21,Matrix.det_fin_one]
      change p015_l05 0 (fun z => F z 0) a ≠ 0
      rw [(p015_l36 (hf 0) ha 0).1]; exact p044_l19 hD dg ig h0
    let J := p031_l21 F
    have zero (b) (hb : b ∈ U) (hz : J b = 0) : fderiv ℂ F b = 0 := by
      have h (i j : Fin (n+1)) : fderiv ℂ F b (Pi.single i 1) j = 0 := by
        by_contra ne
        exact ((det_criterion ho hd hb).mpr (rank_step ih ho hd hi hb ne)) hz
      have he : LinearMap.toMatrix' (fderiv ℂ F b).toLinearMap = 0 := by
        ext j i; simpa [LinearMap.toMatrix'_apply] using h i j
      exact ContinuousLinearMap.ext fun v =>
        LinearMap.congr_fun (LinearMap.toMatrix'.injective (he.trans (map_zero _).symm)) v
    rw [← det_criterion ho hd ha]
    intro hja
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ha)
    let B := ball a r
    have haB : a ∈ B := mem_ball_self hr
    have const (V : Set (Space (n+1))) (hv : IsOpen V) (b) (hb : b ∈ V)
        (P : Space (n+1) → Space (n+1)) (hp : DifferentiableOn ℂ P V)
        (hm : ∀ x ∈ V, P x ∈ U ∧ J (P x) = 0)
        (j : Fin (n+1)) (he : ∀ x ∈ V, P x j = x j) : False := by
      obtain ⟨s,hpos,hsub⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hb)
      have df : DifferentiableOn ℂ (F ∘ P) V := hd.comp hp (fun x hx => (hm x hx).1)
      have dz : EqOn (fderiv ℂ (F ∘ P)) 0 V := by
        intro x hx
        obtain ⟨hx',e⟩ := hm x hx
        rw [fderiv_comp x (hd.differentiableAt (ho.mem_nhds hx'))
          (hp.differentiableAt (hv.mem_nhds hx)),zero _ hx' e]
        rfl
      obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds
        ((update_diff b j).continuous.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (show update b j (b j) ∈ ball b s by
            simpa using mem_ball_self (x := b) hpos))))).and
        (eventually_mem_set.mpr (self_mem_nhdsWithin (s := {b j}ᶜ)))).exists
      have eq := hi (hm _ (hsub ht)).1 (hm b hb).1
        (isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
          (df.mono hsub) (dz.mono hsub) ht (mem_ball_self hpos))
      exact ht' (by simpa [he _ (hsub ht),he b hb] using congrFun eq j)
    by_cases h : EqOn J 0 B
    · exact const B isOpen_ball a haB id differentiableOn_id
        (fun _ hx => ⟨hs hx,h hx⟩) 0 (fun _ _ => rfl)
    have hJ := of_joint isOpen_ball ((joint ho (p044_l05 ho hf)).mono hs)
    have reg := (theorem_1_6_2 ⟨isOpen_ball,(convex_ball _ _).isConnected ⟨a,haB⟩⟩ hJ h).2
      (show a ∈ {x ∈ B | J x = 0} from ⟨haB,hja⟩)
    obtain ⟨b,_,_,i,g,V,W,hV,_,hb,_,hg,hm,he⟩ :=
      mem_closure_iff.mp reg univ isOpen_univ (mem_univ _)
    obtain ⟨j,hj⟩ : ∃ j : Fin (n+1), j ≠ i := by
      haveI : Fact (1 < n+1) := ⟨by omega⟩
      exact ⟨i.succAbove ⟨0,by omega⟩,Fin.succAbove_ne _ _⟩
    let P := fun x => update x i (g x)
    apply const V hV b hb P _ _ j (fun x _ => update_of_ne hj _ _)
    · apply differentiableOn_pi.mpr
      intro k
      by_cases hk : k = i
      · simpa [P,hk] using joint hV hg
      · simp only [P,update_of_ne hk]; fun_prop
    · intro x hx
      have hh := (he x hx (g x) (hm hx)).mpr rfl
      exact ⟨hs hh.1,hh.2⟩

theorem theorem_1_6_6 {U : Set (Space n)} {F : Space n → Space n} (ho : IsOpen U)
    (hf : definition_1_3_4 U F) (hi : InjOn F U) : ∀ a ∈ U, p031_l21 F a ≠ 0 := by
  have hd := (map_iff ho).mp hf
  exact fun _ ha => (det_criterion ho hd ha).mpr (all_dimensions n ho hd hi ha)
abbrev InjectiveJacobianNonzero := @theorem_1_6_6

theorem p043_l58 {U V : Set (Space n)} {F : Space n → Space n} (ho : IsOpen U)
    (hv : IsOpen V) (hf : definition_1_3_4 U F) (hb : BijOn F U V) :
    ∃ G, definition_1_4_1 U V F G := by
  let G := invFunOn F U
  have h := hb.invOn_invFunOn
  have hm : MapsTo G V U := hb.surjOn.mapsTo_invFunOn
  refine ⟨G,hf,(map_iff hv).mpr ?_,hb.mapsTo,hm,h.1,h.2⟩
  intro y hy
  obtain ⟨A,B,H,_,hB,_,hb',hs,_,hh,_,hm',_,he⟩ :=
    exercise_1_3_6 ho hf (hm hy) (theorem_1_6_6 ho hf hb.injOn _ (hm hy))
  have hyB : y ∈ B := h.2 hy ▸ hb'
  apply DifferentiableAt.differentiableWithinAt
  refine (((map_iff hB).mp hh).differentiableAt (hB.mem_nhds hyB)).congr_of_eventuallyEq ?_
  filter_upwards [hv.mem_nhds hy,hB.mem_nhds hyB] with z hz hz'
  exact hb.injOn (hm hz) (hs (hm' hz')) ((h.2 hz).trans (he hz').symm)
abbrev BijectiveHolomorphicInverse := @p043_l58

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
