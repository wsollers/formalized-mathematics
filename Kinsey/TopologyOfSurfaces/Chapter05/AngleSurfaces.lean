import Kinsey.TopologyOfSurfaces.Chapter05.AngleBonds
import Kinsey.TopologyOfSurfaces.Chapter04.Collars

/-! Bonds between the interior points of a connected surface, with or without boundary. -/

namespace Kinsey.TopologyOfSurfaces.Chapter05.Angles
open Set Topology Filter
open Chapter04 (RoundAt round_iff round_push round_pull half definition_4_6)
noncomputable section

variable {X : Type*} [TopologicalSpace X]

lemma flat_iff {p : X} : Flat p ↔ RoundAt 2 p := by
  let e : ℂ ≃L[ℝ] Chapter02.Point 2 := ContinuousLinearEquiv.ofFinrankEq (by
    simp [Chapter02.Point,Chapter02.p013_l25])
  rw [round_iff]
  constructor
  · rintro ⟨ψ,h,rfl⟩
    exact ⟨ψ ∘ e.symm,h.comp e.symm.toHomeomorph.isOpenEmbedding,e 0,by simp⟩
  · rintro ⟨f,h,y,rfl⟩
    have := flat_chart (h.comp e.toHomeomorph.isOpenEmbedding) (e.symm y)
    simpa using this

lemma Once.congr {p : X} {g k : X → Circle} (h : Once p g) (e : g =ᶠ[𝓝[≠] p] k) : Once p k := by
  have r : k = g*(g⁻¹*k) := by group
  rw [r]
  refine h.mul (near_congr (one_mem _) ?_)
  filter_upwards [e] with y hy
  change 1 = (g y)⁻¹*k y
  rw [hy,inv_mul_cancel]

lemma chart_bond [T2Space X] {ψ : ℂ → X} (hψ : IsOpenEmbedding ψ) (a : ℂ) : Bond (ψ a) (ψ 0) := by
  classical
  by_cases a0 : a = 0
  · subst a0; exact .inl rfl
  have l : Function.LeftInverse (Function.invFun ψ) ψ := Function.leftInverse_invFun hψ.injective
  let R : ℝ := ‖a‖+1
  have R0 : 0 < R := by unfold R; positivity
  let χ (z : ℂ) : ℝ := max 0 (min 1 (2-‖z‖/R))
  have cχ : Continuous χ := by unfold χ; fun_prop
  have χ1 {z : ℂ} (h : ‖z‖ ≤ R) : χ z = 1 := by
    have : ‖z‖/R ≤ 1 := (div_le_one R0).mpr h
    unfold χ; rw [min_eq_left (by linarith)]; simp
  have χ0 {z : ℂ} (h : 2*R ≤ ‖z‖) : χ z = 0 := by
    have : 2 ≤ ‖z‖/R := (le_div_iff₀ R0).mpr h
    exact max_eq_left ((min_le_right _ _).trans (by linarith))
  have χb (z : ℂ) : 0 ≤ χ z ∧ χ z ≤ 1 := ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  have ne {z : ℂ} (h : z ≠ a) : z-χ z*a ≠ 0 := by
    intro e
    rcases le_or_gt ‖z‖ R with hz | hz
    · rw [χ1 hz] at e
      exact h (by simpa [sub_eq_zero] using e)
    · have := congrArg norm (sub_eq_zero.mp e)
      rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (χb z).1] at this
      have : χ z*‖a‖ ≤ ‖a‖ := mul_le_of_le_one_left (norm_nonneg _) (χb z).2
      unfold R at hz; linarith
  let m (z : ℂ) : Circle := dir (z-χ z*a)
  have cm : ContinuousOn m {a}ᶜ := dir_cont.comp (by fun_prop) fun z hz => ne hz
  let h : ℂ → Circle := m*dir⁻¹
  have ch : ContinuousOn h ({a,0}ᶜ : Set ℂ) :=
    (cm.mono fun z (hz : z ∉ ({a,0} : Set ℂ)) e => hz (by simp [show z = a from e])).mul
      (dir_cont.mono fun z (hz : z ∉ ({a,0} : Set ℂ)) e => hz (by simp [show z = 0 from e])).inv
  let K := ψ '' Metric.closedBall 0 (2*R)
  have cK : IsClosed K := ((isCompact_closedBall _ _).image hψ.continuous).isClosed
  let g (x : X) : Circle := if x ∈ K then h (Function.invFun ψ x) else 1
  have gψ : g ∘ ψ = h := by
    funext z
    change (if ψ z ∈ K then h (Function.invFun ψ (ψ z)) else 1) = h z
    rw [l z]
    split_ifs with hz
    · rfl
    · have : 2*R ≤ ‖z‖ := by
        by_contra hn
        exact hz ⟨z,by simpa using (not_le.mp hn).le,rfl⟩
      change 1 = dir (z-χ z*a)*(dir z)⁻¹
      rw [χ0 this]; simp
  have am : ‖a‖ < R := by unfold R; linarith
  refine .inr ⟨g,?_,once_push hψ (gψ ▸ ?_),once_push hψ (gψ ▸ ?_)⟩
  · intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hr : x ∈ range ψ
    · obtain ⟨z,rfl⟩ := hr
      refine (hψ.continuousAt_iff (g := g)).mp ?_
      rw [gψ]
      refine ch.continuousAt ((Set.toFinite {a,0}).isClosed.isOpen_compl.mem_nhds fun hz => hx ?_)
      rcases hz with rfl | rfl <;> simp
    · refine (continuousAt_const (y := (1 : Circle))).congr ?_
      filter_upwards [cK.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h)] with y hy
      exact (if_neg hy).symm
  · have o : dir⁻¹ ∈ near a := inv_mem (near_of_cont (isOpen_compl_singleton.mem_nhds a0) dir_cont)
    refine ((once_shift a).congr ?_).mul o
    have : Metric.ball (0 : ℂ) R ∈ 𝓝 a := Metric.isOpen_ball.mem_nhds (by simpa using am)
    filter_upwards [nhdsWithin_le_nhds this] with z hz
    change dir (z-a) = dir (z-χ z*a)
    rw [χ1 (mem_ball_zero_iff.mp hz).le]; simp
  · have o : m ∈ near (0 : ℂ) := near_of_cont (isOpen_compl_singleton.mem_nhds (Ne.symm a0)) cm
    have : h = dir⁻¹*m := mul_comm _ _
    rw [this]
    exact once_dir.inv.mul o

lemma Flat.bonds [T2Space X] {p : X} (h : Flat p) :
    ∃ O : Set X, IsOpen O ∧ p ∈ O ∧ ∀ q ∈ O, Flat q ∧ Bond q p := by
  obtain ⟨ψ,hψ,rfl⟩ := h
  refine ⟨range ψ,hψ.isOpen_range,mem_range_self _,?_⟩
  rintro _ ⟨a,rfl⟩
  exact ⟨flat_chart hψ a,chart_bond hψ a⟩

lemma bond_open [T4Space X] {O : Set X} (hO : IsPreconnected O) (h : ∀ x ∈ O, Flat x)
    {p q : X} (hp : p ∈ O) (hq : q ∈ O) : Bond p q := by
  refine hO.induction₂ Bond (fun x hx => ?_) (fun _ _ _ _ _ _ => Bond.trans)
    (fun _ _ _ _ => Bond.symm) hp hq
  obtain ⟨U,oU,xU,hU⟩ := (h x hx).bonds
  filter_upwards [mem_nhdsWithin_of_mem_nhds (oU.mem_nhds xU)] with y hy
  exact (hU y hy).2.symm

/-- Every point of a surface lies in an open set filled up, but for limit points, by a
connected open set of flat points. -/
lemma flat_core (h : definition_4_6 1 X) (x : X) :
    ∃ U O : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ closure O ∧ IsPreconnected O ∧ ∀ y ∈ O, Flat y := by
  rcases h x with h | ⟨r,hr,U,oU,xU,⟨e⟩⟩
  · obtain ⟨ψ,hψ,rfl⟩ := flat_iff.mpr h
    refine ⟨range ψ,range ψ,hψ.isOpen_range,mem_range_self _,subset_closure,
      isPreconnected_range hψ.continuous,?_⟩
    rintro _ ⟨a,rfl⟩; exact flat_chart hψ a
  · let i : half 1 r → X := Subtype.val ∘ e.symm
    have hi : IsOpenEmbedding i := oU.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding
    let Q : Set (Chapter02.Point 2) := {p | ‖p‖ < r ∧ 0 < p (Fin.last 1)}
    have oQ : IsOpen Q := (isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt continuous_const
        (by fun_prop : Continuous fun p : Chapter02.Point 2 => p (Fin.last 1)))
    have sub : Q ⊆ half 1 r := fun p hp => ⟨hp.1,hp.2.le⟩
    have cQ : Convex ℝ Q := by
      have := (convex_ball (0 : Chapter02.Point 2) r).inter
        (convex_halfSpace_gt (𝕜 := ℝ) (f := fun p : Chapter02.Point 2 => p (Fin.last 1))
          ⟨fun _ _ => rfl,fun _ _ => rfl⟩ 0)
      have e : Q = Metric.ball 0 r ∩ {p | 0 < p (Fin.last 1)} := by
        unfold Q
        refine Set.ext fun p => ?_
        rw [mem_inter_iff,mem_ball_zero_iff]; rfl
      rwa [e]
    letI : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp cQ.isPreconnected
    let j : Q → X := fun p => i ⟨p,sub p.2⟩
    have cj : Continuous j := hi.continuous.comp (continuous_subtype_val.subtype_mk _)
    refine ⟨U,range j,oU,xU,?_,isPreconnected_range cj,?_⟩
    · intro y hy
      let p := e ⟨y,hy⟩
      have ip : i p = y := congrArg Subtype.val (e.symm_apply_apply _)
      let c : Chapter02.Point 2 := EuclideanSpace.single (Fin.last 1) (r/2)
      have nc : ‖c‖ = r/2 := by simp [c,abs_of_pos hr]
      have cl : p.val ∈ closure Q := by
        have F : Continuous fun t : ℝ => (1-t)•p.val+t•c := by fun_prop
        have z : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
          rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl,zero_le_one⟩
        have := map_mem_closure F z (t := Q) ?_
        · simpa using this
        rintro t ⟨t0,t1⟩
        constructor
        · refine (norm_add_le _ _).trans_lt ?_
          rw [norm_smul,norm_smul,nc,Real.norm_of_nonneg t0.le,Real.norm_of_nonneg (by linarith)]
          have := p.2.1
          nlinarith [mul_nonneg (sub_nonneg.mpr t1) (sub_pos.mpr this).le,mul_pos t0 hr]
        · have a := p.2.2
          have : ((1-t)•p.val+t•c) (Fin.last 1) = (1-t)*p.val (Fin.last 1)+t*(r/2) := by
            simp [c]
          rw [this]
          have := mul_nonneg (sub_nonneg.mpr t1) a
          have := mul_pos t0 hr
          linarith
      have cl' : p ∈ closure {q : half 1 r | q.val ∈ Q} := by
        rw [closure_subtype]
        convert cl using 2
        ext q
        exact ⟨fun ⟨s,hs,e⟩ => e ▸ hs,fun hq => ⟨⟨q,sub hq⟩,hq,rfl⟩⟩
      rw [← ip]
      refine map_mem_closure hi.continuous cl' fun q hq => ?_
      exact ⟨⟨q,hq⟩,rfl⟩
    · rintro _ ⟨p,rfl⟩
      exact flat_iff.mpr (round_push hi (round_pull oQ sub _ p.2 (Chapter04.p071_l07 2 |>.2 _)))

/-- Any two interior points of a connected surface are bonded. -/
theorem bond_all [T4Space X] [PreconnectedSpace X] (h : definition_4_6 1 X) {p q : X}
    (hp : Flat p) (hq : Flat q) : Bond p q := by
  have dense (x : X) {V : Set X} (hV : V ∈ 𝓝 x) : ∃ y ∈ V, Flat y := by
    obtain ⟨U,O,oU,xU,UO,-,hO⟩ := flat_core h x
    obtain ⟨y,hy,hyO⟩ := mem_closure_iff_nhds.mp (UO xU) V hV
    exact ⟨y,hy,hO y hyO⟩
  let P (x y : X) := ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 y, ∀ a ∈ U, ∀ b ∈ V, Flat a → Flat b → Bond a b
  have all : P p q := by
    refine isPreconnected_univ.induction₂ P (fun x _ => ?_) ?_ ?_ (mem_univ p) (mem_univ q)
    · obtain ⟨U,O,oU,xU,UO,cO,hO⟩ := flat_core h x
      have near {a : X} (ha : a ∈ U) (fa : Flat a) : ∃ b ∈ O, Bond a b := by
        obtain ⟨W,oW,aW,hW⟩ := fa.bonds
        obtain ⟨b,hb,hbO⟩ := mem_closure_iff.mp (UO ha) W oW aW
        exact ⟨b,hbO,(hW b hb).2.symm⟩
      rw [nhdsWithin_univ]
      filter_upwards [oU.mem_nhds xU] with y hy
      refine ⟨U,oU.mem_nhds xU,U,oU.mem_nhds hy,fun a ha b hb fa fb => ?_⟩
      obtain ⟨a',ha',ba⟩ := near ha fa
      obtain ⟨b',hb',bb⟩ := near hb fb
      exact (ba.trans (bond_open cO hO ha' hb')).trans bb.symm
    · rintro x y z - - - ⟨U,hU,V,hV,a⟩ ⟨V',hV',W,hW,b⟩
      obtain ⟨c,⟨c1,c2⟩,fc⟩ := dense y (inter_mem hV hV')
      exact ⟨U,hU,W,hW,fun s hs t ht fs ft => (a s hs c c1 fs fc).trans (b c c2 t ht fc ft)⟩
    · rintro x y - - ⟨U,hU,V,hV,a⟩
      exact ⟨V,hV,U,hU,fun s hs t ht fs ft => (a t ht s hs ft fs).symm⟩
  obtain ⟨U,hU,V,hV,a⟩ := all
  exact a p (mem_of_mem_nhds hU) q (mem_of_mem_nhds hV) hp hq

end
end Kinsey.TopologyOfSurfaces.Chapter05.Angles
