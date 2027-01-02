import Kinsey.TopologyOfSurfaces.Chapter10.TameLoops
import Mathlib.Analysis.Complex.Convex

/-!
An annulus contains a closed curve around its hole which crosses a tame set finitely often.
-/
namespace Kinsey.TopologyOfSurfaces.Chapter10.Tiling
open Set Function Topology Filter Metric Chapter05.Angles Bornology
noncomputable section

lemma box_open (a b c d : ℝ) : IsOpen {w : ℂ | w.re ∈ Ioo a b ∧ w.im ∈ Ioo c d} :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

lemma box_connected (a b c d : ℝ) :
    IsPreconnected {w : ℂ | w.re ∈ Ioo a b ∧ w.im ∈ Ioo c d} :=
  (((convex_Ioo a b).is_linear_preimage Complex.reLm.isLinear).inter
    ((convex_Ioo c d).is_linear_preimage Complex.imLm.isLinear)).isPreconnected

/-- A curve which crosses one ray from the origin just once, and transversely, goes around. -/
lemma around_origin {L : Set ℂ} (h : Loop L) {c : ℂ} (hc : c ∈ L) {δ : ℝ} (hδ : 0 < δ)
    (ray : ∀ t : ℝ, c*Complex.exp t ∈ L → t = 0) (zero : 0 ∉ L)
    (thin : ∀ w : ℂ, |w.re| < δ → |w.im| < δ → (c*Complex.exp w ∈ L ↔ w.re = 0)) :
    (0:ℂ) ∈ inside L := by
  have c0 : c ≠ 0 := fun e => zero (e ▸ hc)
  let φ : ℂ → ℂ := fun w => c*Complex.exp w
  have φc : Continuous φ := by fun_prop
  have φo : IsOpenMap φ := (Homeomorph.mulLeft₀ c c0).isOpenMap.comp Complex.isOpenMap_exp
  let B : Set ℂ := {w | |w.re| < δ ∧ |w.im| < δ}
  have oB : IsOpen B := (isOpen_lt (f := fun w : ℂ => |w.re|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun w : ℂ => |w.im|) (by fun_prop) continuous_const)
  have nB : φ '' B ∈ 𝓝 c := (φo B oB).mem_nhds ⟨0,by simpa [B] using hδ,by simp [φ]⟩
  let H : Set ℂ := {w | w.re ∈ Ioo 0 δ ∧ w.im ∈ Ioo (-δ) δ}
  let K : Set ℂ := {w | w.re ∈ Ioo (-δ) 0 ∧ w.im ∈ Ioo (-δ) δ}
  have cH : IsPreconnected (φ '' H) := (box_connected _ _ _ _).image φ φc.continuousOn
  have cK : IsPreconnected (φ '' K) := (box_connected _ _ _ _).image φ φc.continuousOn
  have offH : ∀ z ∈ φ '' H, z ∉ L := by
    rintro _ ⟨w,⟨a,b⟩,rfl⟩ k
    exact a.1.ne' ((thin w (abs_lt.mpr ⟨by linarith [a.1],a.2⟩) (abs_lt.mpr b)).mp k)
  have offK : ∀ z ∈ φ '' K, z ∉ L := by
    rintro _ ⟨w,⟨a,b⟩,rfl⟩ k
    exact a.2.ne ((thin w (abs_lt.mpr ⟨a.1,by linarith [a.2]⟩) (abs_lt.mpr b)).mp k)
  have pick {z : ℂ} (hz : z ∈ φ '' B) (k : z ∉ L) : z ∈ φ '' H ∨ z ∈ φ '' K := by
    obtain ⟨w,⟨a,b⟩,rfl⟩ := hz
    have n : w.re ≠ 0 := fun e => k ((thin w a b).mpr e)
    rcases lt_or_gt_of_ne n with n | n
    · exact Or.inr ⟨w,⟨⟨(abs_lt.mp a).1,n⟩,abs_lt.mp b⟩,rfl⟩
    · exact Or.inl ⟨w,⟨⟨n,(abs_lt.mp a).2⟩,abs_lt.mp b⟩,rfl⟩
  have up : φ ((δ/2:ℝ):ℂ) ∈ φ '' H := ⟨_,⟨by simp [hδ],by simp [hδ]⟩,rfl⟩
  have down : φ ((-(δ/2):ℝ):ℂ) ∈ φ '' K :=
    ⟨((-(δ/2):ℝ):ℂ),⟨⟨by rw [Complex.ofReal_re]; linarith,by rw [Complex.ofReal_re]; linarith⟩,
      by simp [hδ]⟩,rfl⟩
  have notH : ¬ φ '' H ⊆ inside L := by
    intro sub
    have cR : IsPreconnected ((fun t : ℝ => φ t) '' Ioi 0) :=
      isPreconnected_Ioi.image _ (by fun_prop)
    have inR := stay_inside h cR (by
      rintro _ ⟨t,ht,rfl⟩ k
      exact (ne_of_gt ht) (ray t k)) ⟨δ/2,half_pos hδ,rfl⟩ (sub up)
    obtain ⟨r,hr⟩ := (inside_bounded h).exists_norm_le
    have a : Tendsto (fun t : ℝ => ‖c‖*Real.exp t) atTop atTop :=
      Real.tendsto_exp_atTop.const_mul_atTop (norm_pos_iff.mpr c0)
    obtain ⟨t,ht,ht'⟩ := ((a.eventually_gt_atTop r).and (eventually_gt_atTop 0)).exists
    have := hr _ (inR ⟨t,ht',rfl⟩)
    change ‖c*Complex.exp t‖ ≤ r at this
    rw [norm_mul,Complex.norm_exp,Complex.ofReal_re] at this
    linarith
  have meet : ∃ z ∈ φ '' B, z ∈ inside L := by
    have : c ∈ closure (inside L) := by rw [inside_closure h]; exact Or.inr hc
    obtain ⟨z,a,b⟩ := mem_closure_iff_nhds.mp this _ nB
    exact ⟨z,a,b⟩
  obtain ⟨z,zB,zi⟩ := meet
  have inK : φ '' K ⊆ inside L := by
    rcases pick zB zi.1 with k | k
    · exact (notH (stay_inside h cH offH k zi)).elim
    · exact stay_inside h cK offK k zi
  let T : Set ℂ := (fun s : ℝ => (s:ℂ)*c) '' Ico 0 1
  have cT : IsPreconnected T := isPreconnected_Ico.image _ (by fun_prop)
  have offT : ∀ z ∈ T, z ∉ L := by
    rintro _ ⟨s,hs,rfl⟩ k
    rcases hs.1.eq_or_lt with e | p
    · subst e
      exact zero (by simpa using k)
    · have e : (s:ℂ)*c = c*Complex.exp (Real.log s) := by
        rw [← Complex.ofReal_exp,Real.exp_log p,mul_comm]
      change (s:ℂ)*c ∈ L at k
      rw [e] at k
      exact (Real.log_neg p hs.2).ne (ray _ k)
  refine stay_inside h cT offT (z := φ ((-(δ/2):ℝ):ℂ)) ?_ (inK down) ⟨0,by simp,by simp⟩
  refine ⟨Real.exp (-(δ/2)),⟨(Real.exp_pos _).le,Real.exp_lt_one_iff.mpr (by linarith)⟩,?_⟩
  change _ = c*Complex.exp _
  rw [← Complex.ofReal_exp,mul_comm]

/-- General position in an annulus: a closed curve around the hole which crosses `Γ` finitely
often, if `Γ` is tame except at finitely many points. -/
theorem ring_loop {Γ V : Set ℂ} (cl : IsClosed Γ) (hV : V.Finite) (tame : ∀ z, z ∉ V → Tame Γ z) :
    ∃ L, Loop L ∧ (∀ z ∈ L, ‖z‖ ∈ Ioo 1 2) ∧ (L ∩ Γ).Finite ∧ closedBall 0 1 ⊆ inside L := by
  have pi := Real.pi_pos
  let R : Set ℂ := {z | ‖z‖ ∈ Ioo 1 2}
  have oR : IsOpen R := isOpen_Ioo.preimage continuous_norm
  obtain ⟨c,cR,cΓ⟩ : ∃ c ∈ R, c ∉ Γ := by
    have inf : (Ioo (1:ℝ) 2).Infinite := Ioo_infinite (by norm_num)
    have inj : InjOn (fun t : ℝ => (t:ℂ)) (Ioo 1 2) := Complex.ofReal_injective.injOn
    obtain ⟨_,⟨t,ht,rfl⟩,hv⟩ := ((inf.image inj).sdiff hV).nonempty
    refine (tame _ hv).near (oR.mem_nhds ?_)
    change ‖(t:ℂ)‖ ∈ Ioo (1:ℝ) 2
    rwa [Complex.norm_real,Real.norm_of_nonneg (by linarith [ht.1])]
  have c0 : c ≠ 0 := by rintro rfl; exact absurd cR.1 (by simp)
  have cp := norm_pos_iff.mpr c0
  let φ : ℂ → ℂ := fun w => c*Complex.exp w
  have φc : Continuous φ := by fun_prop
  have φo : IsOpenMap φ := (Homeomorph.mulLeft₀ c c0).isOpenMap.comp Complex.isOpenMap_exp
  have φn (w : ℂ) : ‖φ w‖ = ‖c‖*Real.exp w.re := by rw [norm_mul,Complex.norm_exp]
  have cancel {w v : ℂ} (e : φ w = φ v) : Complex.exp w = Complex.exp v := mul_left_cancel₀ c0 e
  let T : Set ℂ := {w | w.re ∈ Ioo (-Real.log ‖c‖) (Real.log 2-Real.log ‖c‖) ∧
    w.im ∈ Ioo 0 (2*Real.pi)}
  have TR {w : ℂ} (h : w.re ∈ Ioo (-Real.log ‖c‖) (Real.log 2-Real.log ‖c‖)) : φ w ∈ R := by
    change ‖φ w‖ ∈ Ioo (1:ℝ) 2
    have e : ‖φ w‖ = Real.exp (Real.log ‖c‖+w.re) := by rw [φn,Real.exp_add,Real.exp_log cp]
    rw [e]
    constructor
    · exact Real.one_lt_exp_iff.mpr (by linarith [h.1])
    · rw [← Real.exp_log (by norm_num : (0:ℝ)<2),Real.exp_lt_exp]
      linarith [h.2]
  have oS : IsOpen (φ '' T) := φo _ (box_open _ _ _ _)
  have cS : IsPreconnected (φ '' T) := (box_connected _ _ _ _).image φ φc.continuousOn
  have log1 : 0 < Real.log ‖c‖ := Real.log_pos cR.1
  have log2 : Real.log ‖c‖ < Real.log 2 := Real.log_lt_log cp cR.2
  let v : ℝ → ℂ := fun θ => θ*Complex.I
  have vre (θ : ℝ) : (v θ).re = 0 := by simp [v]
  have vim (θ : ℝ) : (v θ).im = θ := by simp [v]
  have vc : Continuous v := by fun_prop
  have φv0 : φ (v 0) = c := by simp [φ,v]
  obtain ⟨ε,ε0,hε⟩ : ∃ ε > 0, ∀ θ : ℝ, |θ| < ε → φ (v θ) ∉ Γ ∧ φ (v θ) ∉ V \ {c} := by
    have o : IsOpen ((fun θ => φ (v θ)) ⁻¹' (Γ ∪ V \ {c})ᶜ) :=
      (cl.union (hV.subset sdiff_subset).isClosed).isOpen_compl.preimage (φc.comp vc)
    have m : (0:ℝ) ∈ (fun θ => φ (v θ)) ⁻¹' (Γ ∪ V \ {c})ᶜ := by
      change φ (v 0) ∉ Γ ∪ V \ {c}
      rw [φv0]
      exact fun k => k.elim cΓ fun k => k.2 rfl
    obtain ⟨ε,ε0,h⟩ := isOpen_iff.mp o 0 m
    exact ⟨ε,ε0,fun θ hθ => not_or.mp (h (by simpa using hθ))⟩
  let η := min (ε/2) 1
  have η0 : 0 < η := lt_min (half_pos ε0) one_pos
  have ηε : η < ε := (min_le_left _ _).trans_lt (half_lt_self ε0)
  have η1 : η ≤ 1 := min_le_right _ _
  have π3 := Real.two_le_pi
  have vinj {s t : ℝ} (hs : |s| ≤ η) (ht : |t| ≤ η) (e : φ (v s) = φ (v t)) : s = t := by
    have := exp_strip (by rw [vim]; linarith) (by rw [vim]; linarith) (cancel e)
    simpa [vim] using congrArg Complex.im this
  have outS {t : ℝ} (h : φ (v t) ∈ φ '' T) : t ≠ 0 := by
    rintro rfl
    obtain ⟨w,hw,e⟩ := h
    exact exp_cut hw.2 (vim 0) (cancel e)
  have turnback : φ (v (2*Real.pi-η)) = φ (v (-η)) := by
    change c*_ = c*_
    congr 1
    refine Complex.exp_eq_exp_iff_exists_int.mpr ⟨1,?_⟩
    simp [v]; ring
  have ne0 {t : ℝ} (ht : |t| ≤ η) (t0 : t ≠ 0) : φ (v t) ≠ c := fun e =>
    t0 (vinj ht (by simpa using η0.le) (e.trans φv0.symm))
  have uS : φ (v η) ∈ φ '' T \ V := by
    refine ⟨⟨_,⟨by rw [vre]; constructor <;> linarith,by rw [vim]; constructor <;> linarith⟩,rfl⟩,
      fun k => (hε η (by rwa [abs_of_pos η0])).2 ⟨k,ne0 (abs_of_pos η0).le η0.ne'⟩⟩
  have wS : φ (v (-η)) ∈ φ '' T \ V := by
    have a : |(-η)| ≤ η := by rw [abs_neg,abs_of_pos η0]
    refine ⟨?_,fun k => (hε (-η) (a.trans_lt ηε)).2 ⟨k,ne0 a (by linarith)⟩⟩
    rw [← turnback]
    exact ⟨_,⟨by rw [vre]; constructor <;> linarith,by rw [vim]; constructor <;> linarith⟩,rfl⟩
  have joined := crossing_arc (Γ := Γ) (oS.sdiff hV.isClosed)
    (drop_finite plane_flat hV oS cS) (fun z hz => tame z hz.2) uS wS
    (hε η (by rwa [abs_of_pos η0])).1 (hε (-η) (by rwa [abs_neg,abs_of_pos η0])).1
  obtain e | ⟨A,sA,a,fA⟩ := joined
  · have := vinj (abs_of_pos η0).le (by rw [abs_neg,abs_of_pos η0]) e
    linarith
  let P := (fun θ => φ (v θ)) '' Icc 0 η
  let Q := (fun θ => φ (v θ)) '' Icc (-η) 0
  have cP : IsClosed P := (isCompact_Icc.image (φc.comp vc)).isClosed
  have cQ : IsClosed Q := (isCompact_Icc.image (φc.comp vc)).isClosed
  obtain ⟨B,BA,_,⟨α,hα,rfl⟩,_,⟨β,hβ,rfl⟩,b,bP,bQ⟩ := a.gap cP cQ (by
    rintro _ xA ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    have e := vinj (abs_le.mpr ⟨ht.1,by linarith [ht.2]⟩) (abs_le.mpr ⟨by linarith [hs.1],hs.2⟩) e
    exact outS (sA xA).1 (by linarith [ht.2,hs.1]))
    ⟨η,⟨η0.le,le_rfl⟩,rfl⟩ ⟨-η,⟨le_rfl,by linarith⟩,rfl⟩
  have BS : B ⊆ φ '' T := fun x hx => (sA (BA hx)).1
  have α0 : 0 < α := lt_of_le_of_ne hα.1 (outS (BS b.left)).symm
  have β0 : β < 0 := lt_of_le_of_ne hβ.2 (outS (BS b.right))
  have small {t : ℝ} (ht : t ∈ Icc β α) : |t| ≤ η :=
    abs_le.mpr ⟨hβ.1.trans ht.1,ht.2.trans hα.2⟩
  let K := (fun θ => φ (v θ)) '' Icc β α
  have k : Arc K (φ (v α)) (φ (v β)) := by
    have lt : β < α := β0.trans α0
    have r : Arc (Icc β α) β α := by
      refine ⟨⟨fun t => β+t*(α-β),by fun_prop⟩,fun s t e => ?_,by simp,by simp,?_⟩
      · exact Subtype.ext (mul_right_cancel₀ (sub_ne_zero.mpr lt.ne') (add_left_cancel e))
      · have d : 0 < α-β := sub_pos.mpr lt
        ext x
        constructor
        · rintro ⟨t,rfl⟩
          change β+t*(α-β) ∈ _
          have := mul_nonneg t.2.1 d.le
          have := mul_le_of_le_one_left d.le t.2.2
          constructor <;> linarith
        · intro hx
          refine ⟨⟨(x-β)/(α-β),div_nonneg (by linarith [hx.1]) d.le,
            (div_le_one d).mpr (by linarith [hx.2])⟩,?_⟩
          change β+(x-β)/(α-β)*(α-β) = x
          rw [div_mul_cancel₀ _ d.ne']; ring
    exact (r.image (φc.comp vc) fun s hs t ht e => vinj (small hs) (small ht) e).symm
  have meet : B ∩ K ⊆ {φ (v α),φ (v β)} := by
    rintro _ ⟨xB,t,ht,rfl⟩
    rcases le_total 0 t with h | h
    · exact Or.inl (bP ⟨xB,t,⟨h,(le_abs_self t).trans (small ht)⟩,rfl⟩)
    · exact Or.inr (bQ ⟨xB,t,⟨(abs_le.mp (small ht)).1,h⟩,rfl⟩)
  have loop := loop_of_arcs b k meet
  have cB : c ∉ B := fun h => outS (by rw [φv0]; exact BS h) rfl
  have cK : c ∈ K := ⟨0,⟨β0.le,α0.le⟩,φv0⟩
  have LR : ∀ z ∈ B ∪ K, ‖z‖ ∈ Ioo 1 2 := by
    rintro z (h | ⟨t,-,rfl⟩)
    · obtain ⟨w,hw,rfl⟩ := BS h
      exact TR hw.1
    · exact TR (by rw [vre]; constructor <;> linarith)
  refine ⟨B ∪ K,loop,LR,?_,?_⟩
  · refine (fA.subset (inter_subset_inter_left Γ BA)).subset ?_
    rintro z ⟨h | ⟨t,ht,rfl⟩,m⟩
    · exact ⟨h,m⟩
    · exact ((hε t ((small ht).trans_lt ηε)).1 m).elim
  obtain ⟨δ,δ0,hδ⟩ : ∃ δ > 0, ∀ w : ℂ, |w.re| < δ → |w.im| < δ → φ w ∉ B := by
    have o : IsOpen (φ ⁻¹' Bᶜ) := b.compact.isClosed.isOpen_compl.preimage φc
    obtain ⟨ε,ε0,h⟩ := isOpen_iff.mp o 0 (by change φ 0 ∉ B; simpa [φ] using cB)
    refine ⟨ε/2,half_pos ε0,fun w h1 h2 => h ?_⟩
    rw [mem_ball_zero_iff]
    linarith [Complex.norm_le_abs_re_add_abs_im w]
  have o := around_origin loop (Or.inr cK) (lt_min (lt_min δ0 one_pos) (lt_min α0 (neg_pos.mpr β0)))
    (fun t ht => ?_) (fun h => absurd (LR 0 h).1 (by norm_num)) (fun w h1 h2 => ?_)
  · exact stay_inside loop (convex_closedBall (0:ℂ) 1).isPreconnected (fun z hz h => by
      have := (LR z h).1
      rw [mem_closedBall_zero_iff] at hz
      linarith) (mem_closedBall_self zero_le_one) o
  · rcases ht with h | ⟨s,hs,e⟩
    · obtain ⟨w,hw,e⟩ := BS h
      exact (exp_cut hw.2 (Complex.ofReal_im t) (cancel e)).elim
    · have := exp_strip (by rw [vim]; linarith [small hs]) (by simpa using pi) (cancel e)
      simpa [vre] using (congrArg Complex.re this).symm
  · simp only [lt_min_iff] at h1 h2
    constructor
    · rintro (h | ⟨s,hs,e⟩)
      · exact (hδ w h1.1.1 h2.1.1 h).elim
      · have := exp_strip (by rw [vim]; linarith [small hs]) (by linarith [h2.1.2]) (cancel e)
        rw [← this,vre]
    · intro h
      refine Or.inr ⟨w.im,⟨?_,?_⟩,?_⟩
      · linarith [(abs_lt.mp h2.2.2).1]
      · linarith [(abs_lt.mp h2.2.1).2]
      · exact congrArg φ (Complex.ext (by rw [vre,h]) (vim _))

end
end Kinsey.TopologyOfSurfaces.Chapter10.Tiling
