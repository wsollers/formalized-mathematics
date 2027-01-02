import Kinsey.TopologyOfSurfaces.Chapter04.HoleCharts

/-!
Sewing two disjoint families of rim circles of a space together gives a surface,
when the space is a surface away from the rims and a half-disc neighbourhood
surrounds each rim point. The two families may lie in one piece or in two.
-/

namespace Kinsey.TopologyOfSurfaces.Chapter04
open Set Topology Function Metric
open scoped ComplexConjugate
noncomputable section

variable {Y G X S : Type*} [TopologicalSpace Y] [TopologicalSpace G] [TopologicalSpace X]
  [TopologicalSpace S]

/-- The open square of half side `δ` around the origin. -/
def box (δ : ℝ) : Set ℂ := {w | |w.re| < δ ∧ |w.im| < δ}

lemma box_open (δ : ℝ) : IsOpen (box δ) :=
  (isOpen_lt (f := fun w : ℂ => |w.re|) (g := fun _ => δ) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun w : ℂ => |w.im|) (g := fun _ => δ) (by fun_prop) continuous_const)

lemma box_zero {δ : ℝ} (h : 0 < δ) : (0:ℂ) ∈ box δ := by simp [box,h]

lemma box_mono {δ ε : ℝ} (h : δ ≤ ε) : box δ ⊆ box ε :=
  fun _ hw => ⟨hw.1.trans_le h,hw.2.trans_le h⟩

lemma box_conj {δ : ℝ} {w : ℂ} (h : w ∈ box δ) : conj w ∈ box δ := by
  simpa [box] using h

lemma box_small {U : Set ℂ} (hU : U ∈ 𝓝 (0:ℂ)) : ∃ δ : ℝ, 0 < δ ∧ box δ ⊆ U := by
  obtain ⟨r,r0,hr⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨r/2,by positivity,fun w hw => hr (mem_ball_zero_iff.mpr ?_)⟩
  have := Complex.norm_le_abs_re_add_abs_im w
  have h1 : |w.re| < r/2 := hw.1
  have h2 : |w.im| < r/2 := hw.2
  linarith

/-- A half-disc neighbourhood of the rim point `c 0`, with the rim curve `c` along its
straight side. -/
structure Hem (c : ℝ → Y) (rims : Set Y) (δ : ℝ) (α : ℂ → Y) : Prop where
  cont : ContinuousOn α (box δ ∩ {w | 0 ≤ w.im})
  inj : InjOn α (box δ ∩ {w | 0 ≤ w.im})
  opens : ∀ V, IsOpen V → V ⊆ box δ → IsOpen (α '' (V ∩ {w | 0 ≤ w.im}))
  flat : ∀ w ∈ box δ, w.im = 0 → α w = c w.re
  high : ∀ w ∈ box δ, 0 < w.im → α w ∉ rims

lemma Hem.shrink {c : ℝ → Y} {rims : Set Y} {δ ε : ℝ} {α : ℂ → Y}
    (h : Hem c rims δ α) (le : ε ≤ δ) : Hem c rims ε α where
  cont := h.cont.mono (inter_subset_inter_left _ (box_mono le))
  inj := h.inj.mono (inter_subset_inter_left _ (box_mono le))
  opens V hV s := h.opens V hV (s.trans (box_mono le))
  flat w hw := h.flat w (box_mono le hw)
  high w hw := h.high w (box_mono le hw)

lemma Hem.near {c : ℝ → Y} {rims : Set Y} {δ : ℝ} {α : ℂ → Y}
    (h : Hem c rims δ α) (d0 : 0 < δ) {U : Set Y} (oU : IsOpen U) (hU : c 0 ∈ U) :
    ∃ η > 0, η ≤ δ ∧ ∀ w ∈ box η, 0 ≤ w.im → α w ∈ U := by
  have z0 : (0:ℂ) ∈ box δ ∩ {w | 0 ≤ w.im} := ⟨box_zero d0,show (0:ℝ) ≤ (0:ℂ).im from le_rfl⟩
  have e : α 0 = c 0 := h.flat 0 z0.1 (by simp)
  have := h.cont 0 z0 (oU.mem_nhds (by rw [e]; exact hU))
  rw [Filter.mem_map,mem_nhdsWithin] at this
  obtain ⟨O,oO,h0,sub⟩ := this
  obtain ⟨η,η0,hη⟩ := box_small ((oO.inter (box_open δ)).mem_nhds ⟨h0,z0.1⟩)
  refine ⟨min η δ,lt_min η0 d0,min_le_right _ _,fun w hw k => ?_⟩
  have := hη (box_mono (min_le_left _ _) hw)
  exact sub ⟨this.1,this.2,k⟩

/-- The quotient map which matches `a z` with `b z` and does nothing else. -/
structure Sewn (a b : S → Y) (π : Y → G) : Prop where
  quot : IsQuotientMap π
  fib : ∀ x y, π x = π y ↔ x = y ∨ (∃ z, x = a z ∧ y = b z) ∨ ∃ z, x = b z ∧ y = a z
  cont_left : Continuous a
  cont_right : Continuous b
  inj_left : Injective a
  inj_right : Injective b
  apart : ∀ x y, a x ≠ b y

namespace Sewn
variable {a b : S → Y} {π : Y → G}

lemma swap (s : Sewn a b π) : Sewn b a π where
  quot := s.quot
  fib x y := by rw [s.fib,or_comm (a := ∃ z, x = a z ∧ y = b z)]
  cont_left := s.cont_right
  cont_right := s.cont_left
  inj_left := s.inj_right
  inj_right := s.inj_left
  apart x y := (s.apart y x).symm

lemma join (s : Sewn a b π) (z : S) : π (a z) = π (b z) :=
  (s.fib _ _).mpr (.inr (.inl ⟨z,rfl,rfl⟩))

lemma closed [CompactSpace S] (s : Sewn a b π) [T2Space Y] : IsClosedMap π := by
  intro C hC
  rw [← s.quot.isClosed_preimage]
  have : π ⁻¹' (π '' C) = C ∪ (b '' (a ⁻¹' C) ∪ a '' (b ⁻¹' C)) := by
    ext y
    constructor
    · rintro ⟨x,hx,e⟩
      rcases (s.fib _ _).mp e with rfl | ⟨z,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
      · exact .inl hx
      · exact .inr (.inl ⟨z,hx,rfl⟩)
      · exact .inr (.inr ⟨z,hx,rfl⟩)
    · rintro (h | ⟨z,hz,rfl⟩ | ⟨z,hz,rfl⟩)
      · exact ⟨y,h,rfl⟩
      · exact ⟨_,hz,s.join z⟩
      · exact ⟨_,hz,(s.join z).symm⟩
  rw [this]
  exact hC.union (((hC.preimage s.cont_left).isCompact.image s.cont_right).isClosed.union
    ((hC.preimage s.cont_right).isCompact.image s.cont_left).isClosed)

lemma fiber_compact (s : Sewn a b π) (y : Y) : IsCompact (π ⁻¹' {π y}) := by
  have sub : π ⁻¹' {π y} ⊆ {y} ∪ (b '' (a ⁻¹' {y}) ∪ a '' (b ⁻¹' {y})) := by
    intro x hx
    rcases (s.fib _ _).mp hx with rfl | ⟨z,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · exact .inl rfl
    · exact .inr (.inr ⟨z,rfl,rfl⟩)
    · exact .inr (.inl ⟨z,rfl,rfl⟩)
  refine Set.Finite.isCompact (Finite.subset ((finite_singleton y).union (.union ?_ ?_)) sub)
  · exact ((finite_singleton y).preimage s.inj_left.injOn).image b
  · exact ((finite_singleton y).preimage s.inj_right.injOn).image a

lemma hausdorff [CompactSpace S] (s : Sewn a b π) [T2Space Y] : T2Space G := by
  refine ⟨fun x y ne => ?_⟩
  obtain ⟨x,rfl⟩ := s.quot.surjective x
  obtain ⟨y,rfl⟩ := s.quot.surjective y
  obtain ⟨U,V,oU,oV,hU,hV,hd⟩ := SeparatedNhds.of_isCompact_isCompact (s.fiber_compact x)
    (s.fiber_compact y) (Disjoint.preimage _ (disjoint_singleton.mpr ne))
  refine ⟨(π '' Uᶜ)ᶜ,(π '' Vᶜ)ᶜ,(s.closed _ oU.isClosed_compl).isOpen_compl,
    (s.closed _ oV.isClosed_compl).isOpen_compl,?_,?_,disjoint_left.mpr fun z hz hw => ?_⟩
  · rintro ⟨z,hz,e⟩; exact hz (hU e)
  · rintro ⟨z,hz,e⟩; exact hz (hV e)
  · obtain ⟨t,rfl⟩ := s.quot.surjective z
    exact disjoint_left.mp hd (not_not.mp fun k => hz ⟨t,k,rfl⟩) (not_not.mp fun k => hw ⟨t,k,rfl⟩)

/-- Away from the rims nothing changes. -/
lemma round_off [CompactSpace S] (s : Sewn a b π) [T2Space Y] {y : Y} (hy : y ∉ range a ∪ range b)
    (r : RoundAt 2 y) : RoundAt 2 (π y) := by
  have cl : IsClosed (range a ∪ range b) :=
    (isCompact_range s.cont_left).isClosed.union (isCompact_range s.cont_right).isClosed
  have only {x z : Y} (hx : x ∉ range a ∪ range b) (e : π z = π x) : z = x := by
    rcases (s.fib _ _).mp e with h | ⟨z,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
    · exact h
    · exact absurd (.inr ⟨z,rfl⟩) hx
    · exact absurd (.inl ⟨z,rfl⟩) hx
  have f : IsOpenEmbedding fun z : ↥(range a ∪ range b)ᶜ => π z.val := by
    refine .of_continuous_injective_isOpenMap (s.quot.continuous.comp continuous_subtype_val)
      (fun x z e => Subtype.ext (only z.property e)) fun U hU => ?_
    have : (fun z : ↥(range a ∪ range b)ᶜ => π z.val) '' U = π '' (Subtype.val '' U) :=
      image_comp π Subtype.val U
    rw [this,← s.quot.isOpen_preimage]
    convert cl.isOpen_compl.isOpenMap_subtype_val U hU using 1
    ext z
    constructor
    · rintro ⟨x,hx,e⟩
      obtain ⟨w,_,rfl⟩ := hx
      rw [only w.property e.symm]; exact ⟨w,‹_›,rfl⟩
    · exact fun hz => ⟨z,hz,rfl⟩
  exact round_push f (round_pull cl.isOpen_compl subset_rfl ⟨y,hy⟩ hy r)

section Chart
variable {m : ℝ → S} {δ : ℝ} {α β : ℂ → Y}

/-- The two half-discs side by side. -/
def sheets (π : Y → G) (α β : ℂ → Y) (w : ℂ) : G := if 0 ≤ w.im then π (α w) else π (β (conj w))

lemma sheets_up {w : ℂ} (h : 0 ≤ w.im) : sheets π α β w = π (α w) := if_pos h

lemma sheets_down (s : Sewn a b π) (hα : Hem (fun t => a (m t)) (range a ∪ range b) δ α)
    (hβ : Hem (fun t => b (m t)) (range a ∪ range b) δ β) {w : ℂ} (hw : w ∈ box δ) (h : w.im ≤ 0) :
    sheets π α β w = π (β (conj w)) := by
  rcases h.lt_or_eq with h | h
  · exact if_neg (not_le.mpr h)
  · rw [sheets_up h.ge,hα.flat w hw h,hβ.flat _ (box_conj hw) (by simp [h]),Complex.conj_re]
    exact s.join _

lemma hem_other (s : Sewn a b π) (hα : Hem (fun t => a (m t)) (range a ∪ range b) δ α) {w : ℂ} (hw : w ∈ box δ)
    (h : 0 ≤ w.im) (z : S) : α w ≠ b z := by
  rcases h.eq_or_lt with h | h
  · rw [hα.flat w hw h.symm]; exact s.apart _ _
  · exact fun e => hα.high w hw h (.inr ⟨z,e.symm⟩)

lemma hem_inj (s : Sewn a b π) (hα : Hem (fun t => a (m t)) (range a ∪ range b) δ α) {v w : ℂ} (hv : v ∈ box δ)
    (hw : w ∈ box δ) (kv : 0 ≤ v.im) (kw : 0 ≤ w.im) (e : π (α v) = π (α w)) : v = w := by
  rcases (s.fib _ _).mp e with h | ⟨z,_,h⟩ | ⟨z,h,_⟩
  · exact hα.inj ⟨hv,kv⟩ ⟨hw,kw⟩ h
  · exact absurd h (s.hem_other hα hw kw z)
  · exact absurd h (s.hem_other hα hv kv z)

/-- Around a seam point the two half-discs make a disc. -/
lemma round_seam (s : Sewn a b π) (d0 : 0 < δ) (hα : Hem (fun t => a (m t)) (range a ∪ range b) δ α)
    (hβ : Hem (fun t => b (m t)) (range a ∪ range b) δ β)
    (dis : ∀ v ∈ box δ, ∀ w ∈ box δ, 0 ≤ v.im → 0 ≤ w.im → α v ≠ β w) : RoundAt 2 (π (a (m 0))) := by
  have hβ' : Hem (fun t => b (m t)) (range b ∪ range a) δ β := by rw [union_comm]; exact hβ
  have mixed {v w : ℂ} (hv : v ∈ box δ) (hw : w ∈ box δ) (kv : 0 ≤ v.im) (kw : w.im < 0)
      (e : sheets π α β v = sheets π α β w) : False := by
    have hw' := box_conj hw
    have kw' : 0 < (conj w).im := by simpa using kw
    rw [sheets_up kv,s.sheets_down hα hβ hw kw.le] at e
    rcases (s.fib _ _).mp e with h | ⟨z,_,h⟩ | ⟨z,_,h⟩
    · exact dis _ hv _ hw' kv kw'.le h
    · exact hβ.high _ hw' kw' (.inr ⟨z,h.symm⟩)
    · exact hβ.high _ hw' kw' (.inl ⟨z,h.symm⟩)
  have emb : IsOpenEmbedding fun w : box δ => sheets π α β w.val := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine continuous_if_le (f := fun _ : box δ => (0:ℝ)) (g := fun w => w.val.im)
        (f' := fun w => π (α w.val)) (g' := fun w => π (β (conj w.val))) continuous_const
        (by fun_prop) ?_ ?_ fun w h => ?_
      · exact s.quot.continuous.comp_continuousOn (hα.cont.comp continuous_subtype_val.continuousOn
          fun w hw => ⟨w.property,hw⟩)
      · refine s.quot.continuous.comp_continuousOn (hβ.cont.comp
          (Complex.continuous_conj.comp continuous_subtype_val).continuousOn fun w hw => ?_)
        refine ⟨box_conj w.property,?_⟩
        change 0 ≤ (conj w.val).im
        have : w.val.im ≤ 0 := hw
        simpa using this
      · have h' : 0 = w.val.im := h
        rw [← s.sheets_down hα hβ w.property h'.ge,sheets_up h'.le]
    · rintro ⟨v,hv⟩ ⟨w,hw⟩ e
      change sheets π α β v = sheets π α β w at e
      refine Subtype.ext ?_
      change v = w
      rcases le_or_gt 0 v.im with kv | kv <;> rcases le_or_gt 0 w.im with kw | kw
      · rw [sheets_up kv,sheets_up kw] at e
        exact s.hem_inj hα hv hw kv kw e
      · exact (mixed hv hw kv kw e).elim
      · exact (mixed hw hv kw kv e.symm).elim
      · rw [s.sheets_down hα hβ hv kv.le,s.sheets_down hα hβ hw kw.le] at e
        have := s.swap.hem_inj hβ' (box_conj hv) (box_conj hw) (by simpa using kv.le)
          (by simpa using kw.le) e
        exact (starRingEnd ℂ).injective this
    · intro V hV
      obtain ⟨V,oV,rfl⟩ := (box_open δ).isOpenEmbedding_subtypeVal.isInducing.isOpen_iff.mp hV
      let W := V ∩ box δ
      have oW : IsOpen W := oV.inter (box_open δ)
      have im : (fun w : box δ => sheets π α β w.val) '' (Subtype.val ⁻¹' V) =
          sheets π α β '' W := by
        ext y
        constructor
        · rintro ⟨w,hw,rfl⟩; exact ⟨w.val,⟨hw,w.property⟩,rfl⟩
        · rintro ⟨w,hw,rfl⟩; exact ⟨⟨w,hw.2⟩,hw.1,rfl⟩
      rw [im,← s.quot.isOpen_preimage]
      have pre : π ⁻¹' (sheets π α β '' W) = α '' (W ∩ {w | 0 ≤ w.im}) ∪
          β '' ((conj : ℂ → ℂ) ⁻¹' W ∩ {w | 0 ≤ w.im}) := by
        ext y
        constructor
        · rintro ⟨w,hw,e⟩
          rcases le_or_gt 0 w.im with k | k
          · rw [sheets_up k] at e
            rcases (s.fib _ _).mp e with h | ⟨z,h,rfl⟩ | ⟨z,h,_⟩
            · exact .inl ⟨w,⟨hw,k⟩,h⟩
            · rcases k.eq_or_lt with k | k
              · rw [hα.flat w hw.2 k.symm] at h
                have cw : conj w = w := Complex.conj_eq_iff_im.mpr k.symm
                refine .inr ⟨w,⟨by rw [mem_preimage,cw]; exact hw,k.le⟩,?_⟩
                rw [hβ.flat w hw.2 k.symm,s.inj_left h]
              · exact absurd (.inl ⟨z,h.symm⟩) (hα.high w hw.2 k)
            · exact absurd h (s.hem_other hα hw.2 k z)
          · rw [s.sheets_down hα hβ hw.2 k.le] at e
            have k' : 0 < (conj w).im := by simpa using k
            rcases (s.fib _ _).mp e with h | ⟨z,h,_⟩ | ⟨z,h,_⟩
            · exact .inr ⟨conj w,⟨by rw [mem_preimage,Complex.conj_conj]; exact hw,k'.le⟩,h⟩
            · exact absurd (.inl ⟨z,h.symm⟩) (hβ.high _ (box_conj hw.2) k')
            · exact absurd (.inr ⟨z,h.symm⟩) (hβ.high _ (box_conj hw.2) k')
        · rintro (⟨w,⟨hw,k⟩,rfl⟩ | ⟨w,⟨hw,k⟩,rfl⟩)
          · exact ⟨w,hw,sheets_up k⟩
          · refine ⟨conj w,hw,?_⟩
            rw [s.sheets_down hα hβ hw.2 (by simpa using k),Complex.conj_conj]
      rw [pre]
      refine (hα.opens W oW inter_subset_right).union (hβ.opens _ (oW.preimage
        Complex.continuous_conj) fun w hw => ?_)
      simpa using box_conj hw.2
  have := round_push emb (x := ⟨0,box_zero d0⟩) (round_plane (box_open δ) ⟨0,box_zero d0⟩)
  change RoundAt 2 (sheets π α β 0) at this
  rw [sheets_up (by simp),hα.flat 0 (box_zero d0) (by simp)] at this
  simpa using this

end Chart

/-- The sewn space is a Hausdorff surface. -/
theorem surface [CompactSpace S] (s : Sewn a b π) [T2Space Y] (m : S → ℝ → S) (m0 : ∀ u, m u 0 = u)
    (ha : ∀ u, ∃ δ > 0, ∃ α, Hem (fun t => a (m u t)) (range a ∪ range b) δ α)
    (hb : ∀ u, ∃ δ > 0, ∃ β, Hem (fun t => b (m u t)) (range a ∪ range b) δ β)
    (r : ∀ y, y ∉ range a ∪ range b → RoundAt 2 y) : Surface G := by
  have main (u : S) : RoundAt 2 (π (a u)) := by
    obtain ⟨δ,d0,α,hα⟩ := ha u
    obtain ⟨ε,e0,β,hβ⟩ := hb u
    obtain ⟨U,V,oU,oV,hU,hV,hd⟩ := t2_separation (s.apart u u)
    obtain ⟨η,η0,le,h1⟩ := hα.near d0 oU (by simpa [m0] using hU)
    obtain ⟨θ,θ0,le',h2⟩ := hβ.near e0 oV (by simpa [m0] using hV)
    have := s.round_seam (lt_min η0 θ0) (hα.shrink ((min_le_left _ _).trans le))
      (hβ.shrink ((min_le_right _ _).trans le')) fun v hv w hw kv kw e =>
        disjoint_left.mp hd (h1 v (box_mono (min_le_left _ _) hv) kv)
          (e ▸ h2 w (box_mono (min_le_right _ _) hw) kw)
    rwa [m0] at this
  refine ⟨s.hausdorff,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := s.quot.surjective x
  by_cases h : y ∈ range a ∪ range b
  · rcases h with ⟨u,rfl⟩ | ⟨u,rfl⟩
    · exact main u
    · rw [← s.join]; exact main u
  · exact s.round_off h (r y h)

end Sewn
end
end Kinsey.TopologyOfSurfaces.Chapter04
