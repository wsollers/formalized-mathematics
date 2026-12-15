import Bartle.RealAnalysis.Chapter04.Clusters

/-! §§4.1.4–9. Maps are arbitrary extensions from A; only the punctured germ is used. -/
namespace Bartle.RealAnalysis.Chapter04
noncomputable section
open Set Filter Topology Chapter03

abbrev p110_l46 (A : Set ℝ) (c : ℝ) (f : ℝ → ℝ) (L : ℝ) :=
  Tendsto f (approach A c) (𝓝 L)
abbrev Has := p110_l46
abbrev p110_l59 (A : Set ℝ) (c : ℝ) (f : ℝ → ℝ) := ¬ ∃ L, Has A c f L
abbrev NoLimit := p110_l59

variable {A B : Set ℝ} {c x L M : ℝ} {f g : ℝ → ℝ}

theorem inputs (A : Set ℝ) (c : ℝ) : ∀ᶠ x in approach A c, x ∈ A ∧ x ≠ c :=
  self_mem_nhdsWithin

theorem inputLim (A : Set ℝ) (c : ℝ) : Has A c (fun x => x) c :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem narrow (s : B ⊆ A) : approach B c ≤ approach A c :=
  nhdsWithin_mono c fun _ hx => ⟨s hx.1,hx.2⟩

theorem p109_l47 (h : ¬ Accum A c) (f : ℝ → ℝ) (L : ℝ) : Has A c f L := by
  have E : approach A c = ⊥ := by
    by_contra H
    exact h (accPt_principal_iff_nhdsWithin.mpr ⟨H⟩)
  rw [Has,p110_l46,E]
  exact tendsto_bot

theorem p110_l34 (e : EqOn f g (A \ {c})) : Has A c f L ↔ Has A c g L := by
  have E : f =ᶠ[approach A c] g := (inputs A c).mono fun _ hx => e hx
  exact ⟨fun h => h.congr' E,fun h => h.congr' E.symm⟩

theorem p110_l35 : Has (A \ {c}) c f L ↔ Has A c f L := by
  have e : (A \ {c}) \ {c} = A \ {c} :=
    Subset.antisymm diff_subset fun _ h => ⟨h,h.2⟩
  simp only [Has,p110_l46,approach,e]

theorem p110_l44 : 0 < |x-c| ↔ x ≠ c := abs_pos.trans sub_ne_zero

theorem radius : Has A c f L ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, x ≠ c → |x-c| < δ → |f x-L| < ε := by
  rw [Has,p110_l46,approach,Metric.tendsto_nhdsWithin_nhds]
  simp only [Real.dist_eq, mem_diff, mem_singleton_iff]
  constructor
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun _ hx hn => H ⟨hx,hn⟩⟩
  · intro h ε he
    obtain ⟨δ,hd,H⟩ := h ε he
    exact ⟨δ,hd,fun x hx => H x hx.1 hx.2⟩

theorem definition_4_1_4 (_hc : Accum A c) : Has A c f L ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, 0 < |x-c| → |x-c| < δ → |f x-L| < ε := by
  simp only [radius,p110_l44]

theorem p110_l42 (h : Has A c f L) : ∃ δ : ℝ → ℝ, ∀ ε > 0,
    0 < δ ε ∧ ∀ x ∈ A, x ≠ c → |x-c| < δ ε → |f x-L| < ε := by
  choose! δ hd H using radius.mp h
  exact ⟨δ, fun ε he => ⟨hd ε he,H ε he⟩⟩

theorem theorem_4_1_5 (hc : Accum A c) (h : Has A c f L) (k : Has A c f M) : L = M := by
  haveI : (approach A c).NeBot := accPt_principal_iff_nhdsWithin.mp hc
  exact tendsto_nhds_unique h k

theorem p111_l18 (c r : ℝ) : Ioo (c-r) (c+r) = {x | |x-c| < r} :=
  Set.ext fun _ => strip

theorem theorem_4_1_6 (_hc : Accum A c) : Has A c f L ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ A, x ≠ c → x ∈ Ioo (c-δ) (c+δ) → f x ∈ Ioo (L-ε) (L+ε) := by
  simp only [radius,strip]

theorem figure_4_1_1 (hc : Accum A c) (h : Has A c f L) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > 0, MapsTo f ((A \ {c}) ∩ Ioo (c-δ) (c+δ)) (Ioo (L-ε) (L+ε)) := by
  obtain ⟨δ,hd,H⟩ := (theorem_4_1_6 hc).mp h ε he
  exact ⟨δ,hd,fun x hx => H x hx.1.1 hx.1.2 hx.2⟩

theorem p114_l03 (h : ¬ Has A c f L) : ∃ ε > 0, ∃ u, PathTo A c u ∧
    ∀ n ≥ 1, |u n-c| < 1/(n:ℝ) ∧ ε ≤ |f (u n)-L| := by
  rw [radius] at h
  push Not at h
  obtain ⟨ε,he,H⟩ := h
  exact ⟨ε,he,choosePath H⟩

theorem theorem_4_1_8 (_hc : Accum A c) : Has A c f L ↔
    ∀ u, PathTo A c u → Lim (f ∘ u) L := by
  refine ⟨fun h _ hu => h.comp (alongPath hu),?_⟩
  intro h
  by_contra H
  obtain ⟨ε,he,u,hu,k⟩ := p114_l03 H
  obtain ⟨n,hn,hn'⟩ := ((eventually_ge_atTop 1).and (p108_l47.mp (h u hu) ε he)).exists
  exact (k n hn).2.not_gt hn'

theorem p114_l16 (c : ℝ) : Has univ c (fun x => x^2) (c^2) :=
  (theorem_4_1_8 (fullAccum c)).mpr fun _ hu => hu.1.pow 2

theorem theorem_4_1_9_a (hc : Accum A c) : ¬ Has A c f L ↔
    ∃ u, PathTo A c u ∧ ¬ Lim (f ∘ u) L := by
  rw [theorem_4_1_8 hc]
  simp only [not_forall, _root_.not_imp, exists_prop]

private theorem mergePaths {u v : SeqR} (hu : PathTo A c u) (hv : PathTo A c v) :
    ∃ w, PathTo A c w ∧ (∀ n : ℕ, w (2*n) = u (n+1)) ∧
      ∀ n : ℕ, w (2*n+1) = v (n+1) := by
  let w : SeqR := fun n => if n % 2 = 0 then u (n/2+1) else v (n/2+1)
  refine ⟨w,⟨p108_l47.mpr ?_,?_⟩,?_,?_⟩
  · intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((p108_l47.mp hu.1 ε he).and (p108_l47.mp hv.1 ε he))
    filter_upwards [eventually_ge_atTop (2*N)] with n hn
    dsimp [w]
    split
    · exact (hN (n/2+1) (by omega)).1
    · exact (hN (n/2+1) (by omega)).2
  · intro n _
    dsimp [w]
    split
    · exact hu.2 _ (by omega)
    · exact hv.2 _ (by omega)
  · intro n
    simp [w]
  · intro n
    simp [w,show (2*n+1)%2 ≠ 0 by omega,show (2*n+1)/2 = n by omega]

theorem theorem_4_1_9_b (hc : Accum A c) : NoLimit A c f ↔
    ∃ u, PathTo A c u ∧ ¬ ∃ L, Lim (f ∘ u) L := by
  constructor
  · intro h
    by_contra H
    push Not at H
    obtain ⟨u,hu⟩ := theorem_4_1_2.mp hc
    obtain ⟨L,hL⟩ := H u hu
    apply h
    refine ⟨L,(theorem_4_1_8 hc).mpr ?_⟩
    intro v hv
    obtain ⟨w,hw,he,ho⟩ := mergePaths hu hv
    obtain ⟨M,hM⟩ := H w hw
    have even : Lim (fun n => f (u (n+1))) M := by
      simpa only [Function.comp_def,he] using
        hM.comp (show StrictMono (fun n : ℕ => 2*n) from fun _ _ e => by dsimp only; omega).tendsto_atTop
    have odd : Lim (fun n => f (v (n+1))) M := by
      simpa only [Function.comp_def,ho] using
        hM.comp (show StrictMono (fun n : ℕ => 2*n+1) from fun _ _ e => by dsimp only; omega).tendsto_atTop
    have e : L = M := tendsto_nhds_unique (hL.comp (tendsto_add_atTop_nat 1)) even
    rw [e]
    exact (tendsto_add_atTop_iff_nat 1).mp odd
  · rintro ⟨u,hu,H⟩ ⟨L,h⟩
    exact H ⟨L,h.comp (alongPath hu)⟩

theorem p115_l24 {u v : SeqR} (hu : PathTo A c u) (hv : PathTo A c v)
    (p : Lim (f ∘ u) L) (q : Lim (f ∘ v) M) (d : L ≠ M) : NoLimit A c f := by
  rintro ⟨b,h⟩
  exact d ((tendsto_nhds_unique p (h.comp (alongPath hu))).trans
    (tendsto_nhds_unique (h.comp (alongPath hv)) q))

abbrev VacuityWithoutAccumulation := @p109_l47
abbrev IgnoreCenter := @p110_l34
abbrev DeleteCenter := @p110_l35
abbrev PuncturedLimit := @definition_4_1_4
abbrev RadiusChoice := @p110_l42
abbrev PositiveDistance := @p110_l44
abbrev FunctionLimit := @p110_l46
abbrev FunctionDivergence := @p110_l59
abbrev UniqueLimit := @theorem_4_1_5
abbrev OpenStrip := @p111_l18
abbrev GraphWindow := @figure_4_1_1
abbrev NeighborhoodTest := @theorem_4_1_6
abbrev SequentialCriterion := @theorem_4_1_8
abbrev EscapingPath := @p114_l03
abbrev SequentialSquare := @p114_l16
abbrev MissedTarget := @theorem_4_1_9_a
abbrev DivergentPath := @theorem_4_1_9_b
abbrev TwoPaths := @p115_l24

end
end Bartle.RealAnalysis.Chapter04
