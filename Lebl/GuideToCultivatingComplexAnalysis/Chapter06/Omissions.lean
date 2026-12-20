import Lebl.GuideToCultivatingComplexAnalysis.Chapter06.Coordinates
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Extensions
import Lebl.GuideToCultivatingComplexAnalysis.Chapter05.Density
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.CompleteMetrizable

noncomputable section
namespace Lebl.GuideToCultivatingComplexAnalysis.Chapter06
open Complex Set Metric Filter Chapter01 Chapter02 Chapter03 Chapter04 Chapter05
open scoped Topology
variable {f : ℂ → ℂ} {S : Set ℂ}

def ringDomain : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

theorem exercise_6_3_6 : ¬ Biholomorphic (disc \ {0}) ringDomain := by
  rintro ⟨f,b⟩
  obtain ⟨g,c,i⟩ := inverseBio b
  have H : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ disc \ {0} :=
    ((discOpen.eventually_mem zeroDisc).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_set.mpr self_mem_nhdsWithin)
  obtain ⟨F,D,e⟩ := theorem_5_2_2 discOpen zeroDisc b.2.1
    ⟨2,H.mono fun z hz => (b.1.mapsTo hz).2.le⟩
  have h := (D 0 zeroDisc).continuousAt.continuousWithinAt (s := ({0} : Set ℂ)ᶜ)
  have E : ∀ᶠ z in 𝓝[≠] (0:ℂ), 1 < ‖F z‖ ∧ ‖F z‖ < 2 :=
    H.mono fun z hz => e hz ▸ (show 1 < ‖f z‖ ∧ ‖f z‖ < 2 from b.1.mapsTo hz)
  have low := ge_of_tendsto h.norm (E.mono fun _ t => t.1.le)
  have high := le_of_tendsto h.norm (E.mono fun _ t => t.2.le)
  have n : ¬ ∀ᶠ z in 𝓝 (0:ℂ), F z = F 0 := by
    intro k
    obtain ⟨z,hz,v⟩ := (H.and ((eventually_eventually_nhds.mpr k).filter_mono
      nhdsWithin_le_nhds)).exists
    apply noFlatInj (discOpen.sdiff isClosed_singleton) b.1.injOn hz
    filter_upwards [(discOpen.sdiff isClosed_singleton).eventually_mem hz,v] with w hw r
    exact (e hw).trans (r.trans (v.self_of_nhds.symm.trans (e hz).symm))
  have l : F 0 ∈ ringDomain := by
    refine ⟨lt_of_le_of_ne low fun u => ?_,lt_of_le_of_ne high fun u => ?_⟩
    · have L : IsLocalMax (norm ∘ fun z => (F z)⁻¹) 0 := by
        filter_upwards [eventually_nhdsWithin_iff.mp E] with z hz
        by_cases v : z = 0
        · subst z; exact le_rfl
        simp only [Function.comp_apply,norm_inv,← u,inv_one]
        exact inv_le_one_of_one_le₀ (hz v).1.le
      have N := norm_pos_iff.mp (zero_lt_one.trans_le low)
      apply n
      apply (Complex.eventually_eq_of_isLocalMax_norm
        (show ∀ᶠ z in 𝓝 (0:ℂ), DifferentiableAt ℂ (fun w => (F w)⁻¹) z from by
          filter_upwards [discOpen.eventually_mem zeroDisc,
            (D 0 zeroDisc).continuousAt.eventually_ne N] with z hz hN
          exact (D z hz).inv hN) L).mono
      exact fun _ q => inv_injective q
    apply n
    apply Complex.eventually_eq_of_isLocalMax_norm ((discOpen.eventually_mem zeroDisc).mono D)
    filter_upwards [eventually_nhdsWithin_iff.mp E] with z hz
    by_cases v : z = 0
    · subst z; exact le_rfl
    exact (hz v).2.le.trans u.ge
  have r : Tendsto (g ∘ F) (𝓝[≠] 0) (𝓝 0) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (H.mono fun z hz => by
      rw [Function.comp_apply,← e hz,i.1 hz]; rfl)
  exact (c.1.mapsTo l).2 (tendsto_nhds_unique ((c.2.1 _ l).continuousAt.tendsto.comp h) r)
abbrev PunctureIsNotAnnulus := exercise_6_3_6

theorem exercise_6_3_8_hint (s : S.Countable) (k : IsClosed S) (n : S.Nonempty) :
    ∃ x ∈ S, ∀ᶠ z in 𝓝[≠] x, z ∉ S := by
  letI := k.completeSpace_coe
  letI := s.to_subtype
  letI := n.to_subtype
  obtain ⟨x,y,b⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun z : S => ({z} : Set S)) (fun _ => isClosed_singleton) (by ext y; exact iff_of_true (mem_iUnion.mpr ⟨y,rfl⟩) trivial)
  have h : y = x := mem_singleton_iff.mp (interior_subset b)
  subst y
  obtain ⟨r,t,m⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp b)
  refine ⟨x,x.property,?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x.val t),self_mem_nhdsWithin] with z hz j
  exact fun w => j (congrArg Subtype.val (show (⟨z,w⟩ : S) = x from
    m (show (⟨z,w⟩ : S) ∈ ball x r from hz)))
abbrev IsolatedByBaire := @exercise_6_3_8_hint

lemma extendSmall (k : IsClosed S) (s : S.Countable) (d : Holomorphic f Sᶜ)
    (m : MapsTo f Sᶜ disc) : ∃ a, ∀ z ∈ Sᶜ, f z = a := by
  let F := fun x => limUnder (𝓝[Sᶜ] x) f
  have dense := s.dense_compl ℝ
  have e : EqOn f F Sᶜ := by
    intro z hz
    haveI : (𝓝[Sᶜ] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense z)
    exact ((d z hz).continuousAt.continuousWithinAt (s := Sᶜ)).limUnder_eq.symm
  have extend (x) {G : ℂ → ℂ} (c : ContinuousAt G x)
      (a : f =ᶠ[𝓝[Sᶜ] x] G) : F x = G x ∧ ‖F x‖ ≤ 1 := by
    haveI : (𝓝[Sᶜ] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense x)
    have l : Tendsto f (𝓝[Sᶜ] x) (𝓝 (G x)) :=
      (c.tendsto.mono_left nhdsWithin_le_nhds).congr' a.symm
    refine ⟨l.limUnder_eq,?_⟩
    rw [show F x = G x from l.limUnder_eq]
    exact le_of_tendsto l.norm ((eventually_mem_set.mpr self_mem_nhdsWithin).mono
      fun _ h => (show ‖_‖ < 1 from m h).le)
  let A := interior {x | DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ 1}
  have inc : Sᶜ ⊆ A := interior_maximal (fun x hx =>
    ⟨(d _ hx).congr_of_eventuallyEq ((k.isOpen_compl.eventually_mem hx).mono fun _ h =>
      (e h).symm),by rw [← e hx]; exact (show ‖f x‖ < 1 from m hx).le⟩) k.isOpen_compl
  have all : Aᶜ = ∅ := by
    by_contra v
    obtain ⟨x,hx,H⟩ := exercise_6_3_8_hint
      (s.mono (show Aᶜ ⊆ S by simpa using compl_subset_compl.mpr inc))
      isOpen_interior.isClosed_compl (nonempty_iff_ne_empty.mpr v)
    have B : ∀ᶠ z in 𝓝[≠] x, DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 1 :=
      H.mono fun _ h => interior_subset (s := {x | DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ 1}) (not_not.mp h)
    have D : Isolated F x := B.mono fun _ h => h.1
    obtain ⟨G,a,t⟩ := (boundedExtension D).mp ⟨1,B.mono fun _ h => h.2⟩
    have j : F x = G x ∧ ‖F x‖ ≤ 1 := by
      apply extend x a.continuousAt
      filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_nhdsWithin_iff.mp t),
        self_mem_nhdsWithin] with z hz j
      exact (e j).trans (hz fun q => hx (q ▸ inc j))
    have w : F =ᶠ[𝓝 x] G := by
      filter_upwards [eventually_nhdsWithin_iff.mp t] with z hz
      exact if h : z = x then h.symm ▸ j.1 else hz h
    apply hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp B] with z hz
    by_cases h : z = x
    · subst z; exact ⟨a.differentiableAt.congr_of_eventuallyEq w,j.2⟩
    exact hz h
  have h (z) : DifferentiableAt ℂ F z ∧ ‖F z‖ ≤ 1 :=
    interior_subset (s := {x | DifferentiableAt ℂ F x ∧ ‖F x‖ ≤ 1}) (show z ∈ A from Classical.byContradiction fun j => notMem_empty z (all ▸ j))
  obtain ⟨a,b⟩ := boundedConstant (fun z => (h z).1) (fun z => (h z).2)
  exact ⟨a,fun z hz => (e hz).trans (b z)⟩

theorem exercise_6_3_8 (s : S.Countable) (k : IsClosed S) :
    ¬ ∃ V ⊆ disc, Biholomorphic Sᶜ V := by
  rintro ⟨V,v,f,b⟩
  obtain ⟨a,h⟩ := extendSmall k s b.2.1 (fun _ hz => v (b.1.mapsTo hz))
  obtain ⟨z,hz⟩ := (s.dense_compl ℝ).nonempty
  exact noFlatInj k.isOpen_compl b.1.injOn hz ((k.isOpen_compl.eventually_mem hz).mono
    fun w hw => (h w hw).trans (h z hz).symm)
abbrev CountableHolesPreventEmbedding := @exercise_6_3_8

theorem exercise_6_3_9 (d : Differentiable ℂ f) (i : Function.Injective f) :
    Function.Surjective f := by
  intro q
  by_contra miss
  obtain ⟨g,D,r⟩ := corollary_4_3_5 p099_l31.1 (f := fun z => f z-q)
    (fun z _ => (d z).sub_const _) (fun z _ => sub_ne_zero.mpr fun e => miss ⟨z,e⟩)
    2 (by decide)
  have j : Function.Injective g := by
    intro x y e
    apply i
    have H := r x trivial
    rw [e,r y trivial] at H
    exact sub_left_inj.mp H.symm
  have m := exercise_5_2_22 (f := g) (fun z => D z trivial) (by
    rintro ⟨a,h⟩; exact zero_ne_one (j ((h 0).trans (h 1).symm)))
  have o := injectiveOpen isOpen_univ D j.injOn
  obtain ⟨w,⟨x,hx,b⟩,y,e⟩ := mem_closure_iff_nhds.mp (m (-g 0)) _
    ((o.preimage continuous_neg).mem_nhds (show -(-g 0) ∈ g '' univ from ⟨0,trivial,by simp⟩))
  have t : g x = -g y := by simpa [e] using b
  have v := r x hx
  rw [t,neg_sq,r y trivial] at v
  have u := i (sub_left_inj.mp v)
  subst y
  have z : g x = 0 := by linear_combination t / 2
  exact miss ⟨x,sub_eq_zero.mp (by simpa [z] using (r x trivial).symm)⟩
abbrev EntireUnivalentSurjective := @exercise_6_3_9

end Lebl.GuideToCultivatingComplexAnalysis.Chapter06
