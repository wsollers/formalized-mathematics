import Lebl.TastyBitsOfSeveralComplexVariables.Chapter01.Extension
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
namespace Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
open Set Function Filter Complex Metric Real
open scoped Topology

theorem p041_l46 {S : Set ℂ} (hs : IsClosed S) (hc : S.Countable) (hn : S.Nonempty) :
    ∃ a ∈ S, ∀ᶠ t in 𝓝 a, t ∈ S → t = a := by
  letI : Countable S := hc.to_subtype
  letI : Nonempty S := hn.to_subtype
  letI : LocallyCompactSpace S := hs.locallyCompactSpace
  obtain ⟨x,y,hy⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun x : S => ({x} : Set S)) (fun _ => isClosed_singleton) (by ext; simp)
  have e : y = x := mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨W,hW,h⟩ := (mem_nhds_subtype _ _ _).mp (mem_interior_iff_mem_nhds.mp hy)
  refine ⟨x,x.property,?_⟩
  filter_upwards [hW] with t ht
  exact fun hs => congrArg Subtype.val (show (⟨t,hs⟩ : S) = x from h ht)
abbrev IsolatedPointOfCountableClosedSet := @p041_l46

-- The residual singular set of the canonical limit extension is closed.
-- It cannot have an isolated point, even if the original holes accumulate.
private lemma countable_mean {r : ℝ} (hr : 0 < r) {D : Set ℂ} (ho : IsOpen D)
    (hc : (closedBall (0:ℂ) r \ D).Countable) (h0 : 0 ∈ D) (hw : sphere 0 r ⊆ D)
    {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g D)
    (hb : ∀ t ∈ ball (0:ℂ) r, ∃ M : ℝ, ∀ᶠ z in 𝓝[D] t, ‖g z‖ ≤ M) :
    circleAverage g 0 r = g 0 := by
  let G := fun x => limUnder (𝓝[D] x) g
  have eq : EqOn G g D := fun x hx => by
    haveI : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
    exact (hd.continuousOn x hx).tendsto.limUnder_eq
  let T := {x | DifferentiableAt ℂ G x}
  have sub : D ⊆ interior T := interior_maximal
    (fun _ hx => (hd.congr eq).differentiableAt (ho.mem_nhds hx)) ho
  have dense (t) (ht : t ∈ ball (0:ℂ) r) : t ∈ closure D := by
    apply _root_.mem_closure_iff.mpr
    intro W hW h
    obtain ⟨z,hz,hz',hz''⟩ := (hc.dense_compl ℂ).exists_mem_open (hW.inter isOpen_ball)
      ⟨t,h,ht⟩
    exact ⟨z,hz',Classical.byContradiction fun hn => hz ⟨ball_subset_closedBall hz'',hn⟩⟩
  have all : closedBall (0:ℂ) r ⊆ interior T := by
    by_contra h
    let S := closedBall (0:ℂ) r \ interior T
    obtain ⟨x,hx,hx'⟩ := not_subset.mp h
    obtain ⟨a,ha,ha'⟩ := p041_l46 (S := S) (isClosed_closedBall.sdiff isOpen_interior)
      (hc.mono (show S ⊆ closedBall (0:ℂ) r \ D from fun _ hz => ⟨hz.1,fun h => hz.2 (sub h)⟩)) ⟨x,hx,hx'⟩
    have ha₀ : a ∈ ball (0:ℂ) r := lt_of_le_of_ne (mem_closedBall.mp ha.1)
      (fun e => ha.2 (sub (hw e)))
    have haD : a ∉ D := fun h => ha.2 (sub h)
    obtain ⟨M,hM⟩ := hb a ha₀
    obtain ⟨B,hB,hb'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hM
    obtain ⟨W,hW,hw',haW⟩ := _root_.mem_nhds_iff.mp
      (inter_mem (isOpen_ball.mem_nhds ha₀) (inter_mem ha' hB))
    have good (z) (hz : z ∈ W \ {a}) : DifferentiableAt ℂ G z := by
      apply interior_subset (s := T)
      by_contra hn
      exact hz.2 ((hW hz.1).2.1 ⟨ball_subset_closedBall (hW hz.1).1,hn⟩)
    have bdd : BddAbove ((norm ∘ G) '' (W \ {a})) := by
      refine ⟨M,?_⟩
      rintro _ ⟨z,hz,rfl⟩
      haveI : (𝓝[D] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense z (hW hz.1).1)
      refine le_of_tendsto (((good z hz).continuousAt.norm.tendsto).mono_left (nhdsWithin_le_nhds (s := D))) ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (hw'.mem_nhds hz.1)]
        with t ht ht' using by rw [eq ht]; exact hb' ⟨(hW ht').2.2,ht⟩
    let H := update G a (limUnder (𝓝[≠] a) G)
    have hh : DifferentiableOn ℂ H W :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (hw'.mem_nhds haW)
        (fun z hz => (good z hz).differentiableWithinAt) bdd
    haveI : (𝓝[D] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense a ha₀)
    have e : G a = H a := by
      apply Tendsto.limUnder_eq
      apply ((hh.continuousOn.continuousAt (hw'.mem_nhds haW)).tendsto.mono_left
        nhdsWithin_le_nhds).congr'
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (update_of_ne (show z ≠ a from fun e => haD (e ▸ hz)) _ _).trans (eq hz)
    have hge : G = H := by
      funext z; by_cases hz : z = a
      · rwa [hz]
      · exact (update_of_ne hz _ _).symm
    rw [← hge] at hh
    exact ha.2 (interior_maximal (show W ⊆ T from fun _ h =>
      hh.differentiableAt (hw'.mem_nhds h)) hw' haW)
  have hG : DifferentiableOn ℂ G (closedBall 0 r) := fun t ht =>
    (show DifferentiableAt ℂ G t from interior_subset (s := T) (all ht)).differentiableWithinAt
  have hm : DiffContOnCl ℂ G (ball 0 |r|) := by
    rw [abs_of_pos hr]
    exact ⟨hG.mono ball_subset_closedBall,hG.continuousOn.mono closure_ball_subset_closedBall⟩
  have he : EqOn G g (sphere 0 |r|) := by rw [abs_of_pos hr]; exact eq.mono hw
  rw [← circleAverage_congr_sphere he,hm.circleAverage,eq h0]

-- D is the complement, relative to U, of the closed exceptional set.
-- A vertical fiber is parametrized by translation, with an arbitrary choice
-- of origin on the fiber. The axis need not be the last one.
theorem exercise_1_6_2 {n : ℕ} {U D : Set (Space n)} (hu : IsOpen U)
    (hs : D ⊆ U) (ho : IsOpen D) (i : Fin n)
    (hc : ∀ a : Space n, (line a (Pi.single i 1) ⁻¹' (U \ D)).Countable)
    {f : Space n → ℂ} (hf : definition_1_1_2 D f) (hb : p040_l43 U D f) :
    ∃ F, definition_1_1_2 U F ∧ EqOn F f D ∧
      ∀ G, ContinuousOn G U → EqOn G f D → EqOn G F U := by
  let v : Space n := Pi.single i 1
  let F (x) := limUnder (𝓝[D] x) f
  have eq : EqOn F f D := fun x hx => by
    haveI : NeBot (𝓝[D] x) := nhdsWithin_neBot_of_mem hx
    exact ((p015_l90 ho hf) x hx).tendsto.limUnder_eq
  have dense : U ⊆ closure D := by
    intro x hx
    apply _root_.mem_closure_iff.mpr
    intro W hW hw
    obtain ⟨t,ht,ht',ht''⟩ := ((hc x).dense_compl ℂ).exists_mem_open
      ((hW.inter hu).preimage (line_diff x v).continuous) ⟨0,by simp [line,hx,hw]⟩
    exact ⟨_,ht',Classical.byContradiction fun hn => ht ⟨ht'',hn⟩⟩
  suffices hd : DifferentiableOn ℂ F U from
    ⟨F,of_joint hu hd,eq,fun G hG he =>
      (he.trans eq.symm).of_subset_closure hG hd.continuousOn hs dense⟩
  intro a ha
  obtain ⟨s,h₀,hsub⟩ := Metric.mem_nhds_iff.mp ((hu.preimage (line_diff a v).continuous
    ).mem_nhds (show (0:ℂ) ∈ line a v ⁻¹' U by simpa [line]))
  obtain ⟨r,havoid,hr,hrs⟩ := (((hc a).image norm).dense_compl ℝ).exists_mem_open
    isOpen_Ioo (nonempty_Ioo.mpr h₀)
  have hU : MapsTo (line a v) (closedBall 0 r) U :=
    fun _ ht => hsub (closedBall_subset_ball hrs ht)
  have hD : MapsTo (line a v) (sphere 0 r) D := by
    intro t ht
    by_contra hn
    exact havoid ⟨t,⟨hU (sphere_subset_closedBall ht),hn⟩,mem_sphere_zero_iff_norm.mp ht⟩
  have tube {K : Set ℂ} {V : Set (Space n)} (hk : IsCompact K) (hV : IsOpen V)
      (h : MapsTo (line a v) K V) : ∀ᶠ y in 𝓝 a, ∀ t ∈ K, line y v t ∈ V := by
    apply hk.eventually_forall_of_forall_eventually
    intro t ht
    exact (show Continuous (fun p : Space n × ℂ => line p.1 v p.2) by
      unfold line; fun_prop).continuousAt.preimage_mem_nhds (hV.mem_nhds (h ht))
  have ht := (tube (isCompact_closedBall 0 r) hu hU).and (tube (isCompact_sphere 0 r) ho hD)
  apply DifferentiableAt.differentiableWithinAt
  refine (p041_l34 ho hf hr hD).congr_of_eventuallyEq ?_
  filter_upwards [hu.mem_nhds ha,eventually_eventually_nhds.mpr ht] with x hx hx'
  haveI : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (dense hx)
  apply Tendsto.limUnder_eq
  refine ((p041_l34 ho hf hr (fun t ht => hx'.self_of_nhds.2 t ht)).continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hx'] with y hy hy'
  let L := line y v
  have hl := line_diff y v
  change circleAverage (f ∘ L) 0 r = f y
  refine Eq.trans (countable_mean hr (ho.preimage hl.continuous)
    ((hc y).mono (show closedBall (0:ℂ) r \ (L ⁻¹' D) ⊆ line y v ⁻¹' (U \ D) from fun t h => ⟨hy'.1 t h.1,h.2⟩)) (by simpa [line])
    (fun t ht => hy'.2 t ht) ((joint ho hf).comp hl.differentiableOn (mapsTo_preimage _ _))
    ?_) (by simp [L,line])
  intro t ht
  obtain ⟨M,hM⟩ := hb _ (hy'.1 t (ball_subset_closedBall ht))
  exact ⟨M,((hl t).continuousAt.continuousWithinAt.tendsto_nhdsWithin
    (mapsTo_preimage _ _)).eventually hM⟩
abbrev RemoveCountableVerticalFibers := @exercise_1_6_2

end Lebl.TastyBitsOfSeveralComplexVariables.Chapter01
