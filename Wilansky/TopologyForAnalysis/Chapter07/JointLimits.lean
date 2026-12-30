import Wilansky.TopologyForAnalysis.Chapter08.BetaSubsets
import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Wilansky.TopologyForAnalysis.Chapter14.Sequences

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter07.JointLimits
open Set Filter Topology Function Cardinal Chapter08 Chapter14
open scoped Cardinal
universe u

abbrev B := Beta ℕ

-- Thin a column either to a constant or to terms in pairwise disjoint opens.
private def Ready (u : ℕ → B) := (∃ x, ∀ n, u n = x) ∨ SeparatedTerms u

private theorem thin (u : ℕ → B) : ∃ s : ℕ → ℕ, StrictMono s ∧ Ready (u ∘ s) := by
  classical
  obtain ⟨x,_,cluster⟩ := isCompact_univ.isCountablyCompact.seq_clusterPt u
    (.of_forall fun _ => mem_univ _)
  by_cases repeats : ∃ᶠ n in atTop, u n = x
  · obtain ⟨s,grows,same⟩ := Nat.exists_strictMono_subsequence (P := fun n => u n = x)
      fun k => by
        obtain ⟨n,hit,after⟩ := (repeats.and_eventually (eventually_gt_atTop k)).exists
        exact ⟨n,after,hit⟩
    exact ⟨s,grows,.inl ⟨x,same⟩⟩
  let good := fun p : ℕ × Set B => IsOpen p.2 ∧ u p.1 ∈ p.2 ∧ x ∉ closure p.2
  obtain ⟨p,chosen,ordered⟩ := exists_seq_of_forall_finset_exists good
    (fun a b => a.1 < b.1 ∧ Disjoint a.2 b.2) (by
      intro past previous
      let V := ⋂ a ∈ past, (closure a.2)ᶜ
      have opened : IsOpen V := isOpen_biInter_finset fun _ _ => isClosed_closure.isOpen_compl
      have near : V ∈ 𝓝 x := opened.mem_nhds (mem_iInter₂.mpr fun a h => (previous a h).2.2)
      obtain ⟨n,hit,miss,late⟩ := ((mapClusterPt_iff_frequently.mp cluster _ near).and_eventually
        ((not_frequently.mp repeats).and (eventually_gt_atTop (past.sup Prod.fst)))).exists
      obtain ⟨U,W,left,right,inside,center,apart⟩ := t2_separation miss
      refine ⟨(n,U ∩ V),⟨left.inter opened,⟨inside,hit⟩,?_⟩,fun a h =>
        ⟨lt_of_le_of_lt (Finset.le_sup (f := Prod.fst) h) late,disjoint_left.mpr ?_⟩⟩
      · intro adherent
        obtain ⟨_,w,v⟩ := mem_closure_iff.mp adherent _ right center
        exact disjoint_left.mp apart v.1 w
      · intro y old new
        exact mem_iInter₂.mp new.2 a h (subset_closure old))
  refine ⟨fun n => (p n).1,fun _ _ h => (ordered _ _ h).1,.inr
    ⟨fun n => (p n).2,fun n => (chosen n).1,fun n => (chosen n).2.1,?_⟩⟩
  intro m n different
  exact (lt_or_gt_of_ne different).elim (fun h => (ordered m n h).2)
    (fun h => (ordered n m h).2.symm)

private theorem thinTogether {J : Type*} (u : J → ℕ → B) (s : Finset J) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ ∀ j ∈ s, Ready (u j ∘ a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert j s _ ih =>
    obtain ⟨a,grows,earlier⟩ := ih
    obtain ⟨b,later,current⟩ := thin (u j ∘ a)
    refine ⟨a ∘ b,grows.comp later,fun i h => ?_⟩
    rcases Finset.mem_insert.mp h with rfl | old
    · exact current
    rcases earlier i old with ⟨x,same⟩ | ⟨U,opened,hit,apart⟩
    · exact .inl ⟨x,fun n => same (b n)⟩
    exact .inr ⟨U ∘ b,fun n => opened _,fun n => hit _,
      fun _ _ different => apart (later.injective.ne different)⟩

private def liftColumn (u : ℕ → B) : C(B,B) :=
  extendCompact (⟨u,continuous_of_discreteTopology⟩ : C(ℕ,B))

private theorem agrees (u : ℕ → B) (n : ℕ) : liftColumn u (eta n) = u n :=
  extendCompact_eta (⟨u,continuous_of_discreteTopology⟩ : C(ℕ,B)) n

-- Disjoint unions of the separating opens still have disjoint closures in βℕ.
private theorem distinctLimits {u : ℕ → B} (separated : SeparatedTerms u) :
    Injective (liftColumn u) := by
  obtain ⟨W,opened,hit,apart⟩ := separated
  let layer := fun U : Set B => ⋃ n : ℕ, ⋃ (_ : eta n ∈ U), W n
  have reaches {z : B} {U : Set B} (openU : IsOpen U) (member : z ∈ U) :
      liftColumn u z ∈ closure (layer U) := by
    apply mem_closure_iff.mpr
    intro V openV inside
    obtain ⟨_,⟨a,b⟩,n,rfl⟩ := mem_closure_iff.mp (etaDense z) _
      (openU.inter (openV.preimage (liftColumn u).continuous)) ⟨member,inside⟩
    exact ⟨liftColumn u (eta n),b,mem_iUnion₂.mpr ⟨n,a,by rw [agrees]; exact hit n⟩⟩
  intro z w same
  by_contra different
  obtain ⟨U,V,left,right,first,second,disjoint⟩ := t2_separation different
  have layers : Disjoint (layer U) (layer V) := by
    apply disjoint_left.mpr
    intro p a b
    obtain ⟨n,inside,inW⟩ := mem_iUnion₂.mp a
    obtain ⟨m,other,inW'⟩ := mem_iUnion₂.mp b
    exact disjoint_left.mp (apart (show n ≠ m by
      rintro rfl; exact disjoint_left.mp disjoint inside other)) inW inW'
  have openLayer (A : Set B) : IsOpen (layer A) :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => opened n
  exact disjoint_left.mp (theorem_14_1_1.mp (example_14_1_1 (X := ℕ)).1 _ _
    (openLayer U) (openLayer V) layers) (reaches left first) (same.symm ▸ reaches right second)

private abbrev Request := ℕ × Finset (ℕ → B)

private theorem large : ℵ₀ < #B := by
  rw [problem_8_3_108]
  exact aleph0_lt_continuum.trans (Cardinal.cantor _)

private theorem requestBound : #Request ≤ #B := by
  haveI : Infinite B := aleph0_le_mk_iff.mp large.le
  haveI : Infinite (ℕ → B) := Infinite.of_injective (fun (b : B) (_ : ℕ) => b)
    (fun _ _ h => congrFun h 0)
  have same : #(ℕ → B) = #B := by
    rw [← power_def,mk_nat,problem_8_3_108,← Cardinal.power_mul,continuum_mul_aleph0]
  change #(ℕ × Finset (ℕ → B)) ≤ #B
  simp only [mk_prod,lift_id,mk_nat,mk_finset_of_infinite,same]
  exact Cardinal.mul_le_of_le large.le large.le le_rfl

private def block (d : Request) (z : B) : Set B :=
  (fun u => liftColumn u z) '' {u | u ∈ d.2 ∧ Injective (liftColumn u)}

private theorem fresh (d : Request) (S : Set B) (small : #S < #B) :
    ∃ z : B, z ∉ range eta ∧ Disjoint (block d z) S := by
  haveI : Nonempty B := ⟨eta 0⟩
  let bad : ↥d.2 × ↥S → B := fun p => invFun (liftColumn p.1.val) p.2.val
  have few : #(range bad) < #B := by
    apply mk_range_le.trans_lt
    simp only [mk_prod,lift_id]
    exact Cardinal.mul_lt_of_lt large.le (mk_le_aleph0.trans_lt large) small
  have bound : #(range (eta (X := ℕ)) ∪ range bad) < #B :=
    mk_union_le _ _ |>.trans_lt (Cardinal.add_lt_of_lt large.le
      (mk_range_le.trans_lt (by rw [mk_nat]; exact large)) few)
  obtain ⟨z,_,outside⟩ := not_subset.mp (show ¬ (univ : Set B) ⊆ range eta ∪ range bad from
    fun covers => bound.not_ge (mk_univ.symm.le.trans (mk_le_mk_of_subset covers)))
  refine ⟨z,fun hit => outside (.inl hit),disjoint_left.mpr ?_⟩
  rintro _ ⟨u,⟨member,unique⟩,rfl⟩ old
  exact outside (.inr ⟨(⟨u,member⟩,⟨_,old⟩),leftInverse_invFun unique z⟩)

-- A request is a colour and finitely many columns. Only new values of
-- injective extensions need painting; a constant column keeps its old value.
private theorem paint :
    ∃ c : B → ℕ, ∀ d : Request, ∃ z : B, z ∉ range eta ∧ ∀ y ∈ block d z, c y = d.1 := by
  classical
  obtain ⟨order,founded,small⟩ := Chapter10.problem_10_2_202 Request
  letI : LT Request := order.toLT
  letI : WellFoundedLT Request := founded
  let past (d : Request) (p : ∀ e : Request, e < d → B) : Set B :=
    ⋃ e : Iio d, block e.val (p e.val e.property)
  have step (d : Request) (p : ∀ e : Request, e < d → B) :
      ∃ z : B, z ∉ range eta ∧ Disjoint (block d z) (past d p) := by
    apply fresh
    refine (mk_iUnion_le (fun e : Iio d => block e.val (p e.val e.property))).trans_lt
      (Cardinal.mul_lt_of_lt large.le
      ((small d).trans_le requestBound) (lt_of_le_of_lt (ciSup_le' ?_) large))
    intro e
    apply le_aleph0_iff_set_countable.mpr
    unfold block
    apply Set.Countable.image
    exact e.val.2.countable_toSet.mono fun _ h => h.1
  let pick := fun d p => (step d p).choose
  let point : Request → B := WellFoundedLT.fix (motive := fun _ => B) pick
  have chosen (d : Request) : point d ∉ range eta ∧
      Disjoint (block d (point d)) (past d (fun e _ => point e)) := by
    have eq : point d = pick d (fun e _ => point e) :=
      WellFoundedLT.fix_eq (motive := fun _ => B) pick d
    rw [eq]
    exact (step d (fun e _ => point e)).choose_spec
  have exclusive {d e : Request} (earlier : d < e) :
      Disjoint (block d (point d)) (block e (point e)) :=
    (chosen e).2.symm.mono_left (subset_iUnion (fun i : Iio e => block i.val (point i.val))
      ⟨d,earlier⟩)
  have assign (y : B) : ∃ k : ℕ, ∀ d : Request, y ∈ block d (point d) → k = d.1 := by
    by_cases used : ∃ e : Request, y ∈ block e (point e)
    · obtain ⟨e,member⟩ := used
      refine ⟨e.1,fun d hit => ?_⟩
      rcases lt_trichotomy d e with before | rfl | after
      · exact (disjoint_left.mp (exclusive before) hit member).elim
      · rfl
      · exact (disjoint_left.mp (exclusive after) member hit).elim
    exact ⟨0,fun d hit => (used ⟨d,hit⟩).elim⟩
  choose c colours using assign
  exact ⟨c,fun d => ⟨point d,(chosen d).1,fun y hit => colours y d hit⟩⟩

def Joint (c : B → ℕ) :=
  ∀ (k : ℕ) (J : Type u) [Fintype J] (u : ℕ → J → B),
    ∃ (F : Filter ℕ) (v : J → B), F.NeBot ∧ F ≤ atTop ∧ Tendsto u F (𝓝 v) ∧
      ∀ j, (∀ᶠ n in F, u n j = v j) ∨ c (v j) = k

theorem colouring : ∃ c : B → ℕ, Joint.{u} c := by
  classical
  obtain ⟨c,painted⟩ := paint
  refine ⟨c,?_⟩
  intro k J _ u
  obtain ⟨a,grows,ready⟩ := thinTogether (fun j n => u n j) Finset.univ
  let column := fun j n => u (a n) j
  obtain ⟨z,outside,colour⟩ := painted (k,Finset.univ.image column)
  let G := comap (eta (X := ℕ)) (𝓝 z)
  have dense : IsDenseInducing (eta (X := ℕ)) := ⟨etaEmbedding.isInducing,etaDense⟩
  haveI : G.NeBot := dense.comap_nhds_neBot z
  have late : G ≤ atTop := by
    apply tendsto_id'.mp
    apply tendsto_atTop.mpr
    intro n
    have away : z ∉ eta '' Iio n := fun ⟨m,_,h⟩ => outside ⟨m,h⟩
    have near := ((finite_lt_nat n).image eta).isClosed.isOpen_compl.mem_nhds away
    have limit : Tendsto eta G (𝓝 z) := tendsto_comap
    exact (limit.eventually (eventually_mem_set.mpr near)).mono fun m miss =>
      le_of_not_gt fun h => miss (mem_image_of_mem eta h)
  let v := fun j => liftColumn (column j) z
  have converges (j : J) : Tendsto (column j) G (𝓝 (v j)) :=
    (((liftColumn (column j)).continuous.tendsto z).comp
      (show Tendsto eta G (𝓝 z) from tendsto_comap)).congr (agrees (column j))
  refine ⟨map a G,v,inferInstance,grows.tendsto_atTop.mono_left late,
    tendsto_map'_iff.mpr (tendsto_pi_nhds.mpr converges),fun j => ?_⟩
  rcases ready j (Finset.mem_univ _) with ⟨x,same⟩ | separated
  · have equal : v j = x := tendsto_nhds_unique (converges j)
      (tendsto_const_nhds.congr fun n => (same n).symm)
    exact .inl (eventually_map.mpr (.of_forall fun n => (same n).trans equal.symm))
  exact .inr (colour _ ⟨column j,⟨Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩,
    distinctLimits separated⟩,rfl⟩)

end Wilansky.TopologyForAnalysis.Chapter07.JointLimits
