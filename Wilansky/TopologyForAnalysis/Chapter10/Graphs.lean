import Wilansky.TopologyForAnalysis.Chapter10.Orders
import Wilansky.TopologyForAnalysis.Chapter05.GeometricTests
import Mathlib.Topology.Algebra.Module.Cardinality

noncomputable section
namespace Wilansky.TopologyForAnalysis.Chapter10
open Set Topology TopologicalSpace Cardinal
open scoped Cardinal

private abbrev Plane := ℝ × ℝ

theorem problem_10_1_114_disconnected :
    ∃ f : ℝ → ℝ, IsTotallyDisconnected (range fun x => (x,f x)) := by
  classical
  let f := fun x : ℝ => if Irrational x then (1 : ℝ) else 0
  refine ⟨f, fun S inside connected => ?_⟩
  have vertical := (connected.image Prod.snd continuous_snd.continuousOn).ordConnected
  have horizontal := (connected.image Prod.fst continuous_fst.continuousOn).ordConnected
  have impossible {a b : Plane} (left : a ∈ S) (right : b ∈ S) (before : a.1 < b.1) : False := by
    obtain ⟨r,above,below⟩ := exists_rat_btwn before
    obtain ⟨t,irrational,lower,upper⟩ := exists_irrational_btwn before
    have value {x : ℝ} (member : x ∈ Icc a.1 b.1) : f x ∈ Prod.snd '' S := by
      obtain ⟨p,hit,rfl⟩ := horizontal.out (mem_image_of_mem _ left) (mem_image_of_mem _ right) member
      obtain ⟨y,rfl⟩ := inside hit
      exact mem_image_of_mem _ hit
    have zero := value (x := r) ⟨above.le,below.le⟩
    have one := value (x := t) ⟨lower.le,upper.le⟩
    rw [show f r = 0 from if_neg (fun h => h.ne_rat r rfl)] at zero
    rw [show f t = 1 from if_pos irrational] at one
    obtain ⟨p,hit,equal⟩ := vertical.out zero one (show (1:ℝ)/2 ∈ Icc 0 1 by norm_num)
    obtain ⟨x,rfl⟩ := inside hit
    change f x = 1/2 at equal
    unfold f at equal
    split at equal <;> norm_num at equal
  intro a left b right
  obtain ⟨x,rfl⟩ := inside left
  obtain ⟨y,rfl⟩ := inside right
  rcases lt_trichotomy x y with before | same | after
  · exact (impossible left right before).elim
  · rw [same]
  · exact (impossible right left after).elim
abbrev TotallyDisconnectedRealGraph := problem_10_1_114_disconnected

private def barriers : Set (Set Plane) := {F | IsClosed F ∧ 𝔠 ≤ #(Prod.fst '' F)}

private theorem fewBarriers : #barriers ≤ 𝔠 := by
  obtain ⟨basis, generates⟩ := exists_seq_basis Plane
  let code := fun F : barriers => {n | basis n ⊆ F.valᶜ}
  have decode (F : barriers) (p : Plane) : p ∉ F.val ↔ ∃ n ∈ code F, p ∈ basis n := by
    constructor
    · intro outside
      obtain ⟨_,⟨n,rfl⟩,hit,within⟩ := generates.exists_subset_of_mem_open outside
        F.property.1.isOpen_compl
      exact ⟨n,within,hit⟩
    · rintro ⟨n,inCode,hit⟩
      exact inCode hit
  have injective : Function.Injective code := by
    intro F G same
    apply Subtype.ext
    ext p
    apply not_iff_not.mp
    rw [decode F,decode G,same]
  simpa only [mk_set,mk_nat,two_power_aleph0] using mk_le_of_injective injective

private theorem transversal :
    ∃ f : ℝ → ℝ, ∀ F ∈ barriers, ∃ x, (x,f x) ∈ F := by
  classical
  obtain ⟨order,founded,smaller⟩ := problem_10_2_202 ↥barriers
  -- Recurse in the chosen well-order, not the inclusion order on closed sets.
  have pick (F : barriers) (past : ∀ G, order.lt G F → ℝ) :
      ∃ x ∈ Prod.fst '' F.val, ∀ G (lt : order.lt G F), past G lt ≠ x := by
    let assigned := fun G : {G // order.lt G F} => past G.val G.property
    have few : #(range assigned) < 𝔠 := mk_range_le.trans_lt ((smaller F).trans_le fewBarriers)
    have missing : ¬ Prod.fst '' F.val ⊆ range assigned :=
      fun subset => few.not_ge (F.property.2.trans (mk_le_mk_of_subset subset))
    obtain ⟨x,hit,fresh⟩ := not_subset.mp missing
    exact ⟨x,hit,fun G lt same => fresh ⟨⟨G,lt⟩,same⟩⟩
  let step := fun F past => (pick F past).choose
  let label := founded.wf.fix (C := fun _ : barriers => ℝ) step
  have rule (F : barriers) : label F = step F (fun G _ => label G) := founded.wf.fix_eq step F
  have fresh {F G : barriers} (earlier : order.lt G F) : label G ≠ label F :=
    fun same => (pick F (fun H _ => label H)).choose_spec.2 G earlier (same.trans (rule F))
  have distinct : Function.Injective label := by
    intro F G same
    rcases @lt_trichotomy ↥barriers order F G with before | equal | after
    · exact (fresh before same).elim
    · exact equal
    · exact (fresh after same.symm).elim
  have witness (F : barriers) : ∃ y, (label F,y) ∈ F.val := by
    have hit : label F ∈ Prod.fst '' F.val := (rule F).symm ▸
      (pick F (fun G _ => label G)).choose_spec.1
    obtain ⟨⟨x,y⟩,member,(equal : x = label F)⟩ := hit
    exact ⟨y,equal ▸ member⟩
  choose value meets using witness
  refine ⟨Function.extend label value (fun _ => 0),fun F member => ⟨label ⟨F,member⟩,?_⟩⟩
  rw [distinct.extend_apply]
  exact meets ⟨F,member⟩

theorem problem_10_1_114_connected :
    ∃ f : ℝ → ℝ, Dense (range fun x => (x,f x)) ∧ IsConnected (range fun x => (x,f x)) := by
  obtain ⟨f,meets⟩ := transversal
  let graph := fun x => (x,f x)
  have large {U : Set ℝ} (opened : IsOpen U) (inhabited : U.Nonempty)
      {F : Set Plane} (inside : U ⊆ Prod.fst '' F) : 𝔠 ≤ #(Prod.fst '' F) :=
    (continuum_le_cardinal_of_isOpen ℝ opened inhabited).trans (mk_le_mk_of_subset inside)
  have dense : Dense (range graph) := by
    apply dense_iff_inter_open.mpr
    rintro U opened ⟨p,hit⟩
    obtain ⟨F,near,closed,inside⟩ := exists_mem_nhds_isClosed_subset (opened.mem_nhds hit)
    have largeF := large (isOpenMap_fst _ isOpen_interior)
      ⟨p.1,mem_image_of_mem _ (mem_interior_iff_mem_nhds.mpr near)⟩
      (image_mono (interior_subset (s := F)))
    obtain ⟨x,member⟩ := meets F ⟨closed,largeF⟩
    exact ⟨graph x,inside member,mem_range_self _⟩
  refine ⟨f,dense,range_nonempty graph,?_⟩
  rintro U V left right cover ⟨p,_,inU⟩ ⟨q,_,inV⟩
  by_contra apart
  have disjoint : Disjoint U V := disjoint_left.mpr fun z u v =>
    let ⟨w,both,member⟩ := dense_iff_inter_open.mp dense _ (left.inter right) ⟨z,u,v⟩
    apart ⟨w,member,both⟩
  have projects : (Set.univ : Set ℝ) ⊆ Prod.fst '' U ∪ Prod.fst '' V := by
    intro x _
    exact (cover (mem_range_self (f := graph) x)).imp
      (fun hit => ⟨graph x,hit,rfl⟩) (fun hit => ⟨graph x,hit,rfl⟩)
  have openU := isOpenMap_fst U left
  have openV := isOpenMap_fst V right
  obtain ⟨a,_,both⟩ := isPreconnected_univ _ _ openU openV projects
    ⟨p.1,trivial,p,inU,rfl⟩ ⟨q.1,trivial,q,inV,rfl⟩
  have cuts : (Prod.fst '' U ∩ Prod.fst '' V) ⊆ Prod.fst '' (U ∪ V)ᶜ := by
    rintro a ⟨⟨⟨x,y⟩,u,rfl⟩,⟨⟨z,w⟩,v,same⟩⟩
    dsimp only at same
    subst z
    let line := fun t : ℝ => (x,t)
    have continuous : Continuous line := continuous_const.prodMk continuous_id
    by_contra missing
    have covered : Set.univ ⊆ line ⁻¹' U ∪ line ⁻¹' V :=
      fun t _ => Classical.byContradiction fun outside => missing ⟨line t,outside,rfl⟩
    obtain ⟨t,_,first,second⟩ := isPreconnected_univ _ _ (left.preimage continuous)
      (right.preimage continuous) covered ⟨y,trivial,u⟩ ⟨w,trivial,v⟩
    exact disjoint_left.mp disjoint first second
  obtain ⟨x,missing⟩ := meets _ ⟨(left.union right).isClosed_compl,
    large (openU.inter openV) ⟨a,both⟩ cuts⟩
  exact missing (cover (mem_range_self (f := graph) x))
abbrev DenseConnectedRealGraph := problem_10_1_114_connected

end Wilansky.TopologyForAnalysis.Chapter10
