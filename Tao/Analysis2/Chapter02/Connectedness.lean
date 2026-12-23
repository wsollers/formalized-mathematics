import Tao.Analysis2.Chapter02.Continuity

/-! §2.4. Connected spaces and connected subsets (PDF 45–47). -/

namespace Tao.Analysis2.Chapter02

noncomputable section

open Chapter01 Set
open scoped Classical

variable {X Y : Type*} {d d' : X → X → ℝ} {ρ : Y → Y → ℝ}

def definition_2_4_1_disconnected (d : X → X → ℝ) : Prop :=
  ∃ V W : Set X, OpenIn d V ∧ OpenIn d W ∧ V.Nonempty ∧ W.Nonempty ∧
    Disjoint V W ∧ V ∪ W = univ

abbrev DisconnectedIn := @definition_2_4_1_disconnected

def definition_2_4_1 (d : X → X → ℝ) : Prop := Nonempty X ∧ ¬ DisconnectedIn d
abbrev ConnectedIn := @definition_2_4_1

theorem p045_l35 (hd : MetricLaws d) :
    DisconnectedIn d ↔ ∃ V : Set X, V.Nonempty ∧ V ≠ univ ∧ OpenIn d V ∧ ClosedIn d V := by
  constructor
  · rintro ⟨V, W, hv, hw, hn, ⟨x, hx⟩, hdis, hall⟩
    have he : W = Vᶜ := by
      ext y
      refine ⟨fun hy hyv => disjoint_left.mp hdis hyv hy, fun hy => ?_⟩
      have : y ∈ V ∪ W := hall.symm ▸ mem_univ y
      exact this.resolve_left hy
    refine ⟨V, hn, fun heq => disjoint_left.mp hdis (heq.symm ▸ mem_univ x) hx, hv, ?_⟩
    rw [he, proposition_1_2_15_e hd, compl_compl] at hw
    exact hw
  · rintro ⟨V, hn, hp, ho, hc⟩
    refine ⟨V, Vᶜ, ho, ?_, hn, (show Vᶜ.Nonempty from by
      by_contra h
      exact hp (eq_univ_of_forall fun x => by_contra fun hx => h ⟨x, hx⟩)), disjoint_compl_right, union_compl_self V⟩
    rwa [proposition_1_2_15_e hd, compl_compl]

abbrev ClopenSeparation := @p045_l35

theorem p045_l38 [IsEmpty X] (d : X → X → ℝ) :
    ¬ ConnectedIn d ∧ ¬ DisconnectedIn d := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x⟩ := h.1
    exact isEmptyElim x
  · rintro ⟨_, _, _, _, ⟨x, _⟩, _⟩
    exact isEmptyElim x

abbrev EmptySpaceNeither := @p045_l38

def definition_2_4_3 (d : X → X → ℝ) (E : Set X) : Prop :=
  ConnectedIn (fun x y : E => d x y)
abbrev ConnectedSubset := @definition_2_4_3

def definition_2_4_3_disconnected (d : X → X → ℝ) (E : Set X) : Prop :=
  DisconnectedIn (fun x y : E => d x y)
abbrev DisconnectedSubset := @definition_2_4_3_disconnected

theorem remark_2_4_4 (E : Set X) (h : ∀ x ∈ E, ∀ y ∈ E, d x y = d' x y) :
    (ConnectedSubset d E ↔ ConnectedSubset d' E) ∧
    (DisconnectedSubset d E ↔ DisconnectedSubset d' E) := by
  have he : (fun x y : E => d x y) = (fun x y : E => d' x y) :=
    funext fun x => funext fun y => h _ x.property _ y.property
  unfold ConnectedSubset DisconnectedSubset definition_2_4_3 definition_2_4_3_disconnected
  rw [he]
  simp

abbrev IntrinsicConnectedness := @remark_2_4_4

theorem connectedSpaceBridge [MetricSpace X] :
    ConnectedIn (dist : X → X → ℝ) ↔ ConnectedSpace X := by
  constructor
  · rintro ⟨hn, hc⟩
    refine { isPreconnected_univ := ?_, toNonempty := hn }
    rintro V W hv hw hall ⟨x, _, hx⟩ ⟨y, _, hy⟩
    by_contra hempty
    apply hc
    refine ⟨V, W, (openBridge _).mpr hv, (openBridge _).mpr hw, ⟨x, hx⟩, ⟨y, hy⟩,
      disjoint_left.mpr ?_, eq_univ_of_univ_subset hall⟩
    exact fun z hz hzw => hempty ⟨z, mem_univ _, hz, hzw⟩
  · intro hc
    refine ⟨hc.toNonempty, ?_⟩
    rintro ⟨V, W, hv, hw, ⟨x, hx⟩, ⟨y, hy⟩, hdis, hall⟩
    obtain ⟨_, _, hz, hzw⟩ := hc.isPreconnected_univ V W
      ((openBridge _).mp hv) ((openBridge _).mp hw) hall.ge
      ⟨x, mem_univ _, hx⟩ ⟨y, mem_univ _, hy⟩
    exact disjoint_left.mp hdis hz hzw

theorem connectedBridge [MetricSpace X] (E : Set X) :
    ConnectedSubset dist E ↔ IsConnected E :=
  connectedSpaceBridge.trans isConnected_iff_connectedSpace.symm

theorem connectedTest (hd : MetricLaws d) (E : Set X) :
    ConnectedSubset d E ↔ E.Nonempty ∧
      ∀ V W : Set X, OpenIn d V → OpenIn d W → E ⊆ V ∪ W →
      (E ∩ V).Nonempty → (E ∩ W).Nonempty → (E ∩ (V ∩ W)).Nonempty := by
  letI := asMetricSpace hd
  change ConnectedSubset dist E ↔ E.Nonempty ∧
    ∀ V W : Set X, OpenIn dist V → OpenIn dist W → E ⊆ V ∪ W →
      (E ∩ V).Nonempty → (E ∩ W).Nonempty → (E ∩ (V ∩ W)).Nonempty
  simp_rw [connectedBridge, openBridge]
  rfl

theorem connectedUniv (hd : MetricLaws d) :
    ConnectedSubset d univ ↔ ConnectedIn d := by
  letI := asMetricSpace hd
  change ConnectedSubset dist univ ↔ ConnectedIn (dist : X → X → ℝ)
  rw [connectedBridge, connectedSpaceBridge]
  exact ⟨fun h => { isPreconnected_univ := h.2, toNonempty := by obtain ⟨x, _⟩ := h.1; exact ⟨x⟩ }, fun _ => isConnected_univ⟩

theorem example_2_4_2 :
    let E := Icc (1 : ℝ) 2 ∪ Icc 3 4
    RelativelyOpen RealDistance E (Icc 1 2) ∧ RelativelyOpen RealDistance E (Icc 3 4) ∧
      DisconnectedSubset RealDistance E := by
  intro E
  have hv : RelativelyOpen RealDistance E (Icc 1 2) := by
    apply (proposition_1_3_4_a example_1_1_4 E _).mpr
    refine ⟨Iio (5 / 2), (openBridge _).mpr isOpen_Iio, ?_⟩
    ext x
    simp only [E, mem_inter_iff, mem_union, mem_Icc, mem_Iio]
    constructor
    · rintro ⟨h, k⟩
      exact ⟨by linarith, .inl ⟨h,k⟩⟩
    · rintro ⟨h, h' | ⟨k, _⟩⟩
      · exact h'
      · linarith
  have hw : RelativelyOpen RealDistance E (Icc 3 4) := by
    apply (proposition_1_3_4_a example_1_1_4 E _).mpr
    refine ⟨Ioi (5 / 2), (openBridge _).mpr isOpen_Ioi, ?_⟩
    ext x
    simp only [E, mem_inter_iff, mem_union, mem_Icc, mem_Ioi]
    constructor
    · rintro ⟨h, k⟩
      exact ⟨by linarith, .inr ⟨h,k⟩⟩
    · rintro ⟨h, ⟨_, k⟩ | h'⟩
      · linarith
      · exact h'
  refine ⟨hv, hw, _, _, hv.2, hw.2, ⟨⟨1, .inl (by norm_num)⟩, by norm_num⟩,
    ⟨⟨3, .inr (by norm_num)⟩, by norm_num⟩, disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    have h : x.val ≤ 2 := hx.2
    have k : 3 ≤ x.val := hy.1
    linarith
  · exact eq_univ_of_forall fun x => x.property

abbrev SeparatedIntervals := example_2_4_2

end

end Tao.Analysis2.Chapter02
