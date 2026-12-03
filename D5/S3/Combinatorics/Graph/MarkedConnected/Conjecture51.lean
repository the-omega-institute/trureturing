/- GID: D5/S3/Combinatorics/Graph/MarkedConnected/Conjecture51
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MarkedConnected/Conjecture51
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: The number of connected induced vertex sets containing every mark is bounded below by one plus the minimum triangular gap cost. -/

import D5.S3.Combinatorics.Graph.MarkedConnected.STNumbering
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Lattice.Nat

/-!
Admission basis: open problem resolution (preregistration #38222). The interval-complement
injection in `markedCount_of_stOrder` supplies the count used by `conjecture51`.
-/

namespace MarkedConnected

open SimpleGraph
open scoped BigOperators

variable {V : Type*} {G : SimpleGraph V} {s t : V} {r : V → ℕ}

section IntervalComplements

private theorem STOrderOn.source_min (ord : STOrderOn G s t Set.univ r) (x : V) :
    r s ≤ r x := by
  suffices ∀ n (y : V), r y = n → r s ≤ n from this _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy
    by_cases he : y = s
    · simpa [he] using hy.le
    · obtain ⟨z, _, hz, _⟩ := ord.earlier y trivial he
      rw [← hy]
      exact (ih _ (hy ▸ hz) z rfl).trans hz.le

private def remaining (r : V → ℕ) (a b : ℕ) : Set V := {v | r v < a ∨ b < r v}

private theorem remaining_connected [Fintype V] (ord : STOrderOn G s t Set.univ r)
    {a b : ℕ} (hs : r s < a) :
    (G.induce (remaining r a b)).Connected := by
  classical
  let H := G.induce (remaining r a b)
  let source : remaining r a b := ⟨s, Or.inl hs⟩
  have prefix_reach : ∀ n (v : remaining r a b), r v.val = n → r v.val < a →
      H.Reachable source v := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hxa
      by_cases he : x.val = s
      · have eq : x = source := Subtype.ext he
        exact eq ▸ .rfl
      · obtain ⟨y, _, hyx, hadj⟩ := ord.earlier x.val trivial he
        let y' : remaining r a b := ⟨y, Or.inl (hyx.trans hxa)⟩
        exact (ih (r y) (hx ▸ hyx) y' rfl (hyx.trans hxa)).trans (SimpleGraph.Adj.reachable hadj)
  let : Nonempty V := ⟨s⟩
  obtain ⟨vmax, hmax⟩ := Finite.exists_max r
  have suffix_reach : ∀ n (v : remaining r a b), r vmax - r v.val = n →
      b < r v.val → ∃ ht : b < r t, H.Reachable v ⟨t, Or.inr ht⟩ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hbx
      by_cases he : x.val = t
      · have ht : b < r t := he ▸ hbx
        have eq : x = (⟨t, Or.inr ht⟩ : remaining r a b) := Subtype.ext he
        exact ⟨ht, eq ▸ .rfl⟩
      · obtain ⟨y, _, hxy, hadj⟩ := ord.later x.val trivial he
        let y' : remaining r a b := ⟨y, Or.inr (hbx.trans hxy)⟩
        have hm := hmax y
        obtain ⟨ht, hreach⟩ := ih (r vmax - r y) (by omega) y' rfl (hbx.trans hxy)
        exact ⟨ht, (SimpleGraph.Adj.reachable (G := H) (u := x) (v := y') hadj).trans hreach⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable (G := H)).mpr
  refine ⟨source, fun x => ?_⟩
  rcases x.property with h | h
  · exact prefix_reach _ x rfl h
  · obtain ⟨ht, hreach⟩ := suffix_reach _ x rfl h
    exact (SimpleGraph.Adj.reachable (G := H) (u := source) (v := ⟨t, Or.inr ht⟩)
      ord.edge).trans hreach.symm

end IntervalComplements

/-- The number of connected induced vertex sets containing all the marks. -/
noncomputable def markedCount [Fintype V] (G : SimpleGraph V) (S : Finset V) : ℕ :=
  Nat.card {A : Finset V // S ⊆ A ∧ (G.induce (A : Set V)).Connected}

/-- The minimum triangular cost of distributing m unmarked vertices among ℓ gaps. -/
noncomputable def gapMinimum (ℓ m : ℕ) : ℕ :=
  sInf {cost : ℕ | ∃ g : Fin ℓ → ℕ, (∑ i, g i) = m ∧
    (∑ i, (g i + 1).choose 2) = cost}

/-- The marked vertex of greatest rank at or before x. -/
private theorem exists_gap_label [Fintype V] (ord : STOrderOn G s t Set.univ r)
    {S : Finset V} (hs : s ∈ S) :
    ∃ label : V → V, ∀ x, label x ∈ S ∧ r (label x) ≤ r x ∧
      ∀ z ∈ S, r z ≤ r x → r z ≤ r (label x) := by
  classical
  have h (x : V) : ∃ a, a ∈ S ∧ r a ≤ r x ∧
      ∀ z ∈ S, r z ≤ r x → r z ≤ r a := by
    obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image (S.filter fun z => r z ≤ r x) r
      ⟨s, Finset.mem_filter.mpr ⟨hs, ord.source_min x⟩⟩
    exact ⟨a, (Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2,
      fun z hz hzx => hmax z (Finset.mem_filter.mpr ⟨hz, hzx⟩)⟩
  choose label hlabel using h
  exact ⟨label, hlabel⟩

open scoped Classical in
private noncomputable def retained [Fintype V] (r : V → ℕ) : Sym2 V → Finset V :=
  Sym2.lift ⟨fun x y => Finset.univ.filter fun v =>
    r v < min (r x) (r y) ∨ max (r x) (r y) < r v,
    fun x y => by dsimp only; rw [min_comm, max_comm]⟩

private theorem mem_retained [Fintype V] {x y v : V} :
    v ∈ retained r s(x, y) ↔ r v < min (r x) (r y) ∨ max (r x) (r y) < r v := by
  simp [retained, Sym2.lift_mk]

private theorem retained_injective [Fintype V] (hr : Function.Injective r) :
    Function.Injective (retained r) := by
  have ordered (q : Sym2 V) : ∃ x y, r x ≤ r y ∧ q = s(x, y) := by
    induction q using Sym2.inductionOn with
    | _ x y =>
      rcases le_total (r x) (r y) with h | h
      · exact ⟨x, y, h, rfl⟩
      · exact ⟨y, x, h, Sym2.eq_swap⟩
  intro p q eq
  obtain ⟨x, y, hxy, rfl⟩ := ordered p
  obtain ⟨u, v, huv, rfl⟩ := ordered q
  have bounds {a b c d : V} (hab : r a ≤ r b) (hcd : r c ≤ r d)
      (he : retained r s(a, b) = retained r s(c, d)) : r c ≤ r a ∧ r b ≤ r d := by
    have ha : a ∉ retained r s(a, b) := by
      simp [mem_retained, min_eq_left hab, max_eq_right hab, hab.not_gt]
    have hb : b ∉ retained r s(a, b) := by
      simp [mem_retained, min_eq_left hab, max_eq_right hab, hab.not_gt]
    rw [he, mem_retained, min_eq_left hcd, max_eq_right hcd] at ha hb
    exact ⟨by omega, by omega⟩
  obtain ⟨hux, hyv⟩ := bounds hxy huv eq
  obtain ⟨hxu, hvy⟩ := bounds huv hxy eq.symm
  rw [hr (hux.antisymm hxu), hr (hyv.antisymm hvy)]

private theorem retained_ne_univ [Fintype V] (p : Sym2 V) : retained r p ≠ Finset.univ := by
  induction p using Sym2.inductionOn with
  | _ x y =>
    intro eq
    have hx : x ∈ retained r s(x, y) := eq.symm ▸ Finset.mem_univ x
    rw [mem_retained] at hx
    exact hx.elim (fun h => (min_le_left (r x) (r y)).not_gt h)
      (fun h => (le_max_left (r x) (r y)).not_gt h)

private theorem gapMinimum_le {S : Finset V} {m : ℕ} (g : V → ℕ)
    (hsum : (∑ a ∈ S, g a) = m) :
    gapMinimum S.card m ≤ ∑ a ∈ S, (g a + 1).choose 2 := by
  classical
  let e := S.equivFin
  have transfer (f : V → ℕ) : (∑ i : Fin S.card, f (e.symm i).val) = ∑ a ∈ S, f a := by
    calc
      (∑ i : Fin S.card, f (e.symm i).val) = ∑ a : S, f a.val :=
        Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ = ∑ a ∈ S, f a := Finset.sum_attach S f
  exact Nat.sInf_le ⟨fun i => g (e.symm i).val,
    (transfer g).trans hsum, transfer (fun a => (g a + 1).choose 2)⟩

/-- The st-order alone gives the marked connected-set count via gap intervals. -/
theorem markedCount_of_stOrder [Fintype V] (ord : STOrderOn G s t Set.univ r)
    (S : Finset V) (hs : s ∈ S) :
    1 + gapMinimum S.card (Fintype.card V - S.card) ≤ markedCount G S := by
  classical
  obtain ⟨label, hlabel⟩ := exists_gap_label ord hs
  let U := (Finset.univ : Finset V) \ S
  let gap (a : V) := U.filter fun x => label x = a
  have sum_sizes : (∑ a ∈ S, (gap a).card) = Fintype.card V - S.card := by
    calc
      (∑ a ∈ S, (gap a).card) = U.card :=
        (Finset.card_eq_sum_card_fiberwise fun x _ => (hlabel x).1).symm
      _ = Fintype.card V - S.card := by
        simp [U, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
  have gap_clear {a x y : V} (hx : x ∈ gap a) (hy : y ∈ gap a)
      (hxy : r x ≤ r y) {z : V} (hz : z ∈ S) :
      r z < r x ∨ r y < r z := by
    have ⟨hxU, hxLabel⟩ := Finset.mem_filter.mp hx
    have hyLabel := (Finset.mem_filter.mp hy).2
    have hxa : x ≠ a := by
      intro eq
      have ha := (hlabel x).1
      rw [hxLabel, ← eq] at ha
      exact (Finset.mem_sdiff.mp hxU).2 ha
    have hra : r a < r x := by
      have h := (hlabel x).2.1
      rw [hxLabel] at h
      exact lt_of_le_of_ne h fun eq => hxa (ord.inj trivial trivial eq.symm)
    by_contra! h
    have hzmax := (hlabel y).2.2 z hz h.2
    rw [hyLabel] at hzmax
    omega
  let pairs := S.biUnion fun a => (gap a).sym2
  have pairs_card : pairs.card = ∑ a ∈ S, ((gap a).card + 1).choose 2 := by
    unfold pairs
    rw [Finset.card_biUnion]
    · simp only [Finset.card_sym2]
    · intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro q hqA hqB
      induction q using Sym2.inductionOn with
      | _ x y =>
        have hxA := (Finset.mk_mem_sym2_iff.mp hqA).1
        have hxB := (Finset.mk_mem_sym2_iff.mp hqB).1
        exact hab ((Finset.mem_filter.mp hxA).2.symm.trans (Finset.mem_filter.mp hxB).2)
  have retained_spec (q : pairs) :
      S ⊆ retained r q.val ∧ (G.induce (retained r q.val : Set V)).Connected := by
    obtain ⟨a, _, hq⟩ := Finset.mem_biUnion.mp q.property
    generalize he : q.val = p at hq ⊢
    induction p using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy⟩ := Finset.mk_mem_sym2_iff.mp hq
      have keep : S ⊆ retained r s(x, y) := by
        intro z hz
        rw [mem_retained]
        rcases le_total (r x) (r y) with h | h
        · simpa only [min_eq_left h, max_eq_right h] using gap_clear hx hy h hz
        · simpa only [min_eq_right h, max_eq_left h] using gap_clear hy hx h hz
      refine ⟨keep, ?_⟩
      have hsx : r s < r x := by
        have hne : s ≠ x := fun eq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2
          (eq ▸ hs)
        exact lt_of_le_of_ne (ord.source_min x) (fun eq => hne (ord.inj trivial trivial eq))
      have hsy : r s < r y := by
        have hne : s ≠ y := fun eq => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hy).1).2
          (eq ▸ hs)
        exact lt_of_le_of_ne (ord.source_min y) (fun eq => hne (ord.inj trivial trivial eq))
      have set_eq : (retained r s(x, y) : Set V) = remaining r (min (r x) (r y)) (max (r x) (r y)) :=
        Set.ext fun _ => mem_retained
      rw [set_eq]
      exact remaining_connected ord (lt_min hsx hsy)
  let f : Option pairs → {A : Finset V // S ⊆ A ∧ (G.induce (A : Set V)).Connected}
    | none => ⟨Finset.univ, Finset.subset_univ _, by
        rw [Finset.coe_univ]
        have all_vertices : remaining r (r s + 1) (r s) = Set.univ := by
          ext v
          simp only [remaining, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
          omega
        rw [← all_vertices]
        exact remaining_connected ord (Nat.lt_succ_self _)⟩
    | some q => ⟨retained r q.val, retained_spec q⟩
  have f_inj : Function.Injective f := by
    intro a b eq
    have he := congrArg Subtype.val eq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some q => exact (retained_ne_univ q.val he.symm).elim
    | some p =>
      cases b with
      | none => exact (retained_ne_univ p.val he).elim
      | some q =>
        have hr : Function.Injective r := fun _ _ h => ord.inj trivial trivial h
        exact congrArg some (Subtype.ext (retained_injective hr he))
  calc
    1 + gapMinimum S.card (Fintype.card V - S.card) ≤ 1 + pairs.card := by
      rw [pairs_card]
      exact Nat.add_le_add_left (gapMinimum_le (fun a => (gap a).card) sum_sizes) _
    _ = Nat.card (Option pairs) := by simp [Nat.card_eq_fintype_card, Nat.add_comm]
    _ ≤ markedCount G S := Nat.card_le_card_of_injective f f_inj

/-- Alghafri–Dossou-Olory, arXiv:2612.00029v1, §8.3, Conjecture 51. -/
theorem conjecture51 [Fintype V] (G : SimpleGraph V) (S : Finset V)
    (horder : 3 ≤ Fintype.card V) (hG : G.Connected)
    (hdel : ∀ z : V, (G.induce ({z}ᶜ : Set V)).Connected) (hS : S.Nonempty) :
    1 + gapMinimum S.card (Fintype.card V - S.card) ≤ markedCount G S := by
  obtain ⟨s, hs⟩ := hS
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨t, hadj⟩ := (SimpleGraph.mem_support (G := G)).mp
    (show s ∈ G.support by rw [hG.preconnected.support_eq_univ]; trivial)
  obtain ⟨r, ord⟩ := exists_stOrder hadj (fun z => (hdel z).preconnected)
  exact markedCount_of_stOrder ord S hs

end MarkedConnected
