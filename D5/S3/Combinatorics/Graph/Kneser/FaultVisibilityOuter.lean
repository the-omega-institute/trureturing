/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityOuter
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: [D5/L/SetFamilies/cicerone2026faultvisibility]
   utility: none
   digest: Exact high-fault outer visibility of the two-element Kneser graph. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Omega original.

The selected Kneser vertices form a family of pairs on the ground set. Incidence
counting bounds the number of selected pairs disjoint from any fixed selected
pair in a large family. Two disjoint selected pairs then bound the total, and
the equality analysis identifies the five-clique exception.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset

open scoped BigOperators

/-! ### Counting incidences in the complement of one selected pair. -/

section ResidualDegrees

variable {n r : ℕ} {X : Finset (Edge n)}

private abbrev disjointDegree (X : Finset (Edge n)) (e : Edge n) := (residual X e.val).card

private abbrev degree (Y : Finset (Edge n)) (v : Fin n) :=
  (Y.filter fun f => v ∈ f.val).card

private theorem incident_sum (Y : Finset (Edge n)) (S : Finset (Fin n))
    (hS : ∀ e ∈ Y, e.val ⊆ S) : (∑ v ∈ S, degree Y v) = 2 * Y.card := by
  calc
    _ = ∑ v ∈ S, ∑ e ∈ Y, (if v ∈ e.val then 1 else 0 : ℕ) := by
      simp [Finset.sum_boole]
    _ = ∑ e ∈ Y, ∑ v ∈ S, (if v ∈ e.val then 1 else 0 : ℕ) := sum_comm
    _ = ∑ _e ∈ Y, (2 : ℕ) := by
      apply sum_congr rfl
      intro e he
      rw [Finset.sum_boole]
      have hh : S.filter (fun v => v ∈ e.val) = e.val := by
        ext v
        exact mem_filter.trans ⟨And.right, fun hv => ⟨hS e he hv, hv⟩⟩
      simp [hh, e.property]
    _ = _ := by simp [Nat.mul_comm]

private theorem degree_add_residual (X : Finset (Edge n)) (T : Finset (Fin n)) (v : Fin n) :
    degree (residual X T) v + (residual X (insert v T)).card = (residual X T).card := by
  rw [← card_filter_add_card_filter_not (s := residual X T) (fun e => v ∈ e.val)]
  congr 1
  apply congrArg Finset.card
  ext f
  simp only [mem_filter, disjoint_insert_right]
  tauto

private theorem residual_min_degree {e : Edge n} (hf : TripleFeasible X 1 r) (he : e ∈ X)
    {v : Fin n} (hv : v ∉ e.val) :
    disjointDegree X e - r ≤ degree (residual X e.val) v := by
  have hT : (insert v e.val).card = 3 := by simp [card_insert_of_notMem hv, e.property]
  have hact : 1 ≤ (X.filter (fun f => f.val ⊆ insert v e.val)).card :=
    Nat.succ_le_iff.mpr (card_pos.mpr ⟨e, mem_filter.mpr ⟨he, subset_insert _ _⟩⟩)
  have hb := hf _ hT hact
  have hs := degree_add_residual X e.val v
  change (residual X (insert v e.val)).card ≤ r at hb
  change (residual X e.val).card - r ≤ _
  omega

private theorem residual_degree_sum {e : Edge n} (hf : TripleFeasible X 1 r) (he : e ∈ X) :
    (n - 2) * (disjointDegree X e - r) ≤ 2 * disjointDegree X e := by
  let S := (univ : Finset (Fin n)) \ e.val
  have hS : S.card = n - 2 := by simp [S, card_sdiff_of_subset, e.property]
  have hsub : ∀ f ∈ residual X e.val, f.val ⊆ S := by
    intro f h v hv
    exact mem_sdiff.mpr ⟨mem_univ _, fun hve =>
      Finset.disjoint_left.mp (mem_filter.mp h).2 hv hve⟩
  calc
    _ = ∑ _v ∈ S, (disjointDegree X e - r) := by simp [hS]
    _ ≤ ∑ v ∈ S, degree (residual X e.val) v := by
      apply sum_le_sum
      intro v hv
      exact residual_min_degree hf he (mem_sdiff.mp hv).2
    _ = _ := incident_sum _ _ hsub

private theorem residual_degree_bound {e : Edge n} (hn : 4 ≤ n)
    (hf : TripleFeasible X 1 r) (he : e ∈ X) :
    (n - 4) * disjointDegree X e ≤ (n - 2) * r := by
  have h := residual_degree_sum hf he
  have h₂ : n - 2 = n - 4 + 2 := by omega
  by_cases hd : r ≤ disjointDegree X e
  · simp only [Nat.mul_sub, h₂, Nat.add_mul] at h
    have hle := Nat.mul_le_mul_left (n - 4 + 2) hd
    rw [Nat.add_mul] at hle
    rw [h₂, Nat.add_mul]
    omega
  · exact (Nat.mul_le_mul_left _ (by omega : disjointDegree X e ≤ r)).trans
      (Nat.mul_le_mul_right _ (by omega))

private theorem disjoint_degree_interior {e : Edge n} (hn : 2 * r + 5 ≤ n)
    (hf : TripleFeasible X 1 r) (he : e ∈ X) : disjointDegree X e ≤ r := by
  by_contra! h
  have hd := residual_degree_bound (by omega) hf he
  have hle := Nat.mul_le_mul_left (n - 4) (by omega : r + 1 ≤ disjointDegree X e)
  have h₂ : n - 2 = n - 4 + 2 := by omega
  rw [h₂, Nat.add_mul] at hd
  rw [Nat.mul_add, Nat.mul_one] at hle
  omega

private theorem disjoint_degree_le_succ {e : Edge n} (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n)
    (hf : TripleFeasible X 1 r) (he : e ∈ X) : disjointDegree X e ≤ r + 1 := by
  by_contra! h
  have hd := residual_degree_bound (by omega) hf he
  have hle := Nat.mul_le_mul_left (n - 4) (by omega : r + 2 ≤ disjointDegree X e)
  have h₂ : n - 2 = n - 4 + 2 := by omega
  rw [h₂, Nat.add_mul, two_mul] at hd
  rw [Nat.mul_add, Nat.mul_two] at hle
  omega

private theorem feasible_of_disjoint_degree
    (hd : ∀ e ∈ X, disjointDegree X e ≤ r) : TripleFeasible X 1 r := by
  intro T _ hact
  obtain ⟨e, he⟩ := card_pos.mp (Nat.succ_le_iff.mp hact)
  obtain ⟨he, heT⟩ := mem_filter.mp he
  apply le_trans (card_le_card (t := residual X e.val) ?_) (hd e he)
  intro f hf
  obtain ⟨hf, hdis⟩ := mem_filter.mp hf
  exact mem_filter.mpr ⟨hf, hdis.mono_right heT⟩

end ResidualDegrees

/-! ### Boundary orders
Large families rule out a residual matching and the single degree-two configuration. -/

section BoundaryOrders

variable {n r : ℕ} {X : Finset (Edge n)}

private theorem residual_subset_compl {e f : Edge n}
    (hf : f ∈ residual X e.val) : f.val ⊆ (univ : Finset (Fin n)) \ e.val := by
  intro v hv
  exact mem_sdiff.mpr ⟨mem_univ _, fun hve =>
    Finset.disjoint_left.mp (mem_filter.mp hf).2 hv hve⟩

private theorem disjoint_of_unique_degrees {Y : Finset (Edge n)} {f g : Edge n}
    (hg : g ∈ Y) (hf : f ∈ Y) (hne : g ≠ f)
    (h : ∀ v ∈ f.val, degree Y v ≤ 1) : Disjoint g.val f.val := by
  apply Finset.disjoint_left.mpr
  intro v hvg hvf
  exact hne (card_le_one.mp (h v hvf) g (mem_filter.mpr ⟨hg, hvg⟩)
    f (mem_filter.mpr ⟨hf, hvf⟩))

/-- At the boundary the degree-sum excess over one incidence per vertex is at most one. -/
private theorem boundary_degrees {e : Edge n} (hn : 2 * r + 3 ≤ n)
    (hf : TripleFeasible X 1 r) (he : e ∈ X) (hd : disjointDegree X e = r + 1) :
    ∃ S : Finset (Fin n), S ⊆ (univ \ e.val) ∧ S.card + (n - 2) = 2 * (r + 1) ∧
      (∀ v ∈ S, degree (residual X e.val) v = 2) ∧
      (∀ v ∉ e.val, v ∉ S → degree (residual X e.val) v = 1) := by
  let U := (univ : Finset (Fin n)) \ e.val
  let Y := residual X e.val
  let S := U.filter (fun v => 2 ≤ degree Y v)
  have hU : U.card = n - 2 := by simp [U, card_sdiff_of_subset, e.property]
  have hmin (v) (hv : v ∈ U) : 1 ≤ degree Y v := by
    have hh := residual_min_degree hf he (mem_sdiff.mp hv).2
    change _ ≤ degree Y v at hh
    omega
  have hsum : (∑ v ∈ U, degree Y v) = 2 * (r + 1) := by
    rw [incident_sum Y U (fun _ h => residual_subset_compl h)]
    exact congrArg (2 * ·) hd
  have hlarge (v) (hv : v ∈ S) : degree Y v = 2 := by
    obtain ⟨hvU, hlo⟩ := mem_filter.mp hv
    have hs := sum_erase_add U (fun w => degree Y w) hvU
    have hle : (U.erase v).card ≤ ∑ w ∈ U.erase v, degree Y w := by
      simpa using sum_le_sum (s := U.erase v) (f := fun _ => (1 : ℕ))
        (fun w hw => hmin w (mem_erase.mp hw).2)
    rw [card_erase_of_mem hvU] at hle
    change 2 ≤ degree Y v at hlo
    omega
  have hc : U.card + S.card = ∑ v ∈ U, degree Y v := by
    calc
      _ = ∑ v ∈ U, (1 + if 2 ≤ degree Y v then 1 else 0 : ℕ) := by
        rw [sum_add_distrib, sum_boole]
        simp [S]
      _ = _ := by
        apply sum_congr rfl
        intro v hv
        split
        · rename_i h
          rw [hlarge v (mem_filter.mpr ⟨hv, h⟩)]
        · have hm := hmin v hv
          omega
  refine ⟨S, filter_subset _ _, by omega, hlarge, ?_⟩
  intro v hv hvS
  have hvU : v ∈ U := mem_sdiff.mpr ⟨mem_univ _, hv⟩
  have hr := hmin v hvU
  have hb : ¬ 2 ≤ degree Y v := fun h => hvS (mem_filter.mpr ⟨hvU, h⟩)
  change degree Y v = 1
  omega

/-- Each isolated residual edge saturates its disjointness allowance. -/
private theorem isolated_residual_forces_cross {e f : Edge n}
    (he : e ∈ X) (hf : f ∈ residual X e.val) (hd : disjointDegree X e = r + 1)
    (hdf : disjointDegree X f ≤ r + 1)
    (hi : ∀ v ∈ f.val, degree (residual X e.val) v ≤ 1) :
    ∀ w ∈ X \ residual X e.val, w ≠ e → ¬ Disjoint w.val f.val := by
  let Y := residual X e.val
  have heY : e ∉ Y := by
    intro hh
    have h := disjoint_self.mp (mem_filter.mp hh).2
    have hc := e.property
    simp [h] at hc
  let Z := insert e (Y.erase f)
  have hZ : Z ⊆ residual X f.val := by
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact mem_filter.mpr ⟨he, (mem_filter.mp hf).2.symm⟩
    · obtain ⟨hne, hwY⟩ := mem_erase.mp hw
      exact mem_filter.mpr ⟨(mem_filter.mp hwY).1, disjoint_of_unique_degrees hwY hf hne hi⟩
  have hz : Z.card = r + 1 := by
    dsimp [Z]
    rw [card_insert_of_notMem (fun hh => heY (mem_erase.mp hh).2), card_erase_of_mem hf]
    change disjointDegree X e - 1 + 1 = _
    omega
  have hEq : Z = residual X f.val := eq_of_subset_of_card_le hZ (by
    change disjointDegree X f ≤ Z.card
    omega)
  intro w hw hne hdis
  have hmem : w ∈ Z := hEq ▸ mem_filter.mpr ⟨(mem_sdiff.mp hw).1, hdis⟩
  exact (mem_sdiff.mp hw).2 (mem_erase.mp ((mem_insert.mp hmem).resolve_left hne)).2

private theorem card_pair_le (e : Edge n) {a b c : Fin n}
    (ha : a ∈ e.val) (hb : b ∈ e.val) (hc : c ∈ e.val) :
    a = b ∨ a = c ∨ b = c := by
  by_contra! h
  have ht : ({a, b, c} : Finset (Fin n)).card = 3 :=
    card_eq_three.mpr ⟨a, b, c, h.1, h.2.1, h.2.2, rfl⟩
  have hle := card_le_card (s := ({a, b, c} : Finset (Fin n))) (t := e.val)
    (insert_subset_iff.mpr ⟨ha, insert_subset_iff.mpr ⟨hb, singleton_subset_iff.mpr hc⟩⟩)
  rw [ht, e.property] at hle
  omega

private theorem intersects_iff {s t : Finset (Fin n)} :
    ¬ Disjoint s t ↔ ∃ v ∈ s, v ∈ t := by
  simp [Finset.disjoint_left]

private theorem disjoint_degree_boundary {e : Edge n} (hn : 7 ≤ n)
    (hlo : 2 * r + 3 ≤ n) (hhi : n ≤ 2 * r + 4)
    (hq : 2 * r + 4 ≤ X.card) (hf : TripleFeasible X 1 r) (he : e ∈ X) :
    disjointDegree X e ≤ r := by
  by_contra! h
  have hd : disjointDegree X e = r + 1 := by
    have hb := disjoint_degree_le_succ hn hlo hf he
    omega
  let Y := residual X e.val
  let C := X \ Y
  have hy : Y.card = r + 1 := hd
  have hC : 5 ≤ C.card := by
    have hh := card_sdiff_add_card_eq_card (filter_subset (fun f => Disjoint f.val e.val) X)
    change C.card + Y.card = X.card at hh
    omega
  have hcross : ∃ w ∈ C, w ≠ e := by
    by_contra! hh
    have hle : C.card ≤ 1 := card_le_one.mpr fun a ha b hb => (hh a ha).trans (hh b hb).symm
    omega
  obtain ⟨w, hw, hwe⟩ := hcross
  have hwne : ¬ Disjoint w.val e.val := fun hh =>
    (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨(mem_sdiff.mp hw).1, hh⟩)
  obtain ⟨S, hS, hSc, hSD, hdeg⟩ := boundary_degrees hlo hf he hd
  let I := Y.filter (fun f => Disjoint f.val S)
  have hiso {f : Edge n} (hfi : f ∈ I) :
      f ∈ Y ∧ (∀ v ∈ f.val, degree Y v ≤ 1) := by
    obtain ⟨hfY, hdis⟩ := mem_filter.mp hfi
    exact ⟨hfY, fun v hv => (hdeg v (mem_sdiff.mp (residual_subset_compl hfY hv)).2
      (fun hs => Finset.disjoint_left.mp hdis hv hs)).le⟩
  have hI : I.card ≤ 1 := by
    apply card_le_one.mpr
    intro f hfI g hgI
    by_contra hfg
    obtain ⟨hfY, hfi⟩ := hiso hfI
    obtain ⟨hgY, hgi⟩ := hiso hgI
    have hfgDis := disjoint_of_unique_degrees hgY hfY (Ne.symm hfg) hfi
    have hfw := isolated_residual_forces_cross he hfY hd
      (disjoint_degree_le_succ hn hlo hf (mem_filter.mp hfY).1) hfi w hw hwe
    have hgw := isolated_residual_forces_cross he hgY hd
      (disjoint_degree_le_succ hn hlo hf (mem_filter.mp hgY).1) hgi w hw hwe
    obtain ⟨a, ha, hae⟩ := intersects_iff.mp hwne
    obtain ⟨b, hb, hbf⟩ := intersects_iff.mp hfw
    obtain ⟨c, hc, hcg⟩ := intersects_iff.mp hgw
    rcases card_pair_le w ha hb hc with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (mem_filter.mp hfY).2 hbf hae
    · exact Finset.disjoint_left.mp (mem_filter.mp hgY).2 hcg hae
    · exact Finset.disjoint_left.mp hfgDis hcg hbf
  have hSc1 : S.card ≤ 1 := by omega
  have hJ : (Y.filter (fun f => ¬ Disjoint f.val S)).card ≤ 2 := by
    by_cases hs : S.Nonempty
    · obtain ⟨v, hv⟩ := hs
      have heq : S = {v} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hv)
        (by simpa using hSc1)).symm
      simpa [heq] using (hSD v hv).le
    · have heq := not_nonempty_iff_eq_empty.mp hs
      simp [heq]
  have hpart := card_filter_add_card_filter_not (s := Y) (fun f => Disjoint f.val S)
  change I.card + _ = Y.card at hpart
  have hr : r = 2 := by omega
  have hSpos : 0 < S.card := by
    by_contra! hh
    have hSe : S = ∅ := card_eq_zero.mp (by omega)
    simp [hSe] at hpart
    omega
  have hIpos : 0 < I.card := by omega
  obtain ⟨f, hfI⟩ := card_pos.mp hIpos
  obtain ⟨hfY, hfi⟩ := hiso hfI
  have hall := isolated_residual_forces_cross he hfY hd
    (disjoint_degree_le_succ hn hlo hf (mem_filter.mp hfY).1) hfi
  let T := (univ : Finset (Fin n)) \ (e.val ∪ f.val)
  have hT : T.card = 3 := by
    dsimp [T]
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
      card_union_of_disjoint (mem_filter.mp hfY).2.symm, e.property, f.property]
    omega
  have hact : 1 ≤ (X.filter (fun z => z.val ⊆ T)).card := by
    have hh := card_erase_of_mem hfY
    have hp : 0 < (Y.erase f).card := by omega
    obtain ⟨g, hg⟩ := card_pos.mp hp
    obtain ⟨hgf, hgY⟩ := mem_erase.mp hg
    have hdis : Disjoint g.val f.val := disjoint_of_unique_degrees hgY hfY hgf hfi
    have hsub : g.val ⊆ T := by
      intro v hv
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => (mem_union.mp h).elim
        (fun h => Finset.disjoint_left.mp (mem_filter.mp hgY).2 hv h)
        (fun h => Finset.disjoint_left.mp hdis hv h)⟩
    exact Nat.succ_le_iff.mpr (card_pos.mpr ⟨g, mem_filter.mpr ⟨(mem_filter.mp hgY).1, hsub⟩⟩)
  have hCT : C ⊆ residual X T := by
    intro z hz
    refine mem_filter.mpr ⟨(mem_sdiff.mp hz).1, Finset.disjoint_left.mpr ?_⟩
    intro v hv hvt
    apply (mem_sdiff.mp hvt).2
    by_cases hze : z = e
    · exact mem_union_left _ (hze ▸ hv)
    · have hze' : ¬ Disjoint z.val e.val := fun hh =>
        (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1, hh⟩)
      obtain ⟨a, ha, hae⟩ := intersects_iff.mp hze'
      obtain ⟨b, hb, hbf⟩ := intersects_iff.mp (hall z hz hze)
      rcases card_pair_le z hv ha hb with rfl | rfl | hab
      · exact mem_union_left _ hae
      · exact mem_union_right _ hbf
      · exact (Finset.disjoint_left.mp (mem_filter.mp hfY).2 (hab ▸ hbf) hae).elim
  have hu := hf T hT hact
  have hle := card_le_card hCT
  change (residual X T).card ≤ r at hu
  omega

private theorem disjoint_degree_of_large (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n)
    (hq : 2 * r + 4 ≤ X.card) (hf : TripleFeasible X 1 r) :
    ∀ e ∈ X, disjointDegree X e ≤ r := by
  intro e he
  by_cases hh : 2 * r + 5 ≤ n
  · exact disjoint_degree_interior hh hf he
  · exact disjoint_degree_boundary hn hvr (by omega) hq hf he

end BoundaryOrders

/-! ### Counting cross edges and residual pairs at two disjoint selected edges -/

section DisjointPairs

variable {n r : ℕ} {X : Finset (Edge n)}

private def edgeOf (a b : Fin n) (h : a ≠ b) : Edge n :=
  ⟨{a, b}, card_eq_two.mpr ⟨a, b, h, rfl⟩⟩

@[simp] private theorem edgeOf_val (a b : Fin n) (h : a ≠ b) :
    (edgeOf a b h).val = {a, b} := rfl

private theorem edge_eq_of_mem {e : Edge n} {a b : Fin n}
    (ha : a ∈ e.val) (hb : b ∈ e.val) (hne : a ≠ b) : e = edgeOf a b hne := by
  apply Subtype.ext
  symm
  exact eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩) (by
    rw [e.property, (edgeOf a b hne).property])

private theorem edge_subset_of_meets {e f g : Edge n} (hd : Disjoint e.val f.val)
    (hg₁ : ¬ Disjoint g.val e.val) (hg₂ : ¬ Disjoint g.val f.val) :
    g.val ⊆ e.val ∪ f.val := by
  obtain ⟨a, ha, hae⟩ := intersects_iff.mp hg₁
  obtain ⟨b, hb, hbf⟩ := intersects_iff.mp hg₂
  have hab : a ≠ b := fun h => Finset.disjoint_left.mp hd hae (h ▸ hbf)
  rw [edge_eq_of_mem ha hb hab]
  exact insert_subset_iff.mpr
    ⟨mem_union_left _ hae, singleton_subset_iff.mpr (mem_union_right _ hbf)⟩

/-- The edges from `a` to a set of other vertices. -/
private def fan (a : Fin n) (S : Finset (Fin n)) : Finset (Edge n) :=
  (pairs (insert a S)).filter (fun e => a ∈ e.val)

private theorem mem_fan {a : Fin n} {S : Finset (Fin n)} {e : Edge n} :
    e ∈ fan a S ↔ ∃ b ∈ S, ∃ hab : a ≠ b, e = edgeOf a b hab := by
  simp only [fan, mem_filter, mem_pairs]
  constructor
  · rintro ⟨hs, ha⟩
    have hc : (e.val.erase a).card = 1 := by rw [card_erase_of_mem ha, e.property]
    obtain ⟨b, hb⟩ := card_eq_one.mp hc
    have hm : b ∈ e.val.erase a := by simp [hb]
    obtain ⟨hne, hbe⟩ := mem_erase.mp hm
    exact ⟨b, (mem_insert.mp (hs hbe)).resolve_left hne,
      hne.symm, edge_eq_of_mem ha hbe hne.symm⟩
  · rintro ⟨b, hb, hab, rfl⟩
    simp [hb]

private theorem card_fan {a : Fin n} {S : Finset (Fin n)} (ha : a ∉ S) :
    (fan a S).card = S.card := by
  let emb : ↥S ↪ Edge n :=
    ⟨fun b => edgeOf a b (fun h => ha (h ▸ b.property)), fun b c h => by
      apply Subtype.ext
      dsimp only at h
      have hb : b.val ∈ (edgeOf a c (fun h => ha (h ▸ c.property))).val := by
        rw [← h]
        simp
      simp only [edgeOf_val, mem_insert, mem_singleton] at hb
      exact hb.resolve_left (fun hh => ha (hh ▸ b.property))⟩
  have hEq : fan a S = S.attach.map emb := by
    ext e
    simp only [mem_fan, mem_map, mem_attach, true_and, emb]
    constructor
    · rintro ⟨b, hb, _, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, fun h => ha (h ▸ b.property), rfl⟩
  simp [hEq]

private theorem intersecting_bound (hn : 4 ≤ n)
    (hi : ∀ e ∈ X, ∀ f ∈ X, ¬ Disjoint e.val f.val) : X.card ≤ n - 1 := by
  by_cases hstar : ∃ a : Fin n, ∀ e ∈ X, a ∈ e.val
  · obtain ⟨a, ha⟩ := hstar
    let S : Finset (Fin n) := univ.erase a
    have hsub : X ⊆ fan a S := by
      intro e he
      exact mem_filter.mpr ⟨mem_pairs.mpr (by simp [S]), ha e he⟩
    have hcard := card_le_card hsub
    simpa [card_fan (a := a) (S := S) (by simp [S]), S, card_erase_of_mem] using hcard
  · by_cases hsmall : X.card ≤ 1
    · omega
    · obtain ⟨e, he, f, hf, hef⟩ := one_lt_card.mp (by omega : 1 < X.card)
      obtain ⟨a, hae, haf⟩ := intersects_iff.mp (hi e he f hf)
      have exc (g : Edge n) (ha : a ∈ g.val) :
          ∃ b : Fin n, ∃ hab : a ≠ b, g = edgeOf a b hab := by
        have hcc : (g.val.erase a).card = 1 := by rw [card_erase_of_mem ha, g.property]
        obtain ⟨b, hb⟩ := card_eq_one.mp hcc
        have hbm : b ∈ g.val.erase a := by simp [hb]
        exact ⟨b,(mem_erase.mp hbm).1.symm, edge_eq_of_mem ha
          (mem_erase.mp hbm).2 (mem_erase.mp hbm).1.symm⟩
      obtain ⟨b, hab, rfl⟩ := exc e hae
      obtain ⟨c, hac, rfl⟩ := exc f haf
      have hbc : b ≠ c := by
        intro hh
        subst c
        exact hef rfl
      push Not at hstar
      obtain ⟨g, hg, hga⟩ := hstar a
      obtain ⟨x, hx, hxe⟩ := intersects_iff.mp (hi g hg _ he)
      obtain ⟨y, hy, hyf⟩ := intersects_iff.mp (hi g hg _ hf)
      have hxb : x = b := mem_singleton.mp ((mem_insert.mp hxe).resolve_left
          (fun h => hga (h ▸ hx)))
      have hyc : y = c := mem_singleton.mp ((mem_insert.mp hyf).resolve_left
          (fun h => hga (h ▸ hy)))
      subst x
      subst y
      have hgEq := edge_eq_of_mem hx hy hbc
      let T : Finset (Fin n) := {a, b, c}
      have hsub : X ⊆ pairs T := by
        intro w hw
        apply mem_pairs.mpr
        by_cases ha : a ∈ w.val
        · obtain ⟨z, hz, hzg⟩ := intersects_iff.mp (hi w hw g hg)
          have hzb : z = b ∨ z = c := by simpa [hgEq] using hzg
          have haz : a ≠ z := hzb.elim (fun h => h ▸ hab) (fun h => h ▸ hac)
          rw [edge_eq_of_mem ha hz haz]
          rcases hzb with rfl | rfl <;> simp [T, insert_subset_iff, singleton_subset_iff]
        · obtain ⟨x, hx, hxe⟩ := intersects_iff.mp (hi w hw _ he)
          obtain ⟨y, hy, hyf⟩ := intersects_iff.mp (hi w hw _ hf)
          have hxb : x = b := mem_singleton.mp ((mem_insert.mp hxe).resolve_left
              (fun h => ha (h ▸ hx)))
          have hyc : y = c := mem_singleton.mp ((mem_insert.mp hyf).resolve_left
              (fun h => ha (h ▸ hy)))
          subst x
          subst y
          rw [edge_eq_of_mem hx hy hbc]
          simp [T]
      have hT : T.card = 3 := card_eq_three.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
      have hh := card_le_card hsub
      rw [card_pairs, hT] at hh
      change X.card ≤ 3 at hh
      omega

/-- Count the edges that miss one of two disjoint edges, and the four possible crosses. -/
private theorem opposite_count {e f : Edge n} (he : e ∈ X) (hf : f ∈ X)
    (hdis : Disjoint e.val f.val)
    (hde : disjointDegree X e ≤ r) (hdf : disjointDegree X f ≤ r) :
    X.card ≤ 2 * r + 4 ∧ (X.card = 2 * r + 4 →
      pairs (e.val ∪ f.val) ⊆ X ∧ residual X (e.val ∪ f.val) = ∅ ∧
      disjointDegree X e = r ∧ disjointDegree X f = r) := by
  let A := residual X e.val
  let rightResidual := residual X f.val
  let U := e.val ∪ f.val
  let M := X \ (A ∪ rightResidual)
  let P := pairs U \ {e, f}
  have hm : M ⊆ P := by
    intro g hg
    have hX := (mem_sdiff.mp hg).1
    have hmiss := (mem_sdiff.mp hg).2
    have he' : ¬ Disjoint g.val e.val := fun h =>
      hmiss (mem_union_left _ (mem_filter.mpr ⟨hX, h⟩))
    have hf' : ¬ Disjoint g.val f.val := fun h =>
      hmiss (mem_union_right _ (mem_filter.mpr ⟨hX, h⟩))
    refine mem_sdiff.mpr ⟨mem_pairs.mpr (edge_subset_of_meets hdis he' hf'), ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨fun h => hf' (h ▸ hdis), fun h => he' (h ▸ hdis.symm)⟩
  have hU : U.card = 4 := by rw [card_union_of_disjoint hdis, e.property, f.property]
  have hef : e ≠ f := by
    intro heq
    have h0 := disjoint_self.mp (heq ▸ hdis : Disjoint f.val f.val)
    have hc := f.property
    simp [h0] at hc
  have hpair : ({e, f} : Finset (Edge n)) ⊆ pairs U := by
    simp [U, insert_subset_iff, singleton_subset_iff, subset_union_left, subset_union_right]
  have hP : P.card = 4 := by
    rw [card_sdiff_of_subset hpair, card_pairs, hU, card_eq_two.mpr ⟨e, f, hef, rfl⟩]
    decide
  have hM : M.card ≤ 4 := (card_le_card hm).trans_eq hP
  have hs := card_sdiff_add_card_eq_card (s := A ∪ rightResidual) (t := X)
    (union_subset (filter_subset _ _) (filter_subset _ _))
  change M.card + _ = _ at hs
  have hu := card_union_add_card_inter A rightResidual
  change A.card ≤ r at hde
  change rightResidual.card ≤ r at hdf
  refine ⟨by omega, fun hq => ⟨?_, ?_, ?_, ?_⟩⟩
  rotate_left 2
  · change A.card = r
    omega
  · change rightResidual.card = r
    omega
  · have hmEq : M = P := eq_of_subset_of_card_le hm (by omega)
    intro g hg
    by_cases h : g ∈ ({e, f} : Finset (Edge n))
    · rcases (show g = e ∨ g = f by simpa using h) with rfl | rfl <;> assumption
    · have hg' : g ∈ M := hmEq ▸ mem_sdiff.mpr ⟨hg, h⟩
      exact (mem_sdiff.mp hg').1
  · have hEq : residual X U = A ∩ rightResidual := by
      ext g
      simp only [A, rightResidual, U, mem_filter, mem_inter, disjoint_union_right]
      tauto
    rw [hEq, ← card_eq_zero]
    omega

end DisjointPairs

/-! ### Equality in the disjoint-pair bound forces the complete graph on five ground points. -/

section Equality

variable {n r : ℕ} {X : Finset (Edge n)}

private theorem core_unique {U : Finset (Fin n)} {w : Edge n}
    (hmeet : ¬ Disjoint w.val U) (hout : ¬ w.val ⊆ U) :
    ∃ a ∈ U, ∃ b ∉ U, ∃ hab : a ≠ b, w = edgeOf a b hab := by
  obtain ⟨a, haw, ha⟩ := intersects_iff.mp hmeet
  obtain ⟨b, hbw, hb⟩ : ∃ b ∈ w.val, b ∉ U := by
    simpa [Finset.subset_iff] using hout
  have hab : a ≠ b := fun h => hb (h ▸ ha)
  exact ⟨a, ha, b, hb, hab, edge_eq_of_mem haw hbw hab⟩

/-- A contender attaining the two-disjoint-edge bound has a four-vertex clique,
and disjointness from its six edges forces a single spoke at every clique vertex. -/
private theorem equality_k5 (hr : 2 ≤ r) (hq : X.card = 2 * r + 4)
    (hd : ∀ e ∈ X, disjointDegree X e ≤ r)
    {e f : Edge n} (he : e ∈ X) (hf : f ∈ X)
    (hef : Disjoint e.val f.val) :
    r = 3 ∧ ∃ V : Finset (Fin n), V.card = 5 ∧ X = pairs V := by
  let U := e.val ∪ f.val
  have hU : U.card = 4 := by rw [card_union_of_disjoint hef, e.property, f.property]
  obtain ⟨hclique, hres, _, _⟩ := (opposite_count he hf hef (hd e he) (hd f hf)).2 hq
  let W := X \ pairs U
  have hwX : W ⊆ X := sdiff_subset
  have hW : W.card = 2 * r - 2 := by
    rw [card_sdiff_of_subset hclique, card_pairs, hU, hq]
    change 2 * r + 4 - 6 = _
    omega
  have hwform {w : Edge n} (hw : w ∈ W) :
      ∃ a ∈ U, ∃ b ∉ U, ∃ hab : a ≠ b, w = edgeOf a b hab := by
    obtain ⟨hwX, hwout⟩ := mem_sdiff.mp hw
    apply core_unique _ (fun hs => hwout (mem_pairs.mpr hs))
    intro hdis
    have hh : w ∈ residual X U := mem_filter.mpr ⟨hwX, hdis⟩
    rw [hres] at hh
    exact notMem_empty w hh
  have hsumPair (a b : Fin n) (ha : a ∈ U) (hb : b ∈ U) (hab : a ≠ b) :
      degree W a + degree W b = r - 1 := by
    let p := edgeOf a b hab
    have hp : p.val ⊆ U := by
      change ({a, b} : Finset (Fin n)) ⊆ U
      exact insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩
    have hqcard : (U \ p.val).card = 2 := by
      rw [card_sdiff_of_subset hp, hU, p.property]
    let q : Edge n := ⟨U \ p.val, hqcard⟩
    have hpX := hclique (mem_pairs.mpr hp)
    have hqX := hclique (mem_pairs.mpr (show q.val ⊆ U from sdiff_subset))
    have hpq : Disjoint q.val p.val := sdiff_disjoint
    have hDr : disjointDegree X q = r :=
      ((opposite_count hqX hpX hpq (hd q hqX) (hd p hpX)).2 hq).2.2.1
    have hmiss : residual X q.val = insert p ((W.filter (fun w => a ∈ w.val)) ∪
        (W.filter (fun w => b ∈ w.val))) := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwX, hwd⟩ := mem_filter.mp hw
        by_cases hwU : w.val ⊆ U
        · have hsub : w.val ⊆ p.val := by
            intro v hv
            by_contra hvp
            exact Finset.disjoint_left.mp hwd hv (mem_sdiff.mpr ⟨hwU hv, hvp⟩)
          apply mem_insert.mpr
          exact Or.inl (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [w.property, p.property])))
        · have hwW : w ∈ W := mem_sdiff.mpr ⟨hwX, fun h => hwU (mem_pairs.mp h)⟩
          obtain ⟨c, hc, d, hdu, hcd, rfl⟩ := hwform hwW
          have hcp : c ∈ p.val := by
            by_contra hno
            exact Finset.disjoint_left.mp hwd (by simp) (mem_sdiff.mpr ⟨hc, hno⟩)
          rcases (show c = a ∨ c = b by simpa [p] using hcp) with rfl | rfl
          · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨hwW, by simp⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨hwW, by simp⟩))
      · intro hw
        rcases mem_insert.mp hw with rfl | hw
        · exact mem_filter.mpr ⟨hpX, hpq.symm⟩
        · have htwo : w ∈ W ∧ (a ∈ w.val ∨ b ∈ w.val) := by
            simpa only [mem_union, mem_filter, and_or_left] using hw
          obtain ⟨hwW, hwa⟩ := htwo
          obtain ⟨c, hc, d, hdu, hcd, rfl⟩ := hwform hwW
          have hcp : c ∈ p.val := by
            rcases hwa with h | h
            · have hh : a = c := (mem_insert.mp h).resolve_right
                (fun hh => hdu (mem_singleton.mp hh ▸ ha))
              simp [p, ← hh]
            · have hh : b = c := (mem_insert.mp h).resolve_right
                (fun hh => hdu (mem_singleton.mp hh ▸ hb))
              simp [p, ← hh]
          refine mem_filter.mpr ⟨hwX hwW, Finset.disjoint_left.mpr ?_⟩
          intro v hv hvq
          rcases (show v = c ∨ v = d by simpa using hv) with rfl | rfl
          · exact (mem_sdiff.mp hvq).2 hcp
          · exact hdu (mem_sdiff.mp hvq).1
    have hdis : Disjoint (W.filter (fun w => a ∈ w.val)) (W.filter (fun w => b ∈ w.val)) := by
      apply Finset.disjoint_left.mpr
      intro w hwa hwb
      have hsub : w.val ⊆ U := by
        rw [edge_eq_of_mem (mem_filter.mp hwa).2 (mem_filter.mp hwb).2 hab]
        exact hp
      exact (mem_sdiff.mp (mem_filter.mp hwa).1).2 (mem_pairs.mpr hsub)
    have hnmem : p ∉ W.filter (fun w => a ∈ w.val) ∪ W.filter (fun w => b ∈ w.val) := by
      intro hh
      have hpW := (mem_union.mp hh).elim (fun h => (mem_filter.mp h).1)
          (fun h => (mem_filter.mp h).1)
      exact (mem_sdiff.mp hpW).2 (mem_pairs.mpr hp)
    change (residual X q.val).card = r at hDr
    rw [hmiss, card_insert_of_notMem hnmem, card_union_of_disjoint hdis] at hDr
    change degree W a + degree W b + 1 = r at hDr
    omega
  have equalDegrees {a b : Fin n} (ha : a ∈ U) (hb : b ∈ U) :
      degree W a = degree W b := by
    by_cases hab : a = b
    · rw [hab]
    have hc : (U \ {a, b}).Nonempty := by
      apply card_pos.mp
      rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩),
        hU, card_eq_two.mpr ⟨a, b, hab, rfl⟩]
      decide
    obtain ⟨c, hc⟩ := hc
    obtain ⟨hc, hcab⟩ := mem_sdiff.mp hc
    simp only [mem_insert, mem_singleton, not_or] at hcab
    have h₁ := hsumPair a c ha hc (Ne.symm hcab.1)
    have h₂ := hsumPair b c hb hc (Ne.symm hcab.2)
    omega
  have hWpos : 0 < W.card := by omega
  obtain ⟨w, hw⟩ := card_pos.mp hWpos
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := hwform hw
  let w := edgeOf a b hab
  let d := degree W a
  have hdpos : 1 ≤ d := Nat.succ_le_iff.mpr (card_pos.mpr ⟨w, mem_filter.mpr ⟨hw, by simp [w]⟩⟩)
  have hrd : r = 2 * d + 1 := by
    have hc : (U.erase a).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem ha, hU]
      decide
    obtain ⟨c, hc⟩ := hc
    obtain ⟨hca, hc⟩ := mem_erase.mp hc
    have hEq := equalDegrees ha hc
    have hPair := hsumPair a c ha hc hca.symm
    change degree W a = _ at hEq
    change d + degree W c = _ at hPair
    change d = _ at hEq
    omega
  let A := W.filter (fun u => a ∈ u.val)
  let E := W.filter (fun u => b ∈ u.val)
  let M := W \ (A ∪ E)
  have hA : A.card = d := rfl
  have hE : E.card ≤ 4 := by
    have hs : E ⊆ fan b U := by
      intro g hg
      obtain ⟨hgW, hgb⟩ := mem_filter.mp hg
      obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hwform hgW
      have hby : b = y := mem_singleton.mp ((mem_insert.mp hgb).resolve_left
          (fun h => hb (h ▸ hx)))
      subst y
      apply mem_fan.mpr
      refine ⟨x, hx, hxy.symm, Subtype.ext ?_⟩
      exact pair_comm _ _
    exact (card_le_card hs).trans_eq (by rw [card_fan hb, hU])
  have hwAE : w ∈ A ∩ E := mem_inter.mpr ⟨mem_filter.mpr ⟨hw, by simp [w]⟩,
    mem_filter.mpr ⟨hw, by simp [w]⟩⟩
  have hUAE := card_union_add_card_inter A E
  have hAEpos := card_pos.mpr ⟨w, hwAE⟩
  have hpart := card_sdiff_add_card_eq_card (s := A ∪ E) (t := W)
    (union_subset (filter_subset _ _) (filter_subset _ _))
  let K := pairs (U.erase a)
  have hK : K.card = 3 := by
    rw [card_pairs, card_erase_of_mem ha, hU]
    decide
  have hKdis : K ⊆ residual X w.val := by
    intro g hg
    have hsub := mem_pairs.mp hg
    refine mem_filter.mpr ⟨hclique (mem_pairs.mpr (hsub.trans (erase_subset _ _))),
      Finset.disjoint_left.mpr ?_⟩
    intro v hv hvw
    rcases (show v = a ∨ v = b by simpa [w] using hvw) with rfl | rfl
    · exact (mem_erase.mp (hsub hv)).1 rfl
    · exact hb (mem_erase.mp (hsub hv)).2
  have hMdis : M ⊆ residual X w.val := by
    intro g hg
    obtain ⟨hgW, hg⟩ := mem_sdiff.mp hg
    refine mem_filter.mpr ⟨hwX hgW, Finset.disjoint_left.mpr ?_⟩
    intro v hv hvw
    rcases (show v = a ∨ v = b by simpa [w] using hvw) with rfl | rfl
    · exact hg (mem_union_left _ (mem_filter.mpr ⟨hgW, hv⟩))
    · exact hg (mem_union_right _ (mem_filter.mpr ⟨hgW, hv⟩))
  have hKM : Disjoint K M := by
    apply Finset.disjoint_left.mpr
    intro g hg hm
    exact (mem_sdiff.mp (mem_sdiff.mp hm).1).2
      (mem_pairs.mpr ((mem_pairs.mp hg).trans (erase_subset _ _)))
  have hle := (card_le_card (union_subset hKdis hMdis)).trans (hd w (hwX hw))
  rw [card_union_of_disjoint hKM, hK] at hle
  change M.card + _ = _ at hpart
  have hd1 : d = 1 := by omega
  have hr3 : r = 3 := by omega
  refine ⟨hr3, insert b U, by rw [card_insert_of_notMem hb, hU], ?_⟩
  have hEmpty : M = ∅ := card_eq_zero.mp (by omega)
  have hAeq : A = {w} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mp hwAE).1)
      (by rw [hA, hd1, card_singleton])).symm
  have hXsub : X ⊆ pairs (insert b U) := by
    intro g hg
    apply mem_pairs.mpr
    by_cases hgu : g.val ⊆ U
    · exact hgu.trans (subset_insert _ _)
    have hgW : g ∈ W := mem_sdiff.mpr ⟨hg, fun hh => hgu (mem_pairs.mp hh)⟩
    have hgAE : g ∈ A ∪ E := by
      by_contra h
      have hm : g ∈ M := mem_sdiff.mpr ⟨hgW, h⟩
      rw [hEmpty] at hm
      exact notMem_empty g hm
    have hgb : b ∈ g.val := by
      rcases mem_union.mp hgAE with h | h
      · rw [hAeq, mem_singleton] at h
        simp [h, w]
      · exact (mem_filter.mp h).2
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := hwform hgW
    have hby : b = y := mem_singleton.mp ((mem_insert.mp hgb).resolve_left (fun h => hb (h ▸ hx)))
    simp [← hby, hx, insert_subset_iff, singleton_subset_iff]
  apply eq_of_subset_of_card_le hXsub
  rw [card_pairs, card_insert_of_notMem hb, hU, hq, hr3]
  decide

end Equality

/-! ### Attainment by a full star, an edge joined to independent points, and a five-clique -/

section Attainment

variable {n r : ℕ} {X : Finset (Edge n)}

private theorem star_attains (hn : 1 ≤ n) (r : ℕ) :
    ∃ X : Finset (Edge n), TripleFeasible X 1 r ∧ X.card = n - 1 := by
  let a : Fin n := ⟨0, by omega⟩
  let S : Finset (Fin n) := univ.erase a
  refine ⟨fan a S, feasible_of_disjoint_degree ?_, ?_⟩
  · intro e he
    have ha := (mem_filter.mp he).2
    have hempty : residual (fan a S) e.val = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro f hf
      obtain ⟨hf, hdis⟩ := mem_filter.mp hf
      exact Finset.disjoint_left.mp hdis (mem_filter.mp hf).2 ha
    change (residual (fan a S) e.val).card ≤ r
    simp [hempty]
  · rw [card_fan (by simp [S])]
    simp [S, card_erase_of_mem]

private theorem join_attains (hn : r + 3 ≤ n) :
    ∃ X : Finset (Edge n), TripleFeasible X 1 r ∧ X.card = 2 * r + 3 := by
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hval := congrArg Fin.val h
    change 0 = 1 at hval
    omega
  let ab := edgeOf a b hab
  have hcap : r + 1 ≤ ((univ : Finset (Fin n)) \ ab.val).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, ab.property]
    omega
  obtain ⟨L, hLs, hLc⟩ := exists_subset_card_eq hcap
  have han : a ∉ L := fun h => (mem_sdiff.mp (hLs h)).2 (by simp [ab])
  have hbn : b ∉ L := fun h => (mem_sdiff.mp (hLs h)).2 (by simp [ab])
  let A := fan a L
  let C := fan b L
  let X := insert ab (A ∪ C)
  have A_a {g : Edge n} (hg : g ∈ A) : a ∈ g.val := (mem_filter.mp hg).2
  have C_b {g : Edge n} (hg : g ∈ C) : b ∈ g.val := (mem_filter.mp hg).2
  have A_not_b {g : Edge n} (hg : g ∈ A) : b ∉ g.val := by
    obtain ⟨v, hv, _, rfl⟩ := mem_fan.mp hg
    have hbv : b ≠ v := fun h => hbn (h ▸ hv)
    simp [hab.symm, hbv]
  have C_not_a {g : Edge n} (hg : g ∈ C) : a ∉ g.val := by
    obtain ⟨v, hv, _, rfl⟩ := mem_fan.mp hg
    have hav : a ≠ v := fun h => han (h ▸ hv)
    simp [hab, hav]
  have hAC : Disjoint A C := Finset.disjoint_left.mpr fun _ hA hC => A_not_b hA (C_b hC)
  have habout : ab ∉ A ∪ C := by
    rw [mem_union, not_or]
    exact ⟨fun ha => A_not_b ha (by simp [ab]), fun hc => C_not_a hc (by simp [ab])⟩
  have hcross (s : Fin n) {v : Fin n} (hs : s ∉ L) (hv : v ∈ L) {e : Edge n}
      (hve : v ∈ e.val) : ((fan s L).filter fun g => Disjoint g.val e.val).card ≤ r := by
    have hsub : (fan s L).filter (fun g => Disjoint g.val e.val) ⊆ fan s (L.erase v) := by
      intro g hg
      obtain ⟨hg, hdis⟩ := mem_filter.mp hg
      obtain ⟨w, hw, hsw, rfl⟩ := mem_fan.mp hg
      have hwv : w ≠ v := fun h =>
        Finset.disjoint_left.mp hdis (by simp [h]) hve
      exact mem_fan.mpr ⟨w, mem_erase.mpr ⟨hwv, hw⟩, hsw, rfl⟩
    have hc := card_le_card hsub
    rw [card_fan (fun h => hs (mem_erase.mp h).2), card_erase_of_mem hv, hLc] at hc
    omega
  refine ⟨X, feasible_of_disjoint_degree ?_, ?_⟩
  · intro e he
    change (residual X e.val).card ≤ r
    rcases mem_insert.mp he with rfl | he
    · have hz : residual X ab.val = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro g hg
        obtain ⟨hg, hdis⟩ := mem_filter.mp hg
        rcases mem_insert.mp hg with rfl | hg
        · exact Finset.disjoint_left.mp hdis (show a ∈ ab.val by simp [ab]) (by simp [ab])
        · rcases mem_union.mp hg with ha | hc
          · exact Finset.disjoint_left.mp hdis (A_a ha) (by simp [ab])
          · exact Finset.disjoint_left.mp hdis (C_b hc) (by simp [ab])
      simp [hz]
    · rcases mem_union.mp he with heA | heC
      · obtain ⟨v, hv, hav, rfl⟩ := mem_fan.mp heA
        have hsub : residual X (edgeOf a v hav).val ⊆
            C.filter (fun g => Disjoint g.val (edgeOf a v hav).val) := by
          intro g hg
          obtain ⟨hg, hdis⟩ := mem_filter.mp hg
          rcases mem_insert.mp hg with rfl | hg
          · exact (Finset.disjoint_left.mp hdis (show a ∈ ab.val by simp [ab]) (by simp)).elim
          · rcases mem_union.mp hg with hA | hC
            · exact (Finset.disjoint_left.mp hdis (A_a hA) (by simp)).elim
            · exact mem_filter.mpr ⟨hC, hdis⟩
        exact (card_le_card hsub).trans (hcross b hbn hv (by simp))
      · obtain ⟨v, hv, hbv, rfl⟩ := mem_fan.mp heC
        have hsub : residual X (edgeOf b v hbv).val ⊆
            A.filter (fun g => Disjoint g.val (edgeOf b v hbv).val) := by
          intro g hg
          obtain ⟨hg, hdis⟩ := mem_filter.mp hg
          rcases mem_insert.mp hg with rfl | hg
          · exact (Finset.disjoint_left.mp hdis (show b ∈ ab.val by simp [ab]) (by simp)).elim
          · rcases mem_union.mp hg with hA | hC
            · exact mem_filter.mpr ⟨hA, hdis⟩
            · exact (Finset.disjoint_left.mp hdis (C_b hC) (by simp)).elim
        exact (card_le_card hsub).trans (hcross a han hv (by simp))
  · change (insert ab (A ∪ C)).card = _
    rw [card_insert_of_notMem habout, card_union_of_disjoint hAC]
    change (fan a L).card + (fan b L).card + 1 = _
    rw [card_fan han, card_fan hbn, hLc]
    omega

private theorem k5_attains (hn : 5 ≤ n) :
    ∃ X : Finset (Edge n), TripleFeasible X 1 3 ∧ X.card = 10 := by
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show 5 ≤ (univ : Finset (Fin n)).card by simpa)
  refine ⟨pairs U, feasible_of_disjoint_degree ?_, by rw [card_pairs, hU]; decide⟩
  intro e he
  have hsub := mem_pairs.mp he
  have hh : residual (pairs U) e.val = pairs (U \ e.val) := by
    ext g
    simp only [mem_filter, mem_pairs, Finset.subset_iff, mem_sdiff, Finset.disjoint_left]
    exact ⟨fun ⟨hh, hd⟩ v hv => ⟨hh hv, hd hv⟩, fun hh =>
      ⟨fun _ hv => (hh hv).1, fun _ hv => (hh hv).2⟩⟩
  change (residual (pairs U) e.val).card ≤ 3
  rw [hh, card_pairs, card_sdiff_of_subset hsub, hU, e.property]
  decide

end Attainment

variable {n r : ℕ}

/-- The exact high-fault outer value, including its two exceptional orders. -/
def outerValue (n r : ℕ) : ℕ :=
  if (n = 9 ∨ n = 10) ∧ r = 3 then 10 else max (n - 1) (2 * r + 3)

private theorem outer_upper (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n)
    {X : Finset (Edge n)} (hX : TripleFeasible X 1 r) : X.card ≤ outerValue n r := by
  by_cases hsmall : X.card ≤ 2 * r + 3
  · unfold outerValue
    split
    · rename_i hex
      obtain ⟨_, rfl⟩ := hex
      omega
    · exact hsmall.trans (le_max_right _ _)
  have hD := disjoint_degree_of_large hn hvr (by omega) hX
  by_cases hi : ∀ e ∈ X, ∀ f ∈ X, ¬ Disjoint e.val f.val
  · have hStar := intersecting_bound (by omega) hi
    unfold outerValue
    split
    · rename_i hex
      rcases hex.1 with rfl | rfl <;> omega
    · exact hStar.trans (le_max_left _ _)
  push Not at hi
  obtain ⟨e, he, f, hf, hef⟩ := hi
  have hcount := (opposite_count he hf hef (hD e he) (hD f hf)).1
  by_cases hInterior : 2 * r + 5 ≤ n
  · have hl : X.card ≤ n - 1 := by omega
    unfold outerValue
    split
    · rename_i hex
      rcases hex.1 with rfl | rfl <;> omega
    · exact hl.trans (le_max_left _ _)
  have hEq : X.card = 2 * r + 4 := by omega
  have heq := equality_k5 (by omega) hEq hD he hf hef
  have hr := heq.1
  have hex : (n = 9 ∨ n = 10) ∧ r = 3 := ⟨by omega, hr⟩
  simp [outerValue, hex, hEq]

private theorem outer_attainment (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n) :
    ∃ X : Finset (Edge n), TripleFeasible X 1 r ∧ X.card = outerValue n r := by
  unfold outerValue
  split
  · rename_i hex
    rw [hex.2]
    exact k5_attains (by omega)
  · rcases le_total (n - 1) (2 * r + 3) with h | h
    · rw [max_eq_right h]
      exact join_attains (by omega)
    · rw [max_eq_left h]
      exact star_attains (by omega) _

private theorem outer_exact (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n) :
    IsGreatest
      {s : ℕ | ∃ X : Finset (Kneser.Vertex n 2), s = X.card ∧ TripleFeasible X 1 r}
      (outerValue n r) := by
  obtain ⟨X, hX, hc⟩ := outer_attainment hn hvr
  refine ⟨⟨X, hc.symm, hX⟩, ?_⟩
  rintro s ⟨Y, rfl, hY⟩
  exact outer_upper hn hvr hY

/-- The high-fault outer maximum in Cicerone's Problem 1, measured using shortest
paths of the original two-element Kneser graph. -/
theorem outer_source_exact {r : ℕ} (hn : 7 ≤ n) (hvr : 2 * r + 3 ≤ n) :
    IsGreatest {s : ℕ | ∃ X : Finset (Kneser.Vertex n 2),
      s = X.card ∧ OuterShortest X (commonNeighborCount n - 1 - r)} (outerValue n r) := by
  have h := (high_fault_parameters hn hvr).1
  have hSets : {s : ℕ | ∃ X : Finset (Kneser.Vertex n 2),
      s = X.card ∧ OuterShortest X (commonNeighborCount n - 1 - r)} =
      {s : ℕ | ∃ X : Finset (Kneser.Vertex n 2), s = X.card ∧ TripleFeasible X 1 r} := by
    ext s
    simp only [Set.mem_ofPred_eq, outer_shortest_bridge (by omega : 5 ≤ n) _ h]
  rw [hSets]
  exact outer_exact hn hvr

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
