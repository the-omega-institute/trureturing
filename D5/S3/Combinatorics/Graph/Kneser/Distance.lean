/- GID: D5/S3/Combinatorics/Graph/Kneser/Distance
   generality: G
   mirror-B: none(waiver:covered-by-kneser-tameness-blueprint)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Distances and opposite neighborhood classes in Kneser graphs. -/

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod

/-! Graph-side formulas for the Kneser graphs in Question 9.1 of Mijailovic–Petrache. -/

namespace D5.S3.Combinatorics.Graph.Kneser

open Finset

abbrev Vertex (n k : ℕ) := {A : Finset (Fin n) // A.card = k}

variable {n k : ℕ}

def graph (hk : 0 < k) : SimpleGraph (Vertex n k) where
  Adj A B := Disjoint A.val B.val
  symm := ⟨fun _ _ h => Disjoint.symm h⟩
  loopless := ⟨fun A h => by
    have he : A.val = ∅ := disjoint_self.mp h
    have hc := A.property
    simp [he] at hc
    omega⟩

def width (n k : ℕ) : ℕ := n - 2 * k

def overlap (A B : Vertex n k) : ℕ := (A.val ∩ B.val).card

private def replacements (A B : Vertex n k) : ℕ := (A.val \ B.val).card

private def distanceFormula (k r s : ℕ) : ℕ :=
  min (2 * ((k - s) ⌈/⌉ r)) (2 * (s ⌈/⌉ r) + 1)

private theorem replacements_comm (A B : Vertex n k) :
    replacements A B = replacements B A :=
  Finset.card_sdiff_eq_card_sdiff_iff.mpr (A.property.trans B.property.symm)

private theorem replacements_eq (A B : Vertex n k) :
    replacements A B = k - overlap A B := by
  rw [replacements, Finset.card_sdiff, A.property, overlap, inter_comm]

private theorem replacements_triangle (A B C : Vertex n k) :
    replacements A C ≤ replacements A B + replacements B C := by
  unfold replacements
  calc
    _ ≤ ((A.val \ B.val) ∪ (B.val \ C.val)).card := card_le_card (by
      intro x hx
      simp only [mem_sdiff, mem_union] at *
      by_cases h : x ∈ B.val
      · exact Or.inr ⟨h, hx.2⟩
      · exact Or.inl ⟨hx.1, h⟩)
    _ ≤ _ := card_union_le ..

private theorem card_complement (S : Finset (Fin n)) :
    (univ \ S).card = n - S.card := by simp [card_sdiff_of_subset]

def outside (A B : Vertex n k) : Finset (Fin n) := univ \ (A.val ∪ B.val)

theorem outside_comm (A B : Vertex n k) : outside A B = outside B A := by
  simp [outside, union_comm]

theorem card_outside (A B : Vertex n k) (hn : 2 * k ≤ n) :
    (outside A B).card = overlap A B + width n k := by
  have hc := card_union_add_card_inter A.val B.val
  rw [A.property, B.property, ← overlap] at hc
  rw [outside, card_complement, width]
  omega

private theorem exists_common_neighbor_iff (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) :
    (∃ C, (graph hk).Adj A C ∧ (graph hk).Adj C B) ↔
      replacements A B ≤ width n k := by
  have hcard := card_outside A B hn
  have hrep := card_sdiff_add_card_inter A.val B.val
  change replacements A B + overlap A B = A.val.card at hrep
  rw [A.property] at hrep
  constructor
  · rintro ⟨C, hAC, hCB⟩
    have hsub : C.val ⊆ outside A B := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun hu => (mem_union.mp hu).elim
        (fun ha => (Finset.disjoint_left.mp hAC) ha hx)
        (fun hb => (Finset.disjoint_left.mp hCB) hx hb)⟩
    have hc := card_le_card hsub
    rw [C.property, hcard] at hc
    omega
  · intro h
    obtain ⟨C, hC, hCk⟩ := exists_subset_card_eq
      (s := outside A B) (n := k) (by omega)
    refine ⟨⟨C, hCk⟩, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun x ha hc =>
        (mem_sdiff.mp (hC hc)).2 (mem_union_left _ ha)
    · exact Finset.disjoint_left.mpr fun x hc hb =>
        (mem_sdiff.mp (hC hc)).2 (mem_union_right _ hb)

/-- Exchange exactly `q` of the elements on which the endpoints differ. -/
private theorem exists_replacement_step (A B : Vertex n k) {q : ℕ}
    (hq : q ≤ replacements A B) :
    ∃ C : Vertex n k, replacements A C = q ∧
      replacements C B = replacements A B - q := by
  obtain ⟨E, hE, hEq⟩ := exists_subset_card_eq hq
  obtain ⟨F, hF, hFq⟩ := exists_subset_card_eq
    ((replacements_comm A B).symm ▸ hq)
  have hEA : E ⊆ A.val := hE.trans sdiff_subset
  have hdisj : Disjoint (A.val \ E) F :=
    Finset.disjoint_left.mpr fun x hx hf => (mem_sdiff.mp (hF hf)).2 (mem_sdiff.mp hx).1
  let C : Vertex n k := ⟨(A.val \ E) ∪ F, by
    rw [card_union_of_disjoint hdisj, card_sdiff_of_subset hEA, A.property, hEq, hFq]
    have hqk := card_le_card hEA
    rw [A.property, hEq] at hqk
    omega⟩
  have hAC : A.val \ C.val = E := by
    change A.val \ ((A.val \ E) ∪ F) = E
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨ha, hn⟩
      by_contra he
      exact hn (Or.inl ⟨ha, he⟩)
    · intro he
      exact ⟨hEA he, fun h => h.elim (fun h => h.2 he)
        (fun hf => (mem_sdiff.mp (hF hf)).2 (hEA he))⟩
  have hCB : C.val \ B.val = (A.val \ B.val) \ E := by
    change ((A.val \ E) ∪ F) \ B.val = (A.val \ B.val) \ E
    ext x
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨ha | hf, hb⟩
      · exact ⟨⟨ha.1, hb⟩, ha.2⟩
      · exact (hb (mem_sdiff.mp (hF hf)).1).elim
    · exact fun ⟨⟨ha, hb⟩, he⟩ => ⟨Or.inl ⟨ha, he⟩, hb⟩
  exact ⟨C, by rw [replacements, hAC, hEq],
    by
      rw [replacements, hCB, card_sdiff_of_subset hE, hEq]
      rfl⟩

/-- A walk of length exactly `2*m` exists precisely when `m` batches suffice. -/
private theorem exists_even_walk_iff (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) (m : ℕ) :
    (∃ p : (graph hk).Walk A B, p.length = 2 * m) ↔
      replacements A B ≤ (width n k) * m := by
  induction m generalizing A with
  | zero =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp [replacements]
      | cons h p => simp at hp
    · intro h
      have hz : (A.val \ B.val).card = 0 := by simpa [replacements] using h
      have hsub : A.val ⊆ B.val := by simpa using card_eq_zero.mp hz
      have hab := Subtype.ext (eq_of_subset_of_card_le hsub (by rw [A.property, B.property]))
      subst B
      exact ⟨.nil, by simp⟩
  | succ m ih =>
    constructor
    · rintro ⟨p, hp⟩
      cases p with
      | nil => simp at hp
      | cons hAX p =>
        cases p with
        | nil =>
          simp at hp
          omega
        | @cons _ C _ hXC p =>
          have hlen : p.length = 2 * m := by
            simp only [SimpleGraph.Walk.length_cons] at hp
            omega
          have hac := (exists_common_neighbor_iff hk hn A _).mp ⟨_, hAX, hXC⟩
          have hcb := (ih _).mp ⟨p, hlen⟩
          have ht := replacements_triangle A C B
          rw [Nat.mul_succ]
          omega
    · intro h
      let q := min (width n k) (replacements A B)
      obtain ⟨C, hAC, hCB⟩ := exists_replacement_step A B
        (q := q) (min_le_right _ _)
      obtain ⟨X, hAX, hXC⟩ := (exists_common_neighbor_iff hk hn A C).mpr
        (hAC.trans_le (min_le_left _ _))
      obtain ⟨p, hp⟩ := (ih C).mpr (by
        rw [Nat.mul_succ] at h
        dsimp [q] at hCB
        omega)
      exact ⟨.cons hAX (.cons hXC p), by simp only [SimpleGraph.Walk.length_cons]; omega⟩

/-- Prescribing the intersection with a fixed subset imposes exactly two capacity bounds. -/
theorem exists_subset_card_inter_iff {α : Type*} [DecidableEq α]
    {S T : Finset α} (hTS : T ⊆ S) (b t : ℕ) :
    (∃ U ⊆ S, U.card = b ∧ (T ∩ U).card = t) ↔
      t ≤ T.card ∧ t ≤ b ∧ b ≤ (S \ T).card + t := by
  constructor
  · rintro ⟨U, hUS, hU, ht⟩
    have hT := card_le_card (inter_subset_left (s₁ := T) (s₂ := U))
    have hU' := card_le_card (inter_subset_right (s₁ := T) (s₂ := U))
    have hdiff := card_le_card (s := U \ T) (t := S \ T) (by
      intro x hx
      exact mem_sdiff.mpr ⟨hUS (mem_sdiff.mp hx).1, (mem_sdiff.mp hx).2⟩)
    have hc := card_sdiff_add_card_inter U T
    rw [inter_comm U T, ht, hU] at hc
    omega
  · rintro ⟨htT, htb, hb⟩
    obtain ⟨P, hPT, hP⟩ := exists_subset_card_eq htT
    obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := S \ T) (n := b - t) (by omega)
    have hd : Disjoint P Q := Finset.disjoint_left.mpr fun _ hp hq =>
      (mem_sdiff.mp (hQ hq)).2 (hPT hp)
    refine ⟨P ∪ Q, union_subset (hPT.trans hTS) (hQ.trans sdiff_subset), ?_, ?_⟩
    · rw [card_union_of_disjoint hd, hP, hQc]
      omega
    · have he : T ∩ (P ∪ Q) = P := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨ht, hpq⟩ => hpq.elim id
          (fun hq => ((mem_sdiff.mp (hQ hq)).2 ht).elim), fun hp => ⟨hPT hp, Or.inl hp⟩⟩
      rw [he, hP]

private theorem overlap_le_replacements_of_adj (hk : 0 < k)
    {A X : Vertex n k} (hAX : (graph hk).Adj A X) (B : Vertex n k) :
    overlap A B ≤ replacements X B := by
  have hsub : A.val ∩ B.val ⊆ B.val \ X.val := by
    intro x hx
    obtain ⟨ha, hb⟩ := mem_inter.mp hx
    exact mem_sdiff.mpr ⟨hb, fun h => (Finset.disjoint_left.mp hAX) ha h⟩
  exact (card_le_card hsub).trans_eq (replacements_comm B X)

private theorem exists_neighbor_replacements_eq_overlap (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) :
    ∃ X, (graph hk).Adj A X ∧ replacements X B = overlap A B := by
  let S : Finset (Fin n) := univ \ A.val
  let T := B.val \ A.val
  have hTS : T ⊆ S := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  have hT : T.card = k - overlap A B := by
    change replacements B A = _
    rw [replacements_comm, replacements_eq]
  have hS : S.card = n - k := by simp [S, card_complement, A.property]
  have hcomp := card_sdiff_add_card_eq_card hTS
  obtain ⟨X, hXS, hXk, hX⟩ :=
    (exists_subset_card_inter_iff hTS k T.card).mpr ⟨le_rfl, by omega, by omega⟩
  have hAX : Disjoint A.val X :=
    Finset.disjoint_left.mpr fun _ ha hx => (mem_sdiff.mp (hXS hx)).2 ha
  have he : T ∩ X = X ∩ B.val := by
    ext x
    simp only [T, mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨hb, _⟩, hx⟩ => ⟨hx, hb⟩,
      fun ⟨hx, hb⟩ => ⟨⟨hb, (mem_sdiff.mp (hXS hx)).2⟩, hx⟩⟩
  rw [he] at hX
  refine ⟨⟨X, hXk⟩, hAX, ?_⟩
  have hs : overlap A B ≤ k :=
    (card_le_card inter_subset_left).trans_eq A.property
  rw [replacements_eq, overlap, Subtype.coe_mk, hX, hT, Nat.sub_sub_self hs]

/-- A walk of length exactly `2*m+1` exists precisely when the overlap fits in `m` batches. -/
private theorem exists_odd_walk_iff (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) (m : ℕ) :
    (∃ p : (graph hk).Walk A B, p.length = 2 * m + 1) ↔
      overlap A B ≤ (width n k) * m := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => simp at hp
    | cons hAX p =>
      have hlen : p.length = 2 * m := by
        simp only [SimpleGraph.Walk.length_cons] at hp
        omega
      exact (overlap_le_replacements_of_adj hk hAX B).trans
        ((exists_even_walk_iff hk hn _ B m).mp ⟨p, hlen⟩)
  · intro h
    obtain ⟨X, hAX, hX⟩ := exists_neighbor_replacements_eq_overlap hk hn A B
    obtain ⟨p, hp⟩ := (exists_even_walk_iff hk hn X B m).mpr (hX.symm ▸ h)
    exact ⟨.cons hAX p, by simp [hp]⟩

theorem reachable (hk : 0 < k) (hn : 2 * k < n) (A B : Vertex n k) :
    (graph hk).Reachable A B := by
  have hr : 0 < width n k := by unfold width; omega
  obtain ⟨p, _⟩ := (exists_even_walk_iff hk (Nat.le_of_lt hn) A B _).mpr
    (le_smul_ceilDiv hr (b := replacements A B))
  exact ⟨p⟩

/-- The two ceiling quotients give the shortest even and odd lengths, respectively. -/
theorem dist_eq (hk : 0 < k) (hn : 2 * k < n) (A B : Vertex n k) :
    (graph hk).dist A B = distanceFormula k (width n k) (overlap A B) := by
  have hr : 0 < width n k := by unfold width; omega
  have heven (m : ℕ) := (exists_even_walk_iff hk (Nat.le_of_lt hn) A B m).trans
    ((ceilDiv_le_iff_le_mul hr (b := replacements A B) (c := m)).symm)
  have hodd (m : ℕ) := (exists_odd_walk_iff hk (Nat.le_of_lt hn) A B m).trans
    ((ceilDiv_le_iff_le_mul hr (b := overlap A B) (c := m)).symm)
  obtain ⟨p, hp⟩ := (heven _).mpr le_rfl
  obtain ⟨q, hq⟩ := (hodd _).mpr le_rfl
  unfold distanceFormula
  rw [← replacements_eq]
  apply le_antisymm
  · exact le_min ((SimpleGraph.dist_le p).trans_eq hp) ((SimpleGraph.dist_le q).trans_eq hq)
  · obtain ⟨w, hw⟩ := (reachable hk hn A B).exists_walk_length_eq_dist
    rw [← hw]
    by_cases h : w.length % 2 = 0
    · have hl : w.length = 2 * (w.length / 2) := by omega
      have hm := (heven _).mp ⟨w, hl⟩
      exact (min_le_left _ _).trans (by omega)
    · have hl : w.length = 2 * (w.length / 2) + 1 := by omega
      have hm := (hodd _).mp ⟨w, hl⟩
      exact (min_le_right _ _).trans (by omega)

/-- A class indexed by the number `i` of omitted elements from `B \ A`. -/
def InClass (hk : 0 < k) (A B : Vertex n k) (i : ℕ) (U : Vertex n k) : Prop :=
  (graph hk).Adj A U ∧ overlap U B + i = k - overlap A B

abbrev NeighborClass (hk : 0 < k) (A B : Vertex n k) (i : ℕ) :=
  {U : Vertex n k // InClass hk A B i U}

instance (hk : 0 < k) (A B : Vertex n k) (i : ℕ) :
    Fintype (NeighborClass hk A B i) := by
  letI : DecidablePred (InClass hk A B i) := fun U =>
    decidable_of_iff (Disjoint A.val U.val ∧ overlap U B + i = k - overlap A B) Iff.rfl
  dsimp [NeighborClass]
  infer_instance

private theorem overlap_comm (A B : Vertex n k) : overlap A B = overlap B A := by
  simp [overlap, inter_comm]

private theorem card_side (A B : Vertex n k) :
    (B.val \ A.val).card = k - overlap A B := by
  change replacements B A = _
  rw [replacements_comm, replacements_eq]

private theorem inter_subset_side (hk : 0 < k) {A B U : Vertex n k}
    (h : (graph hk).Adj A U) : U.val ∩ B.val ⊆ B.val \ A.val := by
  intro x hx
  obtain ⟨hu, hb⟩ := mem_inter.mp hx
  exact mem_sdiff.mpr ⟨hb, fun ha => (Finset.disjoint_left.mp h) ha hu⟩

private theorem sdiff_subset_outside (hk : 0 < k) {A B U : Vertex n k}
    (h : (graph hk).Adj A U) : U.val \ B.val ⊆ outside A B := by
  intro x hx
  obtain ⟨hu, hb⟩ := mem_sdiff.mp hx
  exact mem_sdiff.mpr ⟨mem_univ _, fun hab =>
    (mem_union.mp hab).elim (fun ha => (Finset.disjoint_left.mp h) ha hu) hb⟩

theorem inClass_iff_omitted (hk : 0 < k) (A B U : Vertex n k) (i : ℕ) :
    InClass hk A B i U ↔
      (graph hk).Adj A U ∧ ((B.val \ A.val) \ U.val).card = i := by
  have he (h : (graph hk).Adj A U) : (B.val \ A.val) ∩ U.val = U.val ∩ B.val := by
    ext x
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun ⟨⟨hb, _⟩, hu⟩ => ⟨hu, hb⟩,
      fun hx => ⟨mem_sdiff.mp (inter_subset_side hk h (mem_inter.mpr hx)), hx.1⟩⟩
  constructor
  · rintro ⟨hadj, hi⟩
    refine ⟨hadj, ?_⟩
    have hc := card_sdiff_add_card_inter (B.val \ A.val) U.val
    rw [he hadj, ← overlap, card_side] at hc
    omega
  · rintro ⟨hadj, hi⟩
    refine ⟨hadj, ?_⟩
    have hc := card_sdiff_add_card_inter (B.val \ A.val) U.val
    rw [hi, he hadj, ← overlap, card_side] at hc
    omega

theorem outsidePart_card (hk : 0 < k) {A B U : Vertex n k} {i : ℕ}
    (h : InClass hk A B i U) : (U.val \ B.val).card = overlap A B + i := by
  have hs : overlap A B ≤ k :=
    (card_le_card inter_subset_left).trans_eq A.property
  have hc := card_sdiff_add_card_inter U.val B.val
  rw [← overlap, U.property] at hc
  have hi := h.2
  omega

theorem inClass_index_le (hk : 0 < k) (hn : 2 * k ≤ n)
    {A B U : Vertex n k} {i : ℕ} (h : InClass hk A B i U) :
    i ≤ min (width n k) (k - overlap A B) := by
  have hout := card_le_card (sdiff_subset_outside hk h.1 (B := B))
  rw [outsidePart_card hk h, card_outside A B hn] at hout
  have hi := h.2
  exact le_min (by omega) (by omega)

theorem dist_of_inClass (hk : 0 < k) (hn : 2 * k < n)
    {A B U : Vertex n k} {i : ℕ} (h : InClass hk A B i U) :
    (graph hk).dist U B = distanceFormula k (width n k) (k - overlap A B - i) := by
  rw [dist_eq hk hn]
  have hi := h.2
  congr 1
  omega

private theorem side_disjoint_outside (A B : Vertex n k) :
    Disjoint (B.val \ A.val) (outside A B) :=
  Finset.disjoint_left.mpr fun _ hp hq =>
    (mem_sdiff.mp hq).2 (mem_union_right _ (mem_sdiff.mp hp).1)

/-- Split each neighbor into its part in `B \ A` and its part outside `A ∪ B`. -/
private def neighborClassEquiv (hk : 0 < k) (A B : Vertex n k) (i : ℕ)
    (hi : i ≤ k - overlap A B) :
    NeighborClass hk A B i ≃
      ↥((B.val \ A.val).powersetCard (k - overlap A B - i)) ×
        ↥((outside A B).powersetCard (overlap A B + i)) where
  toFun U := ⟨⟨U.val.val ∩ B.val, mem_powersetCard.mpr
    ⟨inter_subset_side hk U.property.1, by
      change overlap U.val B = _
      have hc := U.property.2
      omega⟩⟩, ⟨U.val.val \ B.val, mem_powersetCard.mpr
    ⟨sdiff_subset_outside hk U.property.1, outsidePart_card hk U.property⟩⟩⟩
  invFun PQ := by
    obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := PQ
    obtain ⟨hPsub, hPc⟩ := mem_powersetCard.mp hP
    obtain ⟨hQsub, hQc⟩ := mem_powersetCard.mp hQ
    have hPQ := (side_disjoint_outside A B).mono hPsub hQsub
    have hs : overlap A B ≤ k :=
      (card_le_card inter_subset_left).trans_eq A.property
    let U : Vertex n k := ⟨P ∪ Q, by rw [card_union_of_disjoint hPQ, hPc, hQc]; omega⟩
    refine ⟨U, ?_, ?_⟩
    · exact Finset.disjoint_left.mpr fun _ ha hu =>
        (mem_union.mp hu).elim (fun hp => (mem_sdiff.mp (hPsub hp)).2 ha)
          (fun hq => (mem_sdiff.mp (hQsub hq)).2 (mem_union_left _ ha))
    · have he : (P ∪ Q) ∩ B.val = P := by
        ext x
        simp only [mem_inter, mem_union]
        exact ⟨fun ⟨hpq, hb⟩ => hpq.elim id
          (fun hq => ((mem_sdiff.mp (hQsub hq)).2 (mem_union_right _ hb)).elim),
          fun hp => ⟨Or.inl hp, (mem_sdiff.mp (hPsub hp)).1⟩⟩
      change ((P ∪ Q) ∩ B.val).card + i = _
      rw [he, hPc]
      omega
  left_inv U := by
    apply Subtype.ext
    apply Subtype.ext
    change U.val.val ∩ B.val ∪ (U.val.val \ B.val) = U.val.val
    rw [union_comm, sdiff_union_inter]
  right_inv PQ := by
    obtain ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩ := PQ
    have hPB : P ⊆ B.val := (mem_powersetCard.mp hP).1.trans sdiff_subset
    have hQB : Disjoint Q B.val := Finset.disjoint_left.mpr fun _ hq hb =>
      (mem_sdiff.mp ((mem_powersetCard.mp hQ).1 hq)).2 (mem_union_right _ hb)
    apply Prod.ext
    · apply Subtype.ext
      change (P ∪ Q) ∩ B.val = P
      rw [union_inter_distrib_right, inter_eq_left.mpr hPB,
        disjoint_iff_inter_eq_empty.mp hQB, union_empty]
    · apply Subtype.ext
      change (P ∪ Q) \ B.val = Q
      rw [union_sdiff_distrib, sdiff_eq_empty_iff_subset.mpr hPB,
        sdiff_eq_self_of_disjoint hQB, empty_union]

theorem card_neighborClass (hk : 0 < k) (hn : 2 * k ≤ n) (A B : Vertex n k) (i : ℕ) :
    Fintype.card (NeighborClass hk A B i) =
      (k - overlap A B).choose i * (overlap A B + width n k).choose (overlap A B + i) := by
  by_cases hi : i ≤ k - overlap A B
  · rw [Fintype.card_congr (neighborClassEquiv hk A B i hi), Fintype.card_prod,
      Fintype.card_coe, Fintype.card_coe, card_powersetCard, card_powersetCard, card_side,
      card_outside A B hn, Nat.choose_symm hi]
  · rw [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi), zero_mul, Fintype.card_eq_zero_iff]
    exact ⟨fun U => hi ((Nat.le_add_left _ _).trans_eq U.property.2)⟩

theorem neighborClass_nonempty_iff (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) (i : ℕ) :
    Nonempty (NeighborClass hk A B i) ↔ i ≤ min (width n k) (k - overlap A B) := by
  constructor
  · rintro ⟨U⟩
    exact inClass_index_le hk hn U.property
  · intro hi
    have hside : k - overlap A B - i ≤ (B.val \ A.val).card := by rw [card_side]; omega
    have hout : overlap A B + i ≤ (outside A B).card := by
      rw [card_outside A B hn]
      have hir := hi.trans (min_le_left _ _)
      omega
    obtain ⟨P, hP⟩ := powersetCard_nonempty.mpr hside
    obtain ⟨Q, hQ⟩ := powersetCard_nonempty.mpr hout
    exact ⟨(neighborClassEquiv hk A B i (hi.trans (min_le_right _ _))).symm
      ⟨⟨P, hP⟩, ⟨Q, hQ⟩⟩⟩

theorem card_opposite_neighborClass (hk : 0 < k) (hn : 2 * k ≤ n)
    (A B : Vertex n k) (i : ℕ) :
    Fintype.card (NeighborClass hk A B i) = Fintype.card (NeighborClass hk B A i) := by
  rw [card_neighborClass hk hn A B i, card_neighborClass hk hn B A i, ← overlap_comm A B]

/-- Every neighbor belongs to exactly one of the feasible classes. -/
theorem existsUnique_inClass (hk : 0 < k) (hn : 2 * k ≤ n)
    {A B U : Vertex n k} (hU : (graph hk).Adj A U) :
    ∃! i : ℕ, i ≤ min (width n k) (k - overlap A B) ∧ InClass hk A B i U := by
  let i := ((B.val \ A.val) \ U.val).card
  have hi := (inClass_iff_omitted hk A B U i).mpr ⟨hU, rfl⟩
  exact ⟨i, ⟨inClass_index_le hk hn hi, hi⟩,
    fun j hj => ((inClass_iff_omitted hk A B U j).mp hj.2).2.symm⟩

private theorem inter_eq_inter_outsideParts (hk : 0 < k) {A B U V : Vertex n k}
    (hU : (graph hk).Adj A U) (hV : (graph hk).Adj B V) :
    U.val ∩ V.val = (U.val \ B.val) ∩ (V.val \ A.val) := by
  ext x
  simp only [mem_inter, mem_sdiff]
  exact ⟨fun ⟨hu, hv⟩ => ⟨⟨hu, fun hb => (Finset.disjoint_left.mp hV) hb hv⟩,
    ⟨hv, fun ha => (Finset.disjoint_left.mp hU) ha hu⟩⟩, fun h => ⟨h.1.1, h.2.1⟩⟩

/-- With `U` fixed in class `i`, every overlap in the stated interval is attained
by a neighbor in opposite class `j`. -/
private theorem exists_opposite_overlap_iff (hk : 0 < k) (hn : 2 * k ≤ n)
    {A B U : Vertex n k} {i j : ℕ} (hU : InClass hk A B i U)
    (hj : j ≤ min (width n k) (k - overlap A B)) (t : ℕ) :
    (∃ V : Vertex n k, InClass hk B A j V ∧ overlap U V = t) ↔
      overlap A B + i + j - width n k ≤ t ∧ t ≤ overlap A B + min i j := by
  let S := outside A B
  let T := U.val \ B.val
  have hTS : T ⊆ S := sdiff_subset_outside hk hU.1
  have hT : T.card = overlap A B + i := outsidePart_card hk hU
  have hS : S.card = overlap A B + width n k := card_outside A B hn
  have hc := card_sdiff_add_card_eq_card hTS
  have hbounds :
      (t ≤ T.card ∧ t ≤ overlap A B + j ∧ overlap A B + j ≤ (S \ T).card + t) ↔
        overlap A B + i + j - width n k ≤ t ∧ t ≤ overlap A B + min i j := by
    rw [hT, hS] at hc
    rw [hT]
    omega
  constructor
  · rintro ⟨V, hV, ht⟩
    apply hbounds.mp
    apply (exists_subset_card_inter_iff hTS (overlap A B + j) t).mp
    refine ⟨V.val \ A.val, ?_, ?_, ?_⟩
    · rw [show S = outside B A from outside_comm A B]
      exact sdiff_subset_outside hk hV.1
    · rw [outsidePart_card hk hV, overlap_comm B A]
    · exact (congrArg Finset.card (inter_eq_inter_outsideParts hk hU.1 hV.1)).symm.trans ht
  · intro ht
    obtain ⟨Q, hQS, hQ, hTQ⟩ :=
      (exists_subset_card_inter_iff hTS (overlap A B + j) t).mpr (hbounds.mpr ht)
    have hj' : j ≤ k - overlap B A := by
      rw [overlap_comm B A]
      exact hj.trans (min_le_right _ _)
    have hside : k - overlap B A - j ≤ (A.val \ B.val).card := by rw [card_side]; omega
    obtain ⟨P, hP⟩ := powersetCard_nonempty.mpr hside
    have hQ' : Q ∈ (outside B A).powersetCard (overlap B A + j) := by
      rw [← outside_comm A B, ← overlap_comm A B]
      exact mem_powersetCard.mpr ⟨hQS, hQ⟩
    let E := neighborClassEquiv hk B A j hj'
    let parts : ↥((A.val \ B.val).powersetCard (k - overlap B A - j)) ×
        ↥((outside B A).powersetCard (overlap B A + j)) := (⟨P, hP⟩, ⟨Q, hQ'⟩)
    let V := E.symm parts
    have he : V.val.val \ A.val = Q := congrArg (fun pair => pair.2.val) (E.apply_symm_apply parts)
    refine ⟨V.val, V.property, ?_⟩
    rw [overlap, inter_eq_inter_outsideParts hk hU.1 V.property.1, he]
    exact hTQ

private def minOppositeDistance (k r s i j : ℕ) : ℕ :=
  min (2 * ((k - s - min i j) ⌈/⌉ r)) (2 * ((s + i + j - r) ⌈/⌉ r) + 1)

/-- The minimum distance to the opposite class is attained for every fixed first neighbor. -/
private theorem isLeast_opposite_distance (hk : 0 < k) (hn : 2 * k < n)
    {A B U : Vertex n k} {i j : ℕ} (hU : InClass hk A B i U)
    (hj : j ≤ min (width n k) (k - overlap A B)) :
    IsLeast {d : ℕ | ∃ V : Vertex n k, InClass hk B A j V ∧ (graph hk).dist U V = d}
      (minOppositeDistance k (width n k) (overlap A B) i j) := by
  let s := overlap A B
  let r := width n k
  let lo := s + i + j - r
  let hi := s + min i j
  have hr : 0 < r := by dsimp [r, width]; omega
  have hi' := inClass_index_le hk (Nat.le_of_lt hn) hU
  have hlohi : lo ≤ hi := by
    have hir := hi'.trans (min_le_left _ _)
    have hjr := hj.trans (min_le_left _ _)
    dsimp [lo, hi]
    omega
  have ceil_mono : Monotone fun a : ℕ => a ⌈/⌉ r := fun _ _ hab =>
    (ceilDiv_le_iff_le_mul hr).mpr (hab.trans (le_smul_ceilDiv hr))
  have bounds {t : ℕ} (hl : lo ≤ t) (hu : t ≤ hi) :
      minOppositeDistance k r s i j ≤ distanceFormula k r t := by
    unfold minOppositeDistance distanceFormula
    apply min_le_min
    · rw [Nat.sub_sub]
      exact Nat.mul_le_mul_left _ (ceil_mono (Nat.sub_le_sub_left hu k))
    · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (ceil_mono hl)) _
  constructor
  · have hexact := exists_opposite_overlap_iff hk (Nat.le_of_lt hn) hU hj
    by_cases h : 2 * ((k - hi) ⌈/⌉ r) ≤ 2 * (lo ⌈/⌉ r) + 1
    · obtain ⟨V, hV, hv⟩ := (hexact hi).mpr ⟨hlohi, le_rfl⟩
      refine ⟨V, hV, le_antisymm ?_ ?_⟩
      · rw [dist_eq hk hn, hv]
        change distanceFormula k r hi ≤ minOppositeDistance k r s i j
        unfold minOppositeDistance distanceFormula
        rw [Nat.sub_sub, ← show hi = s + min i j from rfl, min_eq_left h]
        exact min_le_left _ _
      · rw [dist_eq hk hn, hv]
        exact bounds hlohi le_rfl
    · obtain ⟨V, hV, hv⟩ := (hexact lo).mpr ⟨le_rfl, hlohi⟩
      refine ⟨V, hV, le_antisymm ?_ ?_⟩
      · rw [dist_eq hk hn, hv]
        change distanceFormula k r lo ≤ minOppositeDistance k r s i j
        unfold minOppositeDistance distanceFormula
        rw [Nat.sub_sub, ← show hi = s + min i j from rfl,
          min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h))]
        exact min_le_right _ _
      · rw [dist_eq hk hn, hv]
        exact bounds le_rfl hlohi
  · rintro d ⟨V, hV, rfl⟩
    rw [dist_eq hk hn]
    obtain ⟨hl, hu⟩ := (exists_opposite_overlap_iff hk (Nat.le_of_lt hn) hU hj _).mp ⟨V, hV, rfl⟩
    exact bounds hl hu

/-- When the target is already a lower bound, a witness at that distance exists
exactly when the class minimum equals the target. -/
theorem exists_opposite_at_lower_bound_iff (hk : 0 < k) (hn : 2 * k < n)
    {A B U : Vertex n k} {i j d : ℕ} (hU : InClass hk A B i U)
    (hj : j ≤ min (width n k) (k - overlap A B))
    (hLower : ∀ V, InClass hk B A j V → d ≤ (graph hk).dist U V) :
    (∃ V, InClass hk B A j V ∧ (graph hk).dist U V = d) ↔
      minOppositeDistance k (width n k) (overlap A B) i j = d := by
  obtain ⟨⟨V, hV, hdist⟩, hMin⟩ := isLeast_opposite_distance hk hn hU hj
  constructor
  · rintro ⟨W, hW, hWd⟩
    exact le_antisymm (hMin ⟨W, hW, hWd⟩) ((hLower V hV).trans_eq hdist)
  · intro h
    exact ⟨V, hV, hdist.trans h⟩

end D5.S3.Combinatorics.Graph.Kneser
