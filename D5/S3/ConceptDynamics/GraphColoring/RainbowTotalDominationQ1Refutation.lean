/- GID: D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation
   generality: I
   mirror-B: D5/B/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [lit/erves2026rainbow]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.claim; result=D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.result; claim=D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.claim
   digest: A depth-five binary prefix graph refutes Question 1 on rainbow total domination. -/

import D5.S3.ConceptDynamics.GraphColoring.GraphCoverDomination

/-!
# Rainbow total domination

The paired internal prefixes of a full binary tree give a feasible depth coloring.
At depth five its weight is 62, and the selected-leaf branch count forces every
dominating set to have at least 32 vertices. This refutes the universal inequality
in Section 4, Question 1 of the source.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.GraphColoring.RainbowTotalDominationQ1Refutation

/-- A nested sum records one binary digit at a time, with inl = 0 and inr = 1. -/
private def Word : Nat → Type
  | 0 => Unit
  | n + 1 => Word n ⊕ Word n

/-- The root or a prefix descended into its left or right child. -/
private def Prefix : Nat → Type
  | 0 => Empty
  | n + 1 => Unit ⊕ (Prefix n ⊕ Prefix n)

private instance wordFintype : (n : Nat) → Fintype (Word n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => by
    letI := wordFintype n
    exact inferInstanceAs (Fintype (Word n ⊕ Word n))

private instance prefixFintype : (n : Nat) → Fintype (Prefix n)
  | 0 => inferInstanceAs (Fintype Empty)
  | n + 1 => by
    letI := prefixFintype n
    exact inferInstanceAs (Fintype (Unit ⊕ (Prefix n ⊕ Prefix n)))

private abbrev Vertex (n : Nat) := (Prefix n × Bool) ⊕ Word n

/-- The leaf starts with the prefix followed by the endpoint bit. -/
private def Inc : {n : Nat} → Prefix n → Bool → Word n → Prop
  | 0, p, _, _ => Empty.elim p
  | _ + 1, Sum.inl _, b, Sum.inl _ => b = false
  | _ + 1, Sum.inl _, b, Sum.inr _ => b = true
  | _ + 1, Sum.inr (Sum.inl p), b, Sum.inl x => Inc p b x
  | _ + 1, Sum.inr (Sum.inr p), b, Sum.inr x => Inc p b x
  | _ + 1, Sum.inr (Sum.inl _), _, Sum.inr _ => False
  | _ + 1, Sum.inr (Sum.inr _), _, Sum.inl _ => False

private def Adj {n : Nat} : Vertex n → Vertex n → Prop
  | .inl (p, b), .inl (q, c) => p = q ∧ b ≠ c
  | .inl (p, b), .inr x => Inc p b x
  | .inr x, .inl (p, b) => Inc p b x
  | .inr _, .inr _ => False

/-- Each internal prefix contributes an adjacent pair. Each leaf sees the endpoint indexed
by its next bit at every prefix along its path. -/
private def graph (n : Nat) : SimpleGraph (Vertex n) where
  Adj := Adj
  symm := ⟨by
    rintro (⟨p,b⟩ | x) (⟨q,c⟩ | y) h
    · exact ⟨h.1.symm, Ne.symm h.2⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (⟨p,b⟩ | x) h
    · exact h.2 rfl
    · exact h⟩

private def depth : {n : Nat} → Prefix n → Fin n
  | 0, p => Empty.elim p
  | _ + 1, Sum.inl _ => 0
  | _ + 1, Sum.inr (Sum.inl p) => (depth p).succ
  | _ + 1, Sum.inr (Sum.inr p) => (depth p).succ

private theorem sees_depth {n : Nat} (x : Word n) (i : Fin n) :
    ∃ p b, Inc p b x ∧ depth p = i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change Word n ⊕ Word n at x
      cases x with
      | inl x => exact ⟨Sum.inl (), false, rfl, rfl⟩
      | inr x => exact ⟨Sum.inl (), true, rfl, rfl⟩
    · change Word n ⊕ Word n at x
      cases x with
      | inl x =>
        obtain ⟨p, b, hi, hd⟩ := ih x j
        exact ⟨Sum.inr (Sum.inl p), b, hi, congrArg Fin.succ hd⟩
      | inr x =>
        obtain ⟨p, b, hi, hd⟩ := ih x j
        exact ⟨Sum.inr (Sum.inr p), b, hi, congrArg Fin.succ hd⟩

private theorem avoiding {n : Nat} (choose : Prefix n → Bool) :
    ∃ x : Word n, ∀ p b, Inc p b x → b ≠ choose p := by
  induction n with
  | zero => exact ⟨(), fun p => Empty.elim p⟩
  | succ n ih =>
    have root : choose (Sum.inl ()) = false ∨ choose (Sum.inl ()) = true :=
      (Bool.eq_false_or_eq_true _).symm
    rcases root with hl | hr
    · obtain ⟨x, hx⟩ := ih (fun p => choose (Sum.inr (Sum.inr p)))
      refine ⟨Sum.inr x, ?_⟩
      rintro (⟨⟩ | p | p) b h
      · change b = true at h
        rw [h, hl]
        decide
      · exact False.elim h
      · exact hx p b h
    · obtain ⟨x, hx⟩ := ih (fun p => choose (Sum.inr (Sum.inl p)))
      refine ⟨Sum.inl x, ?_⟩
      rintro (⟨⟩ | p | p) b h
      · change b = false at h
        rw [h, hr]
        decide
      · exact hx p b h
      · exact False.elim h

/-- Every empty label sees every color, and every singleton label sees its own color. -/
private def IsRainbowTotal {V : Type*} (G : SimpleGraph V) {k : Nat}
    (f : V → Finset (Fin k)) : Prop :=
  (∀ v, f v = ∅ → ∀ i : Fin k, ∃ u, G.Adj v u ∧ i ∈ f u) ∧
  (∀ v (i : Fin k), f v = {i} → ∃ u, G.Adj v u ∧ i ∈ f u)

/-- The weight of a labeling is the sum of the sizes of its color sets. -/
private def weight {V : Type*} [Fintype V] {k : Nat} (f : V → Finset (Fin k)) : Nat :=
  ∑ v, (f v).card

/-- The minimum weight of a feasible labeling. For at least two colors it is always attained. -/
private noncomputable def rainbowTotalNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : Nat) : Nat :=
  sInf {w | ∃ f : V → Finset (Fin k), IsRainbowTotal G f ∧ weight f = w}

private theorem rainbowTotalNumber_attained {V : Type*} [Fintype V]
    (G : SimpleGraph V) {k : Nat} (hk : 2 ≤ k) :
    ∃ f : V → Finset (Fin k), IsRainbowTotal G f ∧ weight f = rainbowTotalNumber G k := by
  have hne : {w | ∃ f : V → Finset (Fin k), IsRainbowTotal G f ∧ weight f = w}.Nonempty := by
    let a : Fin k := ⟨0, by omega⟩
    let b : Fin k := ⟨1, by omega⟩
    let f : V → Finset (Fin k) := fun _ => {a, b}
    have hab : a ≠ b := by
      intro h
      have hv := congrArg Fin.val h
      change 0 = 1 at hv
      omega
    have hc (v : V) : (f v).card = 2 := by
      simp [f, Finset.card_insert_of_notMem, hab]
    refine ⟨weight f, f, ⟨?_, ?_⟩, rfl⟩
    · intro v hv
      have h := hc v
      rw [hv, Finset.card_empty] at h
      omega
    · intro v i hv
      have h := hc v
      rw [hv, Finset.card_singleton] at h
      omega
  exact Nat.sInf_mem hne

private theorem rainbowTotalNumber_isLeast {V : Type*} [Fintype V] (G : SimpleGraph V)
    {k : Nat} (hk : 2 ≤ k) :
    IsLeast {w | ∃ f : V → Finset (Fin k), IsRainbowTotal G f ∧ weight f = w}
      (rainbowTotalNumber G k) :=
  ⟨rainbowTotalNumber_attained G hk, fun _ hw => Nat.sInf_le hw⟩

private def coloring {n : Nat} : Vertex n → Finset (Fin n)
  | .inl (p, _) => {depth p}
  | .inr _ => ∅

private theorem coloring_valid (n : Nat) : IsRainbowTotal (graph n) coloring := by
  constructor
  · rintro (⟨p,b⟩ | x) hx i
    · simp [coloring] at hx
    · obtain ⟨p, b, hi, hd⟩ := sees_depth x i
      exact ⟨Sum.inl (p, b), hi, Finset.mem_singleton.mpr hd.symm⟩
  · rintro (⟨p,b⟩ | x) i hx
    · refine ⟨Sum.inl (p, !b), ⟨rfl, ?_⟩, ?_⟩
      · cases b <;> decide
      · change ({depth p} : Finset (Fin n)) = {i} at hx
        change i ∈ ({depth p} : Finset (Fin n))
        rw [hx]
        exact Finset.mem_singleton_self _
    · simp [coloring] at hx

private theorem prefix_card : Fintype.card (Prefix 5) = 31 := by decide

private theorem coloring_weight : weight (coloring (n := 5)) = 62 := by
  unfold weight
  rw [Fintype.sum_sum_type]
  simp [coloring, Fintype.card_prod, prefix_card]

/-- A branch node has an occupied leaf below each child. -/
private def IsBranch {n : Nat} (S : Finset (Word n)) (p : Prefix n) : Prop :=
  (∃ x ∈ S, Inc p false x) ∧ (∃ x ∈ S, Inc p true x)

private noncomputable def branches : {n : Nat} → Finset (Word n) → Finset (Prefix n)
  | 0, _ => ∅
  | n + 1, S => by
    classical
    exact Finset.disjSum
      (if S.toLeft.Nonempty ∧ S.toRight.Nonempty then ({()} : Finset Unit) else ∅)
      ((branches (n := n) S.toLeft).disjSum (branches (n := n) S.toRight))

private theorem mem_branches {n : Nat} (S : Finset (Word n)) (p : Prefix n) :
    p ∈ branches S ↔ IsBranch S p := by
  classical
  induction n with
  | zero => exact Empty.elim p
  | succ n ih =>
    change Finset (Word n ⊕ Word n) at S
    change Unit ⊕ (Prefix n ⊕ Prefix n) at p
    have root (b : Bool) :
        (∃ x ∈ S, Inc (n := n + 1) (Sum.inl ()) b x) ↔
          (if b then S.toRight else S.toLeft).Nonempty := by
      cases b
      · change (∃ x : Word n ⊕ Word n, x ∈ S ∧ Inc (n := n + 1) (Sum.inl ()) false x) ↔
          S.toLeft.Nonempty
        constructor
        · rintro ⟨x, hx, hi⟩
          cases x with
          | inl x => exact ⟨x, Finset.mem_toLeft.mpr hx⟩
          | inr _ => exact Bool.noConfusion hi
        · rintro ⟨x, hx⟩
          exact ⟨Sum.inl x, Finset.mem_toLeft.mp hx, rfl⟩
      · change (∃ x : Word n ⊕ Word n, x ∈ S ∧ Inc (n := n + 1) (Sum.inl ()) true x) ↔
          S.toRight.Nonempty
        constructor
        · rintro ⟨x, hx, hi⟩
          cases x with
          | inl _ => exact Bool.noConfusion hi
          | inr x => exact ⟨x, Finset.mem_toRight.mpr hx⟩
        · rintro ⟨x, hx⟩
          exact ⟨Sum.inr x, Finset.mem_toRight.mp hx, rfl⟩
    -- The successor carriers have already been exposed as sums.
    rcases p with u | p | p
    · cases u
      erw [branches.eq_2, Finset.inl_mem_disjSum]
      have hroot : IsBranch (n := n + 1) S (Sum.inl ()) ↔ S.toLeft.Nonempty ∧ S.toRight.Nonempty :=
        and_congr (root false) (root true)
      erw [hroot]
      split_ifs <;> simp_all
    · erw [branches.eq_2, Finset.inr_mem_disjSum, Finset.inl_mem_disjSum, ih]
      have left (b : Bool) :
          (∃ x ∈ S.toLeft, Inc p b x) ↔ (∃ x ∈ S, Inc (n := n + 1) (Sum.inr (Sum.inl p)) b x) := by
        rw [Sum.exists]
        refine Iff.trans ?_ (or_iff_left (by rintro ⟨_, _, hx⟩; exact hx)).symm
        simp only [Finset.mem_toLeft]
        rfl
      exact and_congr (left false) (left true)
    · erw [branches.eq_2, Finset.inr_mem_disjSum, Finset.inr_mem_disjSum, ih]
      have right (b : Bool) :
          (∃ x ∈ S.toRight, Inc p b x) ↔ (∃ x ∈ S, Inc (n := n + 1) (Sum.inr (Sum.inr p)) b x) := by
        rw [Sum.exists]
        refine Iff.trans ?_ (or_iff_right (by rintro ⟨_, _, hx⟩; exact hx)).symm
        simp only [Finset.mem_toRight]
        rfl
      exact and_congr (right false) (right true)

/-- Every nonempty selected-leaf subtree has at least one more leaf than branch node. -/
private theorem card_branches_with_root {n : Nat} (S : Finset (Word n)) :
    (branches S).card + (if S.Nonempty then 1 else 0) ≤ S.card := by
  classical
  induction n with
  | zero =>
    by_cases h : S.Nonempty <;> simp [branches, h]
  | succ n ih =>
    change Finset (Word n ⊕ Word n) at S
    have hleft := ih S.toLeft
    have hright := ih S.toRight
    have hcard := S.card_toLeft_add_card_toRight
    have hnon : S.Nonempty ↔ S.toLeft.Nonempty ∨ S.toRight.Nonempty := by
      simp [Finset.Nonempty, Sum.exists]
    have hindicator :
        (if S.Nonempty then 1 else 0) = (if S.toLeft.Nonempty ∨ S.toRight.Nonempty then 1 else 0) :=
      if_congr hnon rfl rfl
    erw [branches.eq_2, Finset.card_disjSum, Finset.card_disjSum, hindicator]
    change _ ≤ Finset.card (α := Word n ⊕ Word n) S
    by_cases hl : S.toLeft.Nonempty <;> by_cases hr : S.toRight.Nonempty <;>
      simp only [hl, hr, true_and, false_and, or_true, true_or, false_or, and_false,
        ite_true, ite_false, Finset.card_singleton, Finset.card_empty] at * <;> omega

private theorem card_branches_le {n : Nat} (S : Finset (Word n)) (hS : 0 < S.card) :
    (branches S).card ≤ S.card - 1 := by
  have hn : S.Nonempty := Finset.card_pos.mp hS
  have h := card_branches_with_root S
  simp [hn] at h
  omega

private theorem empty_pair_isBranch {n : Nat} (D : Finset (Vertex n))
    (hD : (graph n).IsDominating D) (p : Prefix n)
    (hempty : ∀ b, Sum.inl (p, b) ∉ D) : IsBranch D.toRight p := by
  have occupied (b : Bool) : ∃ x ∈ D.toRight, Inc p b x := by
    rcases (hD (Sum.inl (p, b))) with hb | ⟨w, hw, ha⟩
    · exact False.elim (hempty b hb)
    · cases w with
      | inl endpoint =>
        obtain ⟨q, c⟩ := endpoint
        change p = q ∧ b ≠ c at ha
        rcases ha with ⟨rfl, _⟩
        exact False.elim (hempty c hw)
      | inr x => exact ⟨x, Finset.mem_toRight.mpr hw, ha⟩
  exact ⟨occupied false, occupied true⟩

private theorem domination_card_ge (D : Finset (Vertex 5)) (hD : (graph 5).IsDominating D) :
    32 ≤ D.card := by
  classical
  let P : Finset (Prefix 5) := D.toLeft.image Prod.fst
  let leaves := D.toRight
  let t := leaves.card
  have hcards : D.toLeft.card + t = D.card := D.card_toLeft_add_card_toRight
  have himage : P.card ≤ D.toLeft.card := Finset.card_image_le
  have htotal : (Finset.univ : Finset (Prefix 5)).card = 31 := by
    rw [Finset.card_univ, prefix_card]
  have hP : P ⊆ Finset.univ := Finset.subset_univ _
  have hmiss : (Finset.univ \ P).card = 31 - P.card := by
    rw [Finset.card_sdiff_of_subset hP, htotal]
  have hbranch : Finset.univ \ P ⊆ branches leaves := by
    intro p hp
    apply (mem_branches leaves p).mpr
    apply empty_pair_isBranch D hD p
    intro b hb
    exact (Finset.mem_sdiff.mp hp).2
      (Finset.mem_image.mpr ⟨(p, b), Finset.mem_toLeft.mpr hb, rfl⟩)
  by_cases hpos : 0 < t
  · have h := (Finset.card_le_card hbranch).trans (card_branches_le leaves hpos)
    change (Finset.univ \ P).card ≤ t - 1 at h
    omega
  · by_contra! hsmall
    have hzero : t = 0 := by omega
    have hleaves : leaves = ∅ := Finset.card_eq_zero.mp hzero
    have hno_leaf (x : Word 5) : Sum.inr x ∉ D := by
      intro hx
      have hx' : x ∈ leaves := Finset.mem_toRight.mpr hx
      simp [hleaves] at hx'
    have hcover (p : Prefix 5) : ∃ b : Bool, (p, b) ∈ D.toLeft := by
      by_contra! h
      have hsplit := empty_pair_isBranch D hD p (fun b hb => h b (Finset.mem_toLeft.mpr hb))
      obtain ⟨x, hx, _⟩ := hsplit.1
      exact hno_leaf x (Finset.mem_toRight.mp hx)
    have hfull : P = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro p
      obtain ⟨b, hb⟩ := hcover p
      exact Finset.mem_image.mpr ⟨(p, b), hb, rfl⟩
    have hcount : P.card = D.toLeft.card := by
      have hp31 : P.card = 31 := hfull ▸ htotal
      omega
    have hinj : Set.InjOn Prod.fst (D.toLeft : Set (Prefix 5 × Bool)) :=
      Finset.card_image_iff.mp hcount
    choose chooseBit hbit using hcover
    obtain ⟨x, hx⟩ := avoiding chooseBit
    rcases hD (Sum.inr x) with hmem | ⟨w, hw, ha⟩
    · exact hno_leaf x hmem
    · cases w with
      | inl endpoint =>
        obtain ⟨p,b⟩ := endpoint
        have he : (p, b) = (p, chooseBit p) := hinj (Finset.mem_toLeft.mpr hw) (hbit p) rfl
        exact hx p b ha (congrArg Prod.snd he)
      | inr y => exact hno_leaf y hw

private theorem domination_ge : 32 ≤ (graph 5).dominationNumber := by
  obtain ⟨D, hD⟩ := SimpleGraph.exists_isNDominatingSet_dominationNumber (graph 5)
  rw [← hD.card_eq]
  exact domination_card_ge D hD.isDominating

private theorem rainbow_le : rainbowTotalNumber (graph 5) 5 ≤ 62 := by
  rw [← coloring_weight]
  exact (rainbowTotalNumber_isLeast (graph 5) (by decide)).2 ⟨coloring, coloring_valid 5, rfl⟩

private theorem counterexample :
    rainbowTotalNumber (graph 5) 5 < 2 * (graph 5).dominationNumber := by
  have hγ := domination_ge
  have hrt := rainbow_le
  omega

/-- Section 4, Question 1 of Erveš, Kraner Šumenjak and Tepeh. -/
def claim : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℤ),
    5 ≤ k → 2 * G.dominationNumber ≤ rainbowTotalNumber G k.toNat

/-- The depth-five graph has a feasible weight-62 label and domination number at least 32. -/
theorem result : ¬ claim := by
  intro h
  have hbound := h (Vertex 5) (graph 5) 5 (by decide)
  change 2 * (graph 5).dominationNumber ≤ rainbowTotalNumber (graph 5) 5 at hbound
  exact (not_le_of_gt counterexample) hbound

end D5.S3.ConceptDynamics.GraphColoring.RainbowTotalDominationQ1Refutation
