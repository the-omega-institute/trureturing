/- GID: D5/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport
   generality: G
   mirror - B: D5/B/S3/StatisticalMechanics/Potts/StripDefects/HardinSumTwoTransport
   mirror - E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Alternate - column transport and boundary counts for labelled HDA strips. -/

/-
admission_basis: escape - witness
escape_witness: equality of the literal sum - two and equal - colour edge filters on each
oriented strip bond set after the involution. The row - list induction lifts this
local identity to the equality of exact - budget array counts.
-/

import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer

/-! Alternating-column transport for literal three-colour HDA defect counts. -/

namespace D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport

open D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport (stripGraph)
open DefectTransfer (bondDefects defects literalCount)

open private forward from D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport

private def columnBond (k : ℕ) : Fin k ↪ (Fin (k + 1) × Fin (k + 1)) where
  toFun j := (j.castSucc, j.succ)
  inj' := fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)

def horizontal (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  Finset.univ.map (columnBond k)

def diagonals (k : ℕ) : Finset (Fin (k + 1) × Fin (k + 1)) :=
  horizontal k ∪ (horizontal k).map (Equiv.prodComm _ _).toEmbedding

private theorem mem_horizontal {k : ℕ} {a b : Fin (k + 1)} :
    (a, b) ∈ horizontal k ↔ ∃ j : Fin k, a = j.castSucc ∧ b = j.succ := by
  simp only [horizontal, Finset.mem_map, Finset.mem_univ, true_and]
  change (∃ j : Fin k, (j.castSucc, j.succ) = (a, b)) ↔ _
  simp only [Prod.mk.injEq]
  exact exists_congr fun _ => and_congr eq_comm eq_comm

private theorem mem_diagonals {k : ℕ} {a b : Fin (k + 1)} :
    (a, b) ∈ diagonals k ↔
      ∃ j : Fin k, (a = j.castSucc ∧ b = j.succ) ∨ (a = j.succ ∧ b = j.castSucc) := by
  have h : (a, b) ∈ (horizontal k).map (Equiv.prodComm _ _).toEmbedding ↔
      (b, a) ∈ horizontal k := by
    simp
  rw [diagonals, Finset.mem_union, h, mem_horizontal, mem_horizontal, ← exists_or]
  exact exists_congr fun _ => or_congr Iff.rfl and_comm

private theorem forward_bonds {n k : ℕ} {a b : Fin (n + 1) × Fin (k + 1)} :
    forward true n k a b ↔
      (a.1 = b.1 ∧ (a.2, b.2) ∈ horizontal k) ∨
      (∃ i : Fin n, a.1 = i.castSucc ∧ b.1 = i.succ ∧ (a.2, b.2) ∈ diagonals k) := by
  obtain ⟨ai, aj⟩ := a
  obtain ⟨bi, bj⟩ := b
  simp only [forward, ↓reduceIte, Prod.mk.injEq, mem_horizontal, mem_diagonals]
  constructor
  · rintro (⟨i, j, ⟨rfl, ha⟩, rfl, hb⟩ | ⟨i, j, h | h⟩)
    · exact Or.inl ⟨rfl, j, ha, hb⟩
    · exact Or.inr ⟨i, h.1.1, h.2.1, j, Or.inl ⟨h.1.2, h.2.2⟩⟩
    · exact Or.inr ⟨i, h.1.1, h.2.1, j, Or.inr ⟨h.1.2, h.2.2⟩⟩
  · rintro (⟨rfl, j, ha, hb⟩ | ⟨i, ha, hb, j, h | h⟩)
    · exact Or.inl ⟨ai, j, ⟨rfl, ha⟩, rfl, hb⟩
    · exact Or.inr ⟨i, j, Or.inl ⟨⟨ha, h.1⟩, hb, h.2⟩⟩
    · exact Or.inr ⟨i, j, Or.inr ⟨⟨ha, h.1⟩, hb, h.2⟩⟩

private def flipColumn {k : ℕ} (r : Fin k → Fin 3) (j : Fin k) : Fin 3 :=
  if j.val % 2 = 0 then (r j).rev else r j

private theorem flip_column_involutive {k : ℕ} :
    Function.Involutive (@flipColumn k) := by
  intro r
  funext j
  by_cases h : j.val % 2 = 0 <;> simp [flipColumn, h]

private theorem flip_bond {k : ℕ} (r t : Fin k → Fin 3) {a b : Fin k}
    (h : a.val % 2 ≠ b.val % 2) :
    (r a).val + (t b).val = 2 ↔ flipColumn r a = flipColumn t b := by
  have ha := (r a).isLt
  have hb := (t b).isLt
  by_cases he : a.val % 2 = 0
  · have ho : b.val % 2 ≠ 0 := by omega
    simp only [flipColumn, he, ho, ite_true, ite_false, Fin.ext_iff, Fin.val_rev]
    omega
  · have ho : b.val % 2 = 0 := by omega
    simp only [flipColumn, he, ho, ite_true, ite_false, Fin.ext_iff, Fin.val_rev]
    omega

private theorem diagonal_parity {k : ℕ} {a b : Fin (k + 1)} (h : (a, b) ∈ diagonals k) :
    a.val % 2 ≠ b.val % 2 := by
  obtain ⟨j, h | h⟩ := mem_diagonals.mp h <;> obtain ⟨rfl, rfl⟩ := h <;>
    simp only [Fin.val_castSucc, Fin.val_succ] <;> omega

private def sumTwoBonds {k : ℕ} (E : Finset (Fin k × Fin k)) (r t : Fin k → Fin 3) : ℕ :=
  (E.filter fun e => (r e.1).val + (t e.2).val = 2).card

private theorem sum_two_bonds_eq {k : ℕ} (E : Finset (Fin k × Fin k))
    (hE : ∀ e ∈ E, e.1.val % 2 ≠ e.2.val % 2) (r t : Fin k → Fin 3) :
    sumTwoBonds E r t = bondDefects E (flipColumn r) (flipColumn t) := by
  unfold sumTwoBonds bondDefects
  congr 1
  exact Finset.filter_congr fun e he => flip_bond r t (hE e he)

private def tailSumTwo {k : ℕ} : (Fin (k + 1) → Fin 3) → List (Fin (k + 1) → Fin 3) → ℕ
  | _, [] => 0
  | r, t :: ts => sumTwoBonds (diagonals k) r t + sumTwoBonds (horizontal k) t t + tailSumTwo t ts

private theorem horizontal_parity {k : ℕ} (e : Fin (k + 1) × Fin (k + 1))
    (he : e ∈ horizontal k) :
    e.1.val % 2 ≠ e.2.val % 2 :=
  diagonal_parity (Finset.mem_union_left _ he)

private theorem tail_sum_two_eq {k : ℕ} (r : Fin (k + 1) → Fin 3)
    (rs : List (Fin (k + 1) → Fin 3)) :
    tailSumTwo r rs = DefectTransfer.tailDefects (horizontal k) (diagonals k)
      (flipColumn r) (rs.map flipColumn) := by
  induction rs generalizing r with
  | nil => rfl
  | cons t ts ih =>
    simp only [tailSumTwo, List.map_cons, DefectTransfer.tailDefects, ih t]
    rw [sum_two_bonds_eq _ (fun e he => diagonal_parity (a := e.1) (b := e.2) he),
      sum_two_bonds_eq _ horizontal_parity]

private def wordSumTwo {k : ℕ} : List (Fin (k + 1) → Fin 3) → ℕ
  | [] => 0
  | r :: rs => sumTwoBonds (horizontal k) r r + tailSumTwo r rs

/-- The literal number of HDA bonds whose endpoint colours sum to two. -/
def sumTwoDefects {n k : ℕ} (f : Fin (n + 1) × Fin (k + 1) → Fin 3) : ℕ :=
  wordSumTwo (List.ofFn fun i j => f (i, j))

/-- Count labelled arrays with a prescribed number of sum - two bonds. -/
def sumTwoCount (n k d : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (n + 1) × Fin (k + 1) → Fin 3 => sumTwoDefects f = d).card

/-- Count labelled arrays with at most one sum - two bond. -/
def sumTwoAtMostOne (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun f : Fin (n + 1) × Fin (k + 1) → Fin 3 => sumTwoDefects f ≤ 1).card

private def flipArray (n k : ℕ) : Equiv.Perm (Fin (n + 1) × Fin (k + 1) → Fin 3) :=
  let flip (f : Fin (n + 1) × Fin (k + 1) → Fin 3) (v : Fin (n + 1) × Fin (k + 1)) :=
    flipColumn (fun j => f (v.1, j)) v.2
  (show Function.Involutive flip from by
    intro f
    funext v
    exact congrFun (flip_column_involutive (fun j => f (v.1, j))) v.2).toPerm

private theorem sum_two_defects_eq {n k : ℕ} (f : Fin (n + 1) × Fin (k + 1) → Fin 3) :
    sumTwoDefects f = defects (horizontal k) (diagonals k)
      (List.ofFn fun i j => flipArray n k f (i, j)) := by
  unfold sumTwoDefects
  change wordSumTwo (List.ofFn fun i j => f (i, j)) =
    defects (horizontal k) (diagonals k) (List.ofFn fun i => flipColumn (fun j => f (i, j)))
  have hmap : List.ofFn (fun i => flipColumn (fun j => f (i, j))) =
      (List.ofFn (fun i j => f (i, j))).map flipColumn := List.ofFn_comp' _ _
  rw [hmap]
  generalize List.ofFn (fun i j => f (i, j)) = rs
  cases rs with
  | nil => rfl
  | cons r rs =>
    simp only [wordSumTwo, List.map_cons, DefectTransfer.defects, tail_sum_two_eq]
    rw [sum_two_bonds_eq _ horizontal_parity]

private theorem count_transport (n k d : ℕ) :
    sumTwoCount n k d = literalCount (q := 3) (horizontal k) (diagonals k) d (n + 1) := by
  classical
  rw [sumTwoCount, literalCount, ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr ((flipArray n k).subtypeEquiv fun f => by rw [sum_two_defects_eq f])

private theorem at_most_split (n k : ℕ) :
    sumTwoAtMostOne n k = sumTwoCount n k 0 + sumTwoCount n k 1 := by
  let s : Finset (Fin (n + 1) × Fin (k + 1) → Fin 3) :=
    Finset.univ.filter fun f => sumTwoDefects f ≤ 1
  have h0 : (s.filter fun f => sumTwoDefects f = 0) =
      Finset.univ.filter (fun f => sumTwoDefects f = 0) := by
    ext f
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have h1 : (s.filter fun f => ¬ sumTwoDefects f = 0) =
      Finset.univ.filter (fun f => sumTwoDefects f = 1) := by
    ext f
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  simpa only [sumTwoAtMostOne, sumTwoCount, h0, h1, s] using
    (Finset.card_filter_add_card_filter_not (s := s) (fun f => sumTwoDefects f = 0)).symm

private theorem tail_zero_iff {n k : ℕ} (f : Fin (n + 1) → Fin (k + 1) → Fin 3) :
    DefectTransfer.tailDefects (horizontal k) (diagonals k) (f 0) (List.ofFn (Fin.tail f)) = 0 ↔
      ∀ i : Fin n, bondDefects (diagonals k) (f i.castSucc) (f i.succ) = 0 ∧
        bondDefects (horizontal k) (f i.succ) (f i.succ) = 0 := by
  induction n with
  | zero => simp [DefectTransfer.tailDefects]
  | succ n ih =>
    rw [List.ofFn_succ, DefectTransfer.tailDefects, Nat.add_eq_zero_iff, Nat.add_eq_zero_iff,
      Fin.forall_fin_succ]
    have h := ih (Fin.tail f)
    simp only [Fin.tail, Fin.succ_castSucc] at h ⊢
    exact and_congr Iff.rfl h

private theorem defects_zero_iff {n k : ℕ} (f : Fin (n + 1) × Fin (k + 1) → Fin 3) :
    defects (horizontal k) (diagonals k) (List.ofFn fun i j => f (i, j)) = 0 ↔
      ∀ a b, (stripGraph true n k).Adj a b → f a ≠ f b := by
  have hb {E : Finset (Fin (k + 1) × Fin (k + 1))} {r t : Fin (k + 1) → Fin 3} :
      bondDefects E r t = 0 ↔ ∀ e ∈ E, r e.1 ≠ t e.2 := by
    exact Finset.card_filter_eq_zero_iff
  rw [List.ofFn_succ, DefectTransfer.defects, Nat.add_eq_zero_iff]
  change (bondDefects (horizontal k) (fun j => f (0, j)) (fun j => f (0, j)) = 0 ∧
    DefectTransfer.tailDefects (horizontal k) (diagonals k)
      (fun j => f (0, j)) (List.ofFn (Fin.tail fun i j => f (i, j))) = 0) ↔ _
  rw [tail_zero_iff (fun i j => f (i, j))]
  constructor
  · rintro ⟨hfirst, hrows⟩
    have hf (a b : Fin (n + 1) × Fin (k + 1)) (hab : forward true n k a b) : f a ≠ f b := by
      obtain ⟨i, j⟩ := a
      obtain ⟨i',j'⟩ := b
      rcases forward_bonds.mp hab with ⟨hi, hj⟩ | ⟨l, hi, hi', hj⟩
      · change i = i' at hi
        subst i'
        cases i using Fin.cases with
        | zero => exact hb.mp hfirst (j, j') hj
        | succ l => exact hb.mp (hrows l).2 (j, j') hj
      · change i = l.castSucc at hi
        change i' = l.succ at hi'
        subst i
        subst i'
        exact hb.mp (hrows l).1 (j, j') hj
    intro a b hab
    exact hab.elim (hf a b) (fun h => (hf b a h).symm)
  · intro h
    have hh (i : Fin (n + 1)) : bondDefects (horizontal k)
        (fun j => f (i, j)) (fun j => f (i, j)) = 0 := by
      apply hb.mpr
      intro e he
      exact h _ _ (Or.inl (forward_bonds.mpr (Or.inl ⟨rfl, he⟩)))
    refine ⟨hh 0, fun i => ⟨?_, hh i.succ⟩⟩
    apply hb.mpr
    intro e he
    exact h _ _ (Or.inl (forward_bonds.mpr (Or.inr ⟨i, rfl, rfl, he⟩)))

private theorem zero_count (n k : ℕ) :
    literalCount (q := 3) (horizontal k) (diagonals k) 0 (n + 1) =
      Nat.card ((stripGraph true n k).Coloring (Fin 3)) := by
  classical
  rw [literalCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact
    { toFun := fun f => SimpleGraph.Coloring.mk f.val (defects_zero_iff f.val |>.mp f.property _ _)
      invFun := fun c => ⟨c, (defects_zero_iff c).mpr (fun _ _ h => c.valid h)⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => DFunLike.ext _ _ (fun _ => rfl) }

/-- The alternating-column involution preserves each budget. Zero defects give proper colourings. -/
theorem transport (n k : ℕ) :
    (∀ d, sumTwoCount n k d = literalCount (q := 3) (horizontal k) (diagonals k) d (n + 1)) ∧
    sumTwoAtMostOne n k =
      Nat.card ((stripGraph true n k).Coloring (Fin 3)) + sumTwoCount n k 1 := by
  refine ⟨fun d => count_transport n k d, ?_⟩
  rw [at_most_split, count_transport n k 0, zero_count]

section Boundaries

open scoped BigOperators

private theorem width_one_bonds : horizontal 0 = ∅ ∧ diagonals 0 = ∅ := by
  simp [horizontal, diagonals]

private theorem width_one_defects (rs : List (Fin 1 → Fin 3)) : wordSumTwo rs = 0 := by
  have ht (r : Fin 1 → Fin 3) (ts : List (Fin 1 → Fin 3)) : tailSumTwo r ts = 0 := by
    induction ts generalizing r with
    | nil => rfl
    | cons t ts ih => simp [tailSumTwo, sumTwoBonds, width_one_bonds.1, width_one_bonds.2, ih]
  cases rs with
  | nil => rfl
  | cons r rs => simp [wordSumTwo, sumTwoBonds, width_one_bonds.1, ht]

/-- Width one has no HDA bonds. -/
theorem width_one (n : ℕ) : sumTwoCount n 0 1 = 0 ∧ sumTwoAtMostOne n 0 = 3 ^ (n + 1) := by
  have h (f : Fin (n + 1) × Fin 1 → Fin 3) : sumTwoDefects f = 0 := width_one_defects _
  simp [sumTwoCount, sumTwoAtMostOne, h]

private def tailHits : {n : ℕ} → Fin 3 → (Fin n → Fin 3) → ℕ
  | 0, _, _ => 0
  | _+1, p, f => (if p.val + (f 0).val = 2 then 1 else 0) + tailHits (f 0) (Fin.tail f)

private noncomputable def tailSplit (n d : ℕ) (p : Fin 3) :
    {f : Fin (n + 1) → Fin 3 // tailHits p f = d} ≃
      Σ c : Fin 3, {f : Fin n → Fin 3 // (if p.val + c.val = 2 then 1 else 0) + tailHits c f = d} :=
  ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).symm.subtypeEquiv
    (by intro f; rfl)).trans
      (Equiv.subtypeProdEquivSigmaSubtype
        (fun c (f : Fin n → Fin 3) => (if p.val + c.val = 2 then 1 else 0) + tailHits c f = d))

private theorem matchCard : ∀ p : Fin 3,
    (Finset.univ.filter (fun c : Fin 3 => p.val + c.val = 2)).card = 1 := by
  decide +kernel

private theorem missCard : ∀ p : Fin 3,
    (Finset.univ.filter (fun c : Fin 3 => ¬p.val + c.val = 2)).card = 2 := by
  decide +kernel

private theorem tailCounts (n : ℕ) (p : Fin 3) :
    Nat.card {f : Fin n → Fin 3 // tailHits p f = 0} = 2 ^ n ∧
    Nat.card {f : Fin n → Fin 3 // tailHits p f = 1} = n * 2 ^ (n - 1) := by
  classical
  induction n generalizing p with
  | zero => simp [tailHits, Nat.card_eq_fintype_card]
  | succ n ih =>
    have hz (c : Fin 3) :
        Nat.card {f : Fin n → Fin 3 // (if p.val + c.val = 2 then 1 else 0) + tailHits c f = 0} =
          if p.val + c.val = 2 then 0 else 2 ^ n := by
      by_cases h : p.val + c.val = 2
      · simp [h, Nat.card_eq_fintype_card]
      · simpa [h] using (ih c).1
    have ho (c : Fin 3) :
        Nat.card {f : Fin n → Fin 3 // (if p.val + c.val = 2 then 1 else 0) + tailHits c f = 1} =
          if p.val + c.val = 2 then 2 ^ n else n * 2 ^ (n - 1) := by
      by_cases h : p.val + c.val = 2
      · simpa [h] using (ih c).1
      · simpa [h] using (ih c).2
    have hmatch : (Finset.univ.filter (fun c : Fin 3 => p.val + c.val = 2)).card = 1 := matchCard p
    have hmiss : (Finset.univ.filter (fun c : Fin 3 => ¬p.val + c.val = 2)).card = 2 := missCard p
    constructor
    · rw [Nat.card_congr (tailSplit n 0 p), Nat.card_sigma]
      simp_rw [hz]
      simp [Finset.sum_ite, hmiss, pow_succ, Nat.mul_comm]
    · rw [Nat.card_congr (tailSplit n 1 p), Nat.card_sigma]
      simp_rw [ho]
      simp only [Finset.sum_ite, Finset.sum_const, hmiss, hmatch, smul_eq_mul, one_mul]
      cases n with
      | zero => simp
      | succ n => simp only [Nat.add_sub_cancel, pow_succ]; ring

private def rowBad {n : ℕ} (f : Fin (n + 1) → Fin 3) : ℕ :=
  ∑ i : Fin n, if (f i.castSucc).val + (f i.succ).val = 2 then 1 else 0

private theorem rowBad_eq (n : ℕ) (f : Fin (n + 1) → Fin 3) :
    rowBad f = tailHits (f 0) (Fin.tail f) := by
  induction n with
  | zero => simp [rowBad, tailHits]
  | succ n ih =>
    unfold rowBad
    rw [Fin.sum_univ_succ]
    change (if (f 0).val + (f (Fin.succ 0)).val = 2 then 1 else 0) + rowBad (Fin.tail f) = _
    rw [ih]
    rfl

private noncomputable def rowSplit (n d : ℕ) :
    {f : Fin (n + 1) → Fin 3 // rowBad f = d} ≃
      Σ c : Fin 3, {f : Fin n → Fin 3 // tailHits c f = d} :=
  ((Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3)).symm.subtypeEquiv
    (by intro f; change rowBad f = d ↔ tailHits (f 0) (Fin.tail f) = d; rw [rowBad_eq])).trans
      (Equiv.subtypeProdEquivSigmaSubtype (fun c (f : Fin n → Fin 3) => tailHits c f = d))

private theorem rowCounts (n : ℕ) :
    Nat.card {f : Fin (n + 1) → Fin 3 // rowBad f = 0} = 3 * 2 ^ n ∧
    Nat.card {f : Fin (n + 1) → Fin 3 // rowBad f = 1} = 3 * n * 2 ^ (n - 1) := by
  classical
  constructor
  · rw [Nat.card_congr (rowSplit n 0), Nat.card_sigma]
    simp_rw [(tailCounts n _).1]
    simp
  · rw [Nat.card_congr (rowSplit n 1), Nat.card_sigma]
    simp_rw [(tailCounts n _).2]
    simp [Nat.mul_assoc]


private def gridRowEquiv (k : ℕ) : (Fin 1 × Fin (k + 1) → Fin 3) ≃ (Fin (k + 1) → Fin 3) where
  toFun f j := f (0, j)
  invFun f p := f p.2
  left_inv f := by
    funext p
    obtain ⟨i, j⟩ := p
    rw [Subsingleton.elim i (0 : Fin 1)]
  right_inv _ := rfl

private theorem grid_row_defects (k : ℕ) (f : Fin 1 × Fin (k + 1) → Fin 3) :
    sumTwoDefects f = rowBad (gridRowEquiv k f) := by
  change wordSumTwo (List.ofFn fun i j => f (i, j)) = _
  rw [List.ofFn_succ, List.ofFn_zero]
  simp only [wordSumTwo, tailSumTwo, Nat.add_zero]
  unfold sumTwoBonds horizontal rowBad
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_map]
  rfl

private theorem row_exact_budget (k d : ℕ) :
    sumTwoCount 0 k d = Nat.card {f : Fin (k + 1) → Fin 3 // rowBad f = d} := by
  classical
  rw [sumTwoCount, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((gridRowEquiv k).subtypeEquiv fun f => by rw [grid_row_defects])

private theorem grid_exact (k : ℕ) : sumTwoCount 0 k 1 = 3 * k * 2 ^ (k - 1) :=
  (row_exact_budget k 1).trans (rowCounts k).2

private theorem grid_at_most (k : ℕ) : sumTwoAtMostOne 0 k = 3 * 2 ^ k + 3 * k * 2 ^ (k - 1) := by
  rw [at_most_split, row_exact_budget k 0, (rowCounts k).1, grid_exact]

/-- The one - row closed forms at widths at least two. -/
theorem one_row (k : ℕ) :
    sumTwoCount 0 (k + 1) 1 = 3 * (k + 1) * 2 ^ k ∧
    sumTwoAtMostOne 0 (k + 1) = 3 * (k + 3) * 2 ^ k := by
  rw [grid_exact, grid_at_most, Nat.add_sub_cancel, pow_succ]
  exact ⟨rfl, by ring⟩

/-- The one - row recurrence starts at width three, using the width - one boundary. -/
theorem one_row_recurrence (k : ℕ) :
    sumTwoCount 0 (k + 2) 1 = 4 * sumTwoCount 0 (k + 1) 1 - 4 * sumTwoCount 0 k 1 ∧
    sumTwoAtMostOne 0 (k + 2) = 4 * sumTwoAtMostOne 0 (k + 1) - 4 * sumTwoAtMostOne 0 k := by
  have he : sumTwoCount 0 (k + 2) 1 + 4 * sumTwoCount 0 k 1 = 4 * sumTwoCount 0 (k + 1) 1 := by
    simp only [grid_exact]
    cases k with
    | zero => norm_num
    | succ k =>
      simp only [show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 + 1 - 1 = k + 1 by omega,
        Nat.add_sub_cancel, pow_succ]
      ring
  have ha : sumTwoAtMostOne 0 (k + 2) + 4 * sumTwoAtMostOne 0 k =
      4 * sumTwoAtMostOne 0 (k + 1) := by
    simp only [grid_at_most]
    cases k with
    | zero => norm_num
    | succ k =>
      simp only [show k + 1 + 2 - 1 = k + 2 by omega, show k + 1 + 1 - 1 = k + 1 by omega,
        Nat.add_sub_cancel, pow_succ]
      ring
  exact ⟨by omega, by omega⟩

end Boundaries

end D5.S3.StatisticalMechanics.Potts.StripDefects.HardinSumTwoTransport
