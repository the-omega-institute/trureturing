/- GID: D5/S3/Combinatorics/Latin/NearMaximalASMBoundary
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Latin/NearMaximalASMBoundary
   mirror-E: none(waiver:general-existence)
   anchors: []
   utility: none
   digest: Corner deletion matches the exact near-maximal edge fibers of ASMs and ASTs. -/

import D5.S3.Combinatorics.Latin.MaximalASMBoundary

/-!
Four-statistic enumeration on the near-maximal edge slices. The inherited
source fibers retain exact zero boundaries and their finite instances. The boundaries follow
Fischer §8 and Gangl §1; the weights follow Ayyer–Behrend–Fischer §5.4.
The recursion deletes and reinserts the unique extreme top-row one.
admission_basis: escape-witness (#45938, inverse corner deletion and weighted fiber split).
The three public theorems have proof_shape: content, using signed inversion reindexing
and the exact two-summand induction. The frozen maximal-boundary owner supplies the second summand.
-/

namespace D5.S3.Combinatorics.Latin.NearMaximalASMBoundary

open MaximalASMBoundary

open D5.S3.Combinatorics.Latin.AlternatingSignMargins (Signed Alternates)
open scoped BigOperators
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! ## Signed lines and extreme entries -/
private theorem zero_of_nonneg_sum_zero {d : ℕ} (v : Fin d → ℤ)
    (hn : ∀ i, 0 ≤ v i) (hs : (∑ i, v i) = 0) (i : Fin d) : v i = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn i)).mp hs i (Finset.mem_univ i)
private theorem unique_one {d : ℕ} (v : Fin d → ℤ)
    (hn : ∀ i, 0 ≤ v i) (hs : (∑ i, v i) = 1) (c : Fin d) (hc : v c = 1) :
    ∀ j, v j = if j = c then 1 else 0 := by
  classical
  have hle (j : Fin d) : (if j = c then (1 : ℤ) else 0) ≤ v j := by
    split <;> simp_all
  have hsum : (∑ j, (v j - if j = c then 1 else 0)) = 0 := by
    rw [Finset.sum_sub_distrib, hs]
    simp
  intro j
  have := zero_of_nonneg_sum_zero _ (fun j => sub_nonneg.mpr (hle j)) hsum j
  omega
private theorem top_row_unique {n w : ℕ} {A : Grid (n+1) w} (hA : AlternatingRows A)
    (ht : ∀ j, TopOne (fun i => A i j)) (c : Fin w) (hc : A 0 c ≠ 0) :
    ∀ j, A 0 j = if j = c then 1 else 0 := by
  have hpos (j : Fin w) (h : A 0 j ≠ 0) : A 0 j = 1 :=
    ht j 0 ⟨h, by simp⟩
  exact unique_one _ (fun j => by
    by_cases h : A 0 j = 0
    · omega
    · have := hpos j h
      omega) (hA.rowSum 0) c (hpos c hc)
private theorem asm_topOne {n : ℕ} {A : Grid n n} (hA : IsASM A) :
    ∀ j, TopOne (fun i => A i j) :=
  fun j => ((sum_one_iff_endpoints _ (fun i => hA.lines.signed i j)
    (hA.lines.colAlt j)).mp (hA.colSum j)).2.1
private theorem asm_edge_nonneg {n : ℕ} {A : Grid n n} (hA : IsASM A)
    (c : Fin n) (hc : (∀ j, c ≤ j) ∨ (∀ j, j ≤ c)) :
    ∀ i, 0 ≤ A i c := by
  intro i
  by_cases hz : A i c = 0
  · omega
  have hends := (sum_one_iff_endpoints _ (hA.lines.signed i) (hA.lines.rowAlt i)).mp
    (hA.lines.rowSum i)
  rcases hc with hc | hc
  · have := hends.2.1 c ⟨hz, fun j hj => (not_lt_of_ge (hc j) hj).elim⟩
    omega
  · have := hends.2.2 c ⟨hz, fun j hj => (not_lt_of_ge (hc j) hj).elim⟩
    omega
private theorem asm_edge_tail_zero {n : ℕ} {A : Grid (n+1) (n+1)} (hA : IsASM A)
    (c : Fin (n+1)) (hc : (∀ j, c ≤ j) ∨ (∀ j, j ≤ c)) (h : A 0 c = 1) :
    ∀ i : Fin n, A i.succ c = 0 := by
  have hs := hA.colSum c
  rw [columnSum, Fin.sum_univ_succ, h] at hs
  exact zero_of_nonneg_sum_zero _ (fun i => asm_edge_nonneg hA c hc i.succ) (by omega)

/-! ## Deletion, insertion and weights on rectangular arrays -/
private def tailGrid {n w : ℕ} (A : Grid (n+1) w) : Grid n w :=
  fun i j => A i.succ j
private theorem tail_lines {n w : ℕ} {A : Grid (n+1) w} (hA : AlternatingRows A) :
    AlternatingRows (tailGrid A) where
  signed i j := hA.signed i.succ j
  rowAlt i := hA.rowAlt i.succ
  rowSum i := hA.rowSum i.succ
  colAlt j := by
    intro a b hab ha hb hgap
    apply hA.colAlt j a.succ b.succ (by simpa using hab) ha hb
    intro c
    refine Fin.cases (by simp) (fun k hk hk' => ?_) c
    exact hgap k (by simpa using hk) (by simpa using hk')
private def dropCorner {n w W : ℕ} (e : Fin w ↪o Fin W)
    (A : Grid (n+1) W) : Grid n w := crop e (tailGrid A)
private noncomputable def insertCorner {n w W : ℕ} (e : Fin w ↪o Fin W)
    (c : Fin W) (B : Grid n w) : Grid (n+1) W :=
  Fin.cases (fun j => if j = c then 1 else 0) (pad e B)

@[simp] private theorem insert_zero {n w W : ℕ} (e : Fin w ↪o Fin W)
    (c : Fin W) (B : Grid n w) (j : Fin W) :
    insertCorner e c B 0 j = if j = c then 1 else 0 := rfl

@[simp] private theorem insert_succ {n w W : ℕ} (e : Fin w ↪o Fin W)
    (c : Fin W) (B : Grid n w) (i : Fin n) (j : Fin W) :
    insertCorner e c B i.succ j = pad e B i j := rfl
private theorem drop_insert {n w W : ℕ} (e : Fin w ↪o Fin W) (c : Fin W) (B : Grid n w) :
    dropCorner e (insertCorner e c B) = B := crop_pad e B
private theorem insert_drop {n w W : ℕ} (e : Fin w ↪o Fin W) (c : Fin W)
    (A : Grid (n+1) W)
    (ht : ∀ j, A 0 j = if j = c then 1 else 0)
    (hz : ∀ i : Fin n, ∀ j, j ∉ Set.range e → A i.succ j = 0) :
    insertCorner e c (dropCorner e A) = A := by
  funext i j
  refine Fin.cases ?_ (fun k => ?_) i
  · simpa using (ht j).symm
  · rw [insert_succ, dropCorner, pad_crop e (tailGrid A) hz]
    rfl
private theorem drop_lines {n w W : ℕ} (e : Fin w ↪o Fin W) {A : Grid (n+1) W}
    (hA : AlternatingRows A)
    (hz : ∀ i : Fin n, ∀ j, j ∉ Set.range e → A i.succ j = 0) :
    AlternatingRows (dropCorner e A) :=
  (tail_lines hA).crop e hz
private theorem insert_lines {n w W : ℕ} (e : Fin w ↪o Fin W) (c : Fin W)
    (hc : c ∉ Set.range e) {B : Grid n w} (hB : AlternatingRows B) :
    AlternatingRows (insertCorner e c B) := by
  have hpad := hB.pad e
  constructor
  · intro i j
    refine Fin.cases ?_ (fun k => ?_) i
    · simp only [insert_zero]
      split <;> simp [Signed]
    · exact hpad.signed k j
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · intro a b hab ha hb _
      have ha' : a = c := by by_contra h; exact ha (by simp [h])
      have hb' : b = c := by by_contra h; exact hb (by simp [h])
      subst a
      subst b
      exact (lt_irrefl _ hab).elim
    · exact hpad.rowAlt k
  · intro j a b hab ha hb hgap
    by_cases hj : j = c
    · subst j
      have hnz : b ≠ 0 := by
        intro h
        subst b
        exact (not_lt_of_ge (Fin.zero_le a) hab).elim
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hnz
      exact (hb (by simp [pad_outside e B k c hc])).elim
    have hnz : a ≠ 0 := by
      intro h
      subst a
      exact ha (by simp [hj])
    obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr hnz
    have hnz' : b ≠ 0 := by
      intro h
      subst b
      exact (not_lt_of_ge (Fin.zero_le a.succ) hab).elim
    obtain ⟨b, rfl⟩ := Fin.exists_succ_eq.mpr hnz'
    exact hpad.colAlt j a b (by simpa using hab) ha hb
      (fun k hak hkb => hgap k.succ (by simpa using hak) (by simpa using hkb))
  · intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · exact hpad.rowSum k
private theorem minusOnes_tail {n w : ℕ} {A : Grid (n+1) w}
    (c : Fin w) (ht : ∀ j, A 0 j = if j = c then 1 else 0) :
    minusOnes A = minusOnes (tailGrid A) := by
  unfold minusOnes
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ]
  have hz (j : Fin w) : (if A 0 j = -1 then (1 : ℤ) else 0) = 0 := by
    rw [ht]
    split <;> simp
  simp only [hz, Finset.sum_const_zero, zero_add, tailGrid]
  rfl
private theorem inversion_tail {n w : ℕ} {A : Grid (n+1) w}
    (c : Fin w) (ht : ∀ j, A 0 j = if j = c then 1 else 0) :
    inversion A = inversion (tailGrid A) +
      ∑ i : Fin n, ∑ j : Fin w, if j ≤ c then A i.succ j else 0 := by
  classical
  unfold inversion
  simp only [Fintype.sum_prod_type]
  change (∑ i : Fin (n+1), ∑ j : Fin w, ∑ k : Fin (n+1), ∑ h : Fin w,
      if i < k ∧ h ≤ j then A i j * A k h else 0) =
    (∑ i : Fin n, ∑ j : Fin w, ∑ k : Fin n, ∑ h : Fin w,
      if i < k ∧ h ≤ j then A i.succ j * A k.succ h else 0) + _
  rw [Fin.sum_univ_succ]
  have hh (i : Fin n) (j : Fin w) :
      (∑ k : Fin (n+1), ∑ h : Fin w,
        if i.succ < k ∧ h ≤ j then A i.succ j * A k h else 0) =
      ∑ k : Fin n, ∑ h : Fin w, if i < k ∧ h ≤ j then A i.succ j * A k.succ h else 0 := by
    rw [Fin.sum_univ_succ]
    simp
  simp_rw [hh]
  have htop (j : Fin w) :
      (∑ k : Fin (n+1), ∑ h : Fin w,
        if (0 : Fin (n+1)) < k ∧ h ≤ j then A 0 j * A k h else 0) =
      if j = c then ∑ i : Fin n, ∑ h : Fin w, if h ≤ c then A i.succ h else 0 else 0 := by
    rw [Fin.sum_univ_succ]
    simp only [lt_self_iff_false, false_and, ite_false, Finset.sum_const_zero, zero_add,
      Fin.succ_pos, true_and, ht]
    by_cases h : j = c
    · subst j
      simp
    · simp [h]
  simp_rw [htop]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ c), add_comm]
private theorem drop_weights_left {n w W : ℕ} (e : Fin w ↪o Fin W) {A : Grid (n+1) W}
    (c : Fin W) (hc : ∀ j, c ≤ j) (hc' : c ∉ Set.range e)
    (ht : ∀ j, A 0 j = if j = c then 1 else 0)
    (hz : ∀ i : Fin n, ∀ j, j ∉ Set.range e → A i.succ j = 0) :
    minusOnes (dropCorner e A) = minusOnes A ∧
      inversion (dropCorner e A) = inversion A := by
  refine ⟨(minusOnes_crop e (tailGrid A) hz).trans (minusOnes_tail c ht).symm, ?_⟩
  rw [dropCorner, inversion_crop e (tailGrid A) hz, inversion_tail c ht]
  have hzero (i : Fin n) (j : Fin W) :
      (if j ≤ c then A i.succ j else 0) = 0 := by
    split
    · have : j = c := le_antisymm (by assumption) (hc j)
      subst j
      exact hz i c hc'
    · rfl
  simp [hzero]
private theorem drop_weights_right {n w W : ℕ} (e : Fin w ↪o Fin W) {A : Grid (n+1) W}
    (c : Fin W) (hc : ∀ j, j ≤ c)
    (hA : AlternatingRows A)
    (ht : ∀ j, A 0 j = if j = c then 1 else 0)
    (hz : ∀ i : Fin n, ∀ j, j ∉ Set.range e → A i.succ j = 0) :
    minusOnes (dropCorner e A) = minusOnes A ∧
      inversion (dropCorner e A) = inversion A - n := by
  refine ⟨(minusOnes_crop e (tailGrid A) hz).trans (minusOnes_tail c ht).symm, ?_⟩
  rw [dropCorner, inversion_crop e (tailGrid A) hz, inversion_tail c ht]
  simp [hc, hA.rowSum]

/-! ## Extreme corners and retained column embeddings -/
private def corner (right : Bool) (w : ℕ) : Fin (w+1) :=
  if right then Fin.last w else 0
private theorem corner_val (right : Bool) (w : ℕ) :
    (corner right w).val = if right then w else 0 := by
  cases right <;> rfl
private def asmEmb (right : Bool) (n : ℕ) : Fin n ↪o Fin (n+1) :=
  OrderEmbedding.ofStrictMono
    (fun j => ⟨j.val + if right then 0 else 1, by
      have := j.isLt
      cases right <;> simp⟩)
    (fun _ _ h => Nat.add_lt_add_right h _)

@[simp] private theorem asmEmb_val (right : Bool) (n : ℕ) (j : Fin n) :
    (asmEmb right n j).val = j.val + if right then 0 else 1 := rfl
private theorem asmEmb_outside (right : Bool) (n : ℕ) (j : Fin (n+1)) :
    j ∉ Set.range (asmEmb right n) ↔ j = corner right n := by
  have h := j.isLt
  constructor
  · intro hj
    by_contra hne
    apply hj
    have hne' : j.val ≠ (corner right n).val := fun h => hne (Fin.ext h)
    rw [corner_val] at hne'
    refine ⟨⟨j.val - (if right then 0 else 1), ?_⟩, Fin.ext ?_⟩
    · cases right
      · change j.val - 1 < n
        change j.val ≠ 0 at hne'
        omega
      · change j.val - 0 < n
        change j.val ≠ n at hne'
        omega
    · rw [asmEmb_val]
      cases right
      · change j.val - 1 + 1 = j.val
        change j.val ≠ 0 at hne'
        omega
      · change j.val - 0 + 0 = j.val
        omega
  · rintro rfl ⟨k, hk⟩
    have heq := congrArg Fin.val hk
    have := k.isLt
    simp only [asmEmb_val, corner_val] at heq
    cases right <;> simp_all [corner_val]
    all_goals omega
private theorem width_succ (n : ℕ) : width (n+1) = 2*n+1 := by
  unfold width
  omega
private def astCorner (right : Bool) (n : ℕ) : Fin (width (n+1)) :=
  ⟨if right then 2*n else 0, by rw [width_succ]; cases right <;> simp⟩

@[simp] private theorem astCorner_val (right : Bool) (n : ℕ) :
    (astCorner right n).val = if right then 2*n else 0 := rfl
private def astEmb (n : ℕ) : Fin (width n) ↪o Fin (width (n+1)) :=
  OrderEmbedding.ofStrictMono
    (fun j => ⟨j.val+1, by have := j.isLt; unfold width at *; omega⟩)
    (fun _ _ h => Nat.add_lt_add_right h 1)

@[simp] private theorem astEmb_val (n : ℕ) (j : Fin (width n)) :
    (astEmb n j).val = j.val+1 := rfl
private theorem astEmb_outside {n : ℕ} (hn : 1 ≤ n) (j : Fin (width (n+1))) :
    j ∉ Set.range (astEmb n) ↔ j.val = 0 ∨ j.val = 2*n := by
  have h : j.val < 2*n+1 := by have := j.isLt; unfold width at this; omega
  constructor
  · intro hj
    by_contra! hne
    apply hj
    refine ⟨⟨j.val-1, ?_⟩, Fin.ext ?_⟩
    · unfold width
      omega
    · simp only [astEmb_val]
      omega
  · rintro h ⟨k, hk⟩
    have heq := congrArg Fin.val hk
    have hk' := k.isLt
    unfold width at hk'
    simp only [astEmb_val] at heq
    omega
private theorem astCorner_outside {n : ℕ} (hn : 1 ≤ n) (right : Bool) :
    astCorner right n ∉ Set.range (astEmb n) := by
  rw [astEmb_outside hn, astCorner_val]
  cases right <;> simp
private theorem ast_tail_zero {n : ℕ} (hn : 1 ≤ n) {T : Grid (n+1) (width (n+1))}
    (hT : IsAST T) (i : Fin n) (j : Fin (width (n+1)))
    (hj : j ∉ Set.range (astEmb n)) : T i.succ j = 0 := by
  apply hT.support
  rw [astEmb_outside hn] at hj
  simp only [InTriangle, width_succ, Fin.val_succ]
  omega

/-! ## Source conditions under deletion and insertion -/
def ASMEdge {n : ℕ} (right : Bool) (A : Grid n n) (l : ℕ) : Prop :=
  if right then ASMRight A l else ASMLeft A l
def ASTEdge {n : ℕ} (right : Bool) (T : Grid n (width n)) (l : ℕ) : Prop :=
  if right then ASTRight T l else ASTLeft T l
private theorem asm_edge_zero_iff {n : ℕ} (right : Bool) (A : Grid (n+1) (n+1)) :
    ASMEdge right A 1 ↔ A 0 (corner right n) = 0 := by
  cases right
  · change ASMLeft A 1 ↔ A 0 0 = 0
    constructor
    · intro h
      exact h 0 0 (by simp)
    · intro h i j hij
      have hi : i = 0 := Fin.ext (by change i.val = 0; omega)
      have hj : j = 0 := Fin.ext (by change j.val = 0; omega)
      simpa [hi, hj] using h
  · change ASMRight A 1 ↔ A 0 (Fin.last n) = 0
    constructor
    · intro h
      exact h 0 (Fin.last n) (by simp)
    · intro h i j hij
      have hi : i = 0 := Fin.ext (by change i.val = 0; have := j.isLt; omega)
      have hj : j = Fin.last n := Fin.ext (by change j.val = n; have := j.isLt; omega)
      simpa [hi, hj] using h
private theorem ast_edge_zero_iff {n : ℕ} (right : Bool)
    (hn : 1 ≤ n) {T : Grid (n+1) (width (n+1))} (hT : IsAST T) :
    ASTEdge right T 1 ↔ T 0 (astCorner right n) = 0 := by
  have hz (i : Fin n) : T i.succ (astCorner right n) = 0 :=
    ast_tail_zero hn hT i _ (astCorner_outside hn right)
  have heq (j : Fin (width (n+1))) :
      (if right then width (n+1) ≤ j.val + 1 else j.val < 1) ↔ j = astCorner right n := by
    have hlt : j.val < 2*n+1 := by have := j.isLt; unfold width at this; omega
    cases right
    · simp only [Bool.false_eq_true, ite_false, Fin.ext_iff, astCorner_val]
      omega
    · simp only [ite_true, width_succ, Fin.ext_iff, astCorner_val]
      omega
  have hiff : ASTEdge right T 1 ↔ ∀ i, T i (astCorner right n) = 0 := by
    cases right
    · change (∀ i j, j.val < 1 → T i j = 0) ↔ _
      simp only [Bool.false_eq_true, ite_false] at heq
      constructor
      · intro h i
        exact h i _ ((heq _).mpr rfl)
      · intro h i j hj
        rw [(heq j).mp hj]
        exact h i
    · change (∀ i j, width (n+1) ≤ j.val+1 → T i j = 0) ↔ _
      simp only [ite_true] at heq
      constructor
      · intro h i
        exact h i _ ((heq _).mpr rfl)
      · intro h i j hj
        rw [(heq j).mp hj]
        exact h i
  rw [hiff]
  exact ⟨fun h => h 0, fun h i => Fin.cases h hz i⟩
private theorem asm_corner_nonzero {n : ℕ} (right : Bool) {A : Grid (n+1) (n+1)}
    (h : ExactSize (ASMEdge right A) 0) : A 0 (corner right n) ≠ 0 := by
  intro hz
  have := h.2 1 ((asm_edge_zero_iff right A).mpr hz)
  omega
private theorem ast_corner_nonzero {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {T : Grid (n+1) (width (n+1))} (hT : IsAST T)
    (h : ExactSize (ASTEdge right T) 0) : T 0 (astCorner right n) ≠ 0 := by
  intro hz
  have := h.2 1 ((ast_edge_zero_iff right hn hT).mpr hz)
  omega
private theorem asm_corner_top {n : ℕ} (right : Bool) {A : Grid (n+1) (n+1)}
    (hA : IsASM A) (h : ExactSize (ASMEdge right A) 0) :
    ∀ j, A 0 j = if j = corner right n then 1 else 0 :=
  top_row_unique hA.lines (asm_topOne hA) _ (asm_corner_nonzero right h)
private theorem ast_corner_top {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {T : Grid (n+1) (width (n+1))} (hT : IsAST T)
    (h : ExactSize (ASTEdge right T) 0) :
    ∀ j, T 0 j = if j = astCorner right n then 1 else 0 :=
  top_row_unique hT.lines hT.topOne _ (ast_corner_nonzero right hn hT h)
private theorem asm_tail_zero {n : ℕ} (right : Bool) {A : Grid (n+1) (n+1)}
    (hA : IsASM A) (h : ExactSize (ASMEdge right A) 0)
    (i : Fin n) (j : Fin (n+1)) (hj : j ∉ Set.range (asmEmb right n)) :
    A i.succ j = 0 := by
  rw [asmEmb_outside] at hj
  subst j
  apply asm_edge_tail_zero hA _ ?_ (by simp [asm_corner_top right hA h]) i
  cases right
  · exact Or.inl (fun _ => Fin.zero_le _)
  · exact Or.inr (fun _ => Fin.le_last _)

private theorem asmCorner_outside (right : Bool) (n : ℕ) :
    corner right n ∉ Set.range (asmEmb right n) :=
  (asmEmb_outside right n _).mpr rfl
private theorem drop_asm {n : ℕ} (right : Bool) {A : Grid (n+1) (n+1)}
    (hA : IsASM A) (h : ExactSize (ASMEdge right A) 0) :
    IsASM (dropCorner (asmEmb right n) A) := by
  refine ⟨drop_lines _ hA.lines (asm_tail_zero right hA h), ?_⟩
  intro j
  have hne : asmEmb right n j ≠ corner right n := by
    intro heq
    exact asmCorner_outside right n ⟨j, heq⟩
  -- The first-row entry of every retained column is zero.
  have hz : A 0 (asmEmb right n j) = 0 := by simp [asm_corner_top right hA h, hne]
  have hs := hA.colSum (asmEmb right n j)
  rw [columnSum, Fin.sum_univ_succ, hz, zero_add] at hs
  exact hs
private theorem insert_asm {n : ℕ} (right : Bool) {B : Grid n n} (hB : IsASM B) :
    IsASM (insertCorner (asmEmb right n) (corner right n) B) := by
  let e := asmEmb right n
  let c := corner right n
  refine ⟨insert_lines e c (asmCorner_outside right n) hB.lines, ?_⟩
  intro j
  rw [columnSum, Fin.sum_univ_succ]
  change (if j = c then 1 else 0) + columnSum (pad e B) j = 1
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    have hne : e k ≠ c := fun h => asmCorner_outside right n ⟨k, h⟩
    simp [hne, hB.colSum]
  · have heq : j = c := (asmEmb_outside right n j).mp hj
    subst j
    simp [columnSum_pad_outside e B c (asmCorner_outside right n)]
private theorem drop_ast {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {T : Grid (n+1) (width (n+1))} (hT : IsAST T) (h : ExactSize (ASTEdge right T) 0) :
    IsAST (dropCorner (astEmb n) T) := by
  apply (isAST_iff_source _).mpr
  refine ⟨drop_lines _ hT.lines (ast_tail_zero hn hT), ?_, ?_⟩
  · intro i j hj
    apply hT.support
    have hi := i.isLt
    have hj' := j.isLt
    simp only [InTriangle, Fin.val_succ, astEmb_val, width_succ]
    unfold InTriangle width at hj
    omega
  · intro j i hi
    apply hT.topOne (astEmb n j) i.succ
    refine ⟨hi.1, ?_⟩
    intro k hki
    refine Fin.cases ?_ (fun a ha => ?_) k hki
    · have hne : astEmb n j ≠ astCorner right n := by
        intro hj
        exact astCorner_outside hn right ⟨j, hj⟩
      simp [ast_corner_top right hn hT h, hne]
    · exact hi.2 a (by simpa using ha)
private theorem insert_ast {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {B : Grid n (width n)} (hB : IsAST B) :
    IsAST (insertCorner (astEmb n) (astCorner right n) B) := by
  let e := astEmb n
  let c := astCorner right n
  apply (isAST_iff_source _).mpr
  refine ⟨insert_lines e c (astCorner_outside hn right) hB.lines, ?_, ?_⟩
  · intro i j h
    refine Fin.cases ?_ (fun k hk => ?_) i h
    · intro hz
      exact (hz ⟨Nat.zero_le _, by simp⟩).elim
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hj
        rw [insert_succ, pad_inside]
        apply hB.support
        intro ha
        apply hk
        change InTriangle k.succ (astEmb n a)
        simp only [InTriangle, Fin.val_succ, astEmb_val, width_succ]
        unfold InTriangle width at ha
        omega
      · exact pad_outside e B k j hj
  · intro j i hi
    by_cases hj : j ∈ Set.range e
    · obtain ⟨a, rfl⟩ := hj
      have hne : e a ≠ astCorner right n := fun h => astCorner_outside hn right ⟨a, h⟩
      have hnonzero : i ≠ 0 := by
        intro heq
        subst i
        exact hi.1 (by simp [hne])
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hnonzero
      change insertCorner (astEmb n) (astCorner right n) B k.succ (astEmb n a) = 1
      rw [insert_succ, pad_inside]
      apply hB.topOne a k
      refine ⟨?_, ?_⟩
      · have he := hi.1
        change insertCorner (astEmb n) (astCorner right n) B k.succ (astEmb n a) ≠ 0 at he
        simpa only [insert_succ, pad_inside] using he
      · intro b hb
        have he := hi.2 b.succ (by simpa using hb)
        change insertCorner (astEmb n) (astCorner right n) B b.succ (astEmb n a) = 0 at he
        simpa only [insert_succ, pad_inside] using he
    · refine Fin.cases ?_ (fun k hk => ?_) i hi
      · intro hfirst
        have hne := hfirst.1
        change insertCorner (astEmb n) (astCorner right n) B 0 j ≠ 0 at hne
        change insertCorner (astEmb n) (astCorner right n) B 0 j = 1
        rw [insert_zero] at hne ⊢
        split <;> simp_all
      · exact (hk.1 (pad_outside e B k j hj)).elim

/-! ## Exact margins under insertion -/
private def asmZeroCell (right : Bool) (n i j s : ℕ) : Prop :=
  if right then n+i ≤ j+s else i+j < s
private def astZeroCell (right : Bool) (n j s : ℕ) : Prop :=
  if right then width n ≤ j+s else j < s
private theorem asmEdge_cells {n : ℕ} (right : Bool) (A : Grid n n) (s : ℕ) :
    ASMEdge right A s ↔ ∀ i j : Fin n, asmZeroCell right n i.val j.val s → A i j = 0 := by
  cases right <;> rfl
private theorem astEdge_cells {n : ℕ} (right : Bool) (T : Grid n (width n)) (s : ℕ) :
    ASTEdge right T s ↔ ∀ (i : Fin n) (j : Fin (width n)),
      astZeroCell right n j.val s → T i j = 0 := by
  cases right <;> rfl
private theorem asm_edge_antitone {n : ℕ} (right : Bool) (A : Grid n n) :
    Antitone (ASMEdge right A) := by
  intro a b hab hb
  rw [asmEdge_cells] at hb ⊢
  intro i j hij
  apply hb
  cases right <;> simp only [asmZeroCell, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
private theorem ast_edge_antitone {n : ℕ} (right : Bool) (T : Grid n (width n)) :
    Antitone (ASTEdge right T) := by
  intro a b hab hb
  rw [astEdge_cells] at hb ⊢
  intro i j hij
  apply hb
  cases right <;> simp only [astZeroCell, Bool.false_eq_true, ite_false, ite_true] at * <;> omega
private theorem asm_edge_zero {n : ℕ} (right : Bool) (A : Grid n n) :
    ASMEdge right A 0 := by
  rw [asmEdge_cells]
  intro i j hz
  have := j.isLt
  cases right <;> simp only [asmZeroCell, Bool.false_eq_true, ite_false, ite_true] at hz <;> omega
private theorem ast_edge_zero {n : ℕ} (right : Bool) (T : Grid n (width n)) :
    ASTEdge right T 0 := by
  rw [astEdge_cells]
  intro i j hz
  have := j.isLt
  cases right <;> simp only [astZeroCell, Bool.false_eq_true, ite_false, ite_true] at hz <;> omega
private theorem exact_iff {p : ℕ → Prop} (hp : Antitone p) (s : ℕ) :
    ExactSize p s ↔ p s ∧ ¬ p (s+1) := by
  constructor
  · rintro ⟨hs, hmax⟩
    exact ⟨hs, fun h => by have := hmax (s+1) h; omega⟩
  · rintro ⟨hs, hnext⟩
    refine ⟨hs, fun t ht => ?_⟩
    by_contra! hn
    exact hnext (hp (by omega : s+1 ≤ t) ht)
private theorem asm_insert_exact_edge {n : ℕ} (right : Bool) (B : Grid n n) :
    ExactSize (ASMEdge right (insertCorner (asmEmb right n) (corner right n) B)) 0 := by
  rw [exact_iff (asm_edge_antitone _ _), asm_edge_zero_iff]
  exact ⟨asm_edge_zero _ _, by simp⟩
private theorem ast_insert_exact_edge {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {B : Grid n (width n)} (hB : IsAST B) :
    ExactSize (ASTEdge right (insertCorner (astEmb n) (astCorner right n) B)) 0 := by
  rw [exact_iff (ast_edge_antitone _ _), ast_edge_zero_iff right hn (insert_ast right hn hB)]
  exact ⟨ast_edge_zero _ _, by simp⟩
private theorem asm_insert_opp {n s : ℕ} (right : Bool) (hs : s < n) (B : Grid n n) :
    ASMEdge (!right) (insertCorner (asmEmb right n) (corner right n) B) (s+1) ↔
      ASMEdge (!right) B s := by
  let e := asmEmb right n
  let c := corner right n
  have hcell (i j : Fin n) :
      asmZeroCell (!right) (n+1) i.succ.val (e j).val (s+1) ↔
        asmZeroCell (!right) n i.val j.val s := by
    change asmZeroCell (!right) (n+1) (i.val+1) (j.val + if right then 0 else 1) (s+1) ↔ _
    cases right <;> simp [asmZeroCell] <;> omega
  have hcorner : ¬ asmZeroCell (!right) (n+1) 0 c.val (s+1) := by
    change ¬ asmZeroCell (!right) (n+1) 0 (corner right n).val (s+1)
    rw [corner_val]
    cases right <;> simp [asmZeroCell] <;> omega
  rw [asmEdge_cells, asmEdge_cells]
  constructor
  · intro h i j hij
    have he := h i.succ (e j) ((hcell i j).mpr hij)
    change insertCorner e c B i.succ (e j) = 0 at he
    simpa only [insert_succ, pad_inside] using he
  · intro h i j hij
    change insertCorner e c B i j = 0
    refine Fin.cases ?_ (fun k hk => ?_) i hij
    · intro hz
      rw [insert_zero]
      split
      · rename_i he
        subst j
        exact (hcorner hz).elim
      · rfl
    · by_cases hj : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hj
        rw [insert_succ, pad_inside]
        exact h k a ((hcell k a).mp hk)
      · exact pad_outside e B k j hj
private theorem ast_insert_opp {n s : ℕ} (right : Bool) (hn : 1 ≤ n) (hs : s < n)
    (B : Grid n (width n)) :
    ASTEdge (!right) (insertCorner (astEmb n) (astCorner right n) B) (s+1) ↔
      ASTEdge (!right) B s := by
  let e := astEmb n
  let c := astCorner right n
  have hcell (j : Fin (width n)) :
      astZeroCell (!right) (n+1) (e j).val (s+1) ↔
        astZeroCell (!right) n j.val s := by
    change astZeroCell (!right) (n+1) (j.val+1) (s+1) ↔ _
    cases right <;> simp [astZeroCell, width]
    all_goals omega
  have hcorner : ¬ astZeroCell (!right) (n+1) c.val (s+1) := by
    change ¬ astZeroCell (!right) (n+1) (astCorner right n).val (s+1)
    rw [astCorner_val]
    cases right <;> simp [astZeroCell, width_succ] <;> omega
  rw [astEdge_cells, astEdge_cells]
  constructor
  · intro h i j hij
    have he := h i.succ (e j) ((hcell j).mpr hij)
    change insertCorner e c B i.succ (e j) = 0 at he
    simpa only [insert_succ, pad_inside] using he
  · intro h i j hj
    change insertCorner e c B i j = 0
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [insert_zero]
      split
      · rename_i he
        subst j
        exact (hcorner hj).elim
      · rfl
    · by_cases he : j ∈ Set.range e
      · obtain ⟨a, rfl⟩ := he
        rw [insert_succ, pad_inside]
        exact h k a ((hcell a).mp hj)
      · exact pad_outside e B k j he
private theorem asm_insert_exact_opp {n s : ℕ} (right : Bool) (hs : s+1 < n)
    (B : Grid n n) :
    ExactSize (ASMEdge (!right) (insertCorner (asmEmb right n) (corner right n) B)) (s+1) ↔
      ExactSize (ASMEdge (!right) B) s := by
  rw [exact_iff (asm_edge_antitone _ _), exact_iff (asm_edge_antitone _ _),
    asm_insert_opp right (by omega : s < n), asm_insert_opp right hs]
private theorem ast_insert_exact_opp {n s : ℕ} (right : Bool) (hn : 1 ≤ n) (hs : s+1 < n)
    (B : Grid n (width n)) :
    ExactSize (ASTEdge (!right) (insertCorner (astEmb n) (astCorner right n) B)) (s+1) ↔
      ExactSize (ASTEdge (!right) B) s := by
  rw [exact_iff (ast_edge_antitone _ _), exact_iff (ast_edge_antitone _ _),
    ast_insert_opp right hn (by omega : s < n), ast_insert_opp right hn hs]

/-! ## Bounds on the remaining margins -/
private theorem asm_margins_bound {n l r : ℕ} (hn : 1 ≤ n) (hlr : n ≤ l+r)
    {A : Grid n n} (hA : IsASM A) (hl : ASMLeft A l) (hr : ASMRight A r) : False := by
  let i : Fin n := ⟨0, by omega⟩
  have hz (j : Fin n) : A i j = 0 := by
    by_cases hj : j.val < l
    · exact hl i j (by change 0+j.val < l; omega)
    · exact hr i j (by change n+0 ≤ j.val+r; omega)
  have hsum := hA.lines.rowSum i
  simp [hz] at hsum
private theorem ast_margins_bound {n l r : ℕ} (hn : 1 ≤ n) (hlr : l+r = n)
    {T : Grid n (width n)} (hT : IsAST T) (hl : ASTLeft T l) (hr : ASTRight T r) : False := by
  let e : Fin (n-1) ↪o Fin (width n) :=
    OrderEmbedding.ofStrictMono
      (fun j => ⟨l+j.val, by have := j.isLt; unfold width; omega⟩)
      (fun _ _ h => Nat.add_lt_add_left h l)
  have ev (j : Fin (n-1)) : (e j).val = l+j.val := rfl
  have hz (i : Fin n) (j : Fin (width n)) (hj : j ∉ Set.range e) : T i j = 0 := by
    by_cases hL : j.val < l
    · exact hl i j hL
    by_cases hR : width n ≤ j.val + r
    · exact hr i j hR
    exfalso
    apply hj
    refine ⟨⟨j.val-l, by unfold width at hR; omega⟩, Fin.ext ?_⟩
    rw [ev]
    change l + (j.val-l) = j.val
    omega
  have hlines := hT.lines.crop e hz
  have htotal : (∑ j : Fin (n-1), columnSum (crop e T) j) = (n : ℤ) := by
    unfold columnSum
    rw [Finset.sum_comm]
    simp [hlines.rowSum]
  have hcol (j : Fin (n-1)) : columnSum (crop e T) j ≤ 1 := by
    rw [columnSum_crop]
    rcases hT.colSum (e j) with h | h <;> omega
  have hle : (∑ j : Fin (n-1), columnSum (crop e T) j) ≤
      ∑ _ : Fin (n-1), (1 : ℤ) :=
    Finset.sum_le_sum (fun j _ => hcol j)
  rw [htotal] at hle
  simp at hle
  omega
private theorem asm_opp_not_two {n : ℕ} (right : Bool) (hn : 2 ≤ n)
    {A : Grid n n} (hA : IsASM A) (hopp : ASMEdge (!right) A (n-2)) :
    ¬ ASMEdge right A 2 := by
  intro h
  cases right
  · exact asm_margins_bound (by omega) (by omega : n ≤ 2+(n-2)) hA h hopp
  · exact asm_margins_bound (by omega) (by omega : n ≤ n-2+2) hA hopp h
private theorem ast_opp_not_two {n : ℕ} (right : Bool) (hn : 2 ≤ n)
    {T : Grid n (width n)} (hT : IsAST T) (hopp : ASTEdge (!right) T (n-2)) :
    ¬ ASTEdge right T 2 := by
  intro h
  cases right
  · exact ast_margins_bound (by omega) (by omega : 2+(n-2)=n) hT h hopp
  · exact ast_margins_bound (by omega) (by omega : n-2+2=n) hT hopp h

/-! ## Weighted fibers and change of order -/
private abbrev ASMOrientedFiber (right : Bool) (n l r : ℕ) (m k : ℤ) :=
  ASMFiber n (if right then r else l) (if right then l else r) m k
private abbrev ASTOrientedFiber (right : Bool) (n l r : ℕ) (m k : ℤ) :=
  ASTFiber n (if right then r else l) (if right then l else r) m k
private theorem asmOriented_data {right : Bool} {n l r : ℕ} {m k : ℤ}
    (A : ASMOrientedFiber right n l r m k) :
    IsASM A.val.val ∧ ExactSize (ASMEdge right A.val.val) l ∧
      ExactSize (ASMEdge (!right) A.val.val) r ∧
      minusOnes A.val.val = m ∧ inversion A.val.val = k := by
  cases right
  · exact ⟨A.val.property.1, A.val.property.2.1, A.val.property.2.2, A.property⟩
  · exact ⟨A.val.property.1, A.val.property.2.2, A.val.property.2.1, A.property⟩
private theorem astOriented_data {right : Bool} {n l r : ℕ} {m k : ℤ}
    (T : ASTOrientedFiber right n l r m k) :
    IsAST T.val.val ∧ ExactSize (ASTEdge right T.val.val) l ∧
      ExactSize (ASTEdge (!right) T.val.val) r ∧
      triangleMinusOnes T.val.val = m ∧ triangleInversion T.val.val = k := by
  cases right
  · exact ⟨T.val.property.1, T.val.property.2.1, T.val.property.2.2, T.property⟩
  · exact ⟨T.val.property.1, T.val.property.2.2, T.val.property.2.1, T.property⟩
private def asmOriented_mk {right : Bool} {n l r : ℕ} {m k : ℤ}
    (A : Grid n n) (hA : IsASM A) (hl : ExactSize (ASMEdge right A) l)
    (hr : ExactSize (ASMEdge (!right) A) r) (hm : minusOnes A = m) (hk : inversion A = k) :
    ASMOrientedFiber right n l r m k :=
  ⟨⟨A, hA, by cases right <;> first | exact ⟨hl, hr⟩ | exact ⟨hr, hl⟩⟩, hm, hk⟩
private def astOriented_mk {right : Bool} {n l r : ℕ} {m k : ℤ}
    (T : Grid n (width n)) (hT : IsAST T) (hl : ExactSize (ASTEdge right T) l)
    (hr : ExactSize (ASTEdge (!right) T) r)
    (hm : triangleMinusOnes T = m) (hk : triangleInversion T = k) :
    ASTOrientedFiber right n l r m k :=
  ⟨⟨T, hT, by cases right <;> first | exact ⟨hl, hr⟩ | exact ⟨hr, hl⟩⟩, hm, hk⟩
private def ASMOppFiber (right : Bool) (n r : ℕ) (m k : ℤ) :=
  {A : Grid n n // IsASM A ∧ ExactSize (ASMEdge (!right) A) r ∧
    minusOnes A = m ∧ inversion A = k}
private def ASTOppFiber (right : Bool) (n r : ℕ) (m k : ℤ) :=
  {T : Grid n (width n) // IsAST T ∧ ExactSize (ASTEdge (!right) T) r ∧
    triangleMinusOnes T = m ∧ triangleInversion T = k}
def shift (right : Bool) (n : ℕ) : ℤ := if right then n else 0

def deleteASMCorner {n : ℕ} (right : Bool) (A : Grid (n+1) (n+1)) : Grid n n :=
  dropCorner (asmEmb right n) A

def deleteASTCorner {n : ℕ} (T : Grid (n+1) (width (n+1))) : Grid n (width n) :=
  dropCorner (astEmb n) T

theorem asm_delete_corner {n : ℕ} (right : Bool) {A : Grid (n+1) (n+1)}
    (hA : IsASM A) (h : ExactSize (ASMEdge right A) 0) :
    IsASM (deleteASMCorner right A) ∧
    minusOnes (deleteASMCorner right A) = minusOnes A ∧
    inversion (deleteASMCorner right A) = inversion A - shift right n := by
  refine ⟨drop_asm right hA h, ?_⟩
  cases right
  · have hw := drop_weights_left (asmEmb false n) (corner false n) (fun j => Fin.zero_le j)
      (asmCorner_outside false n) (asm_corner_top false hA h) (asm_tail_zero false hA h)
    simpa [shift, deleteASMCorner] using hw
  · exact drop_weights_right _ (corner true n) (fun j => Fin.le_last j)
      hA.lines (asm_corner_top true hA h) (asm_tail_zero true hA h)
theorem ast_delete_corner {n : ℕ} (right : Bool) (hn : 1 ≤ n)
    {T : Grid (n+1) (width (n+1))} (hT : IsAST T) (h : ExactSize (ASTEdge right T) 0) :
    IsAST (deleteASTCorner T) ∧
    triangleMinusOnes (deleteASTCorner T) = triangleMinusOnes T ∧
    triangleInversion (deleteASTCorner T) = triangleInversion T - shift right n := by
  have hdrop := drop_ast right hn hT h
  refine ⟨hdrop, ?_⟩
  unfold deleteASTCorner
  rw [triangleMinusOnes_eq hdrop.support, triangleMinusOnes_eq hT.support,
    triangleInversion_eq hdrop.support, triangleInversion_eq hT.support]
  cases right
  · have hc (j : Fin (width (n+1))) : astCorner false n ≤ j := by
      change (astCorner false n).val ≤ j.val
      exact Nat.zero_le _
    have hw := drop_weights_left (astEmb n) (astCorner false n) hc
      (astCorner_outside hn false) (ast_corner_top false hn hT h) (ast_tail_zero hn hT)
    simpa [shift] using hw
  · have hc (j : Fin (width (n+1))) : j ≤ astCorner true n := by
      change j.val ≤ 2*n
      have := j.isLt
      unfold width at this
      omega
    exact drop_weights_right _ (astCorner true n) hc hT.lines
      (ast_corner_top true hn hT h) (ast_tail_zero hn hT)

/-! ## Fiber equivalences and the induction -/
/-- Deletion of the forced matrix corner, with the opposite boundary still exact. -/
private noncomputable def asmCornerEquiv (right : Bool) (d : ℕ) (m k : ℤ) :
    ASMOrientedFiber right (d+3) 0 (d+1) m k ≃
      ASMOppFiber right (d+2) d m (k - shift right (d+2)) where
  toFun A := by
    obtain ⟨hA, hl, hr, hm, hk⟩ := asmOriented_data (right := right) (l := 0) (r := d+1) A
    let B := deleteASMCorner right A.val.val
    have hinv : insertCorner (asmEmb right (d+2)) (corner right (d+2)) B = A.val.val :=
      insert_drop _ _ _ (asm_corner_top right hA hl) (asm_tail_zero right hA hl)
    have hr' : ExactSize (ASMEdge (!right) B) d :=
      (asm_insert_exact_opp right (by omega : d+1 < d+2) B).mp (by rw [hinv]; exact hr)
    obtain ⟨hB, hm', hk'⟩ := asm_delete_corner right hA hl
    exact ⟨B, hB, hr', hm'.trans hm, hk'.trans (by rw [hk])⟩
  invFun B := by
    let A := insertCorner (asmEmb right (d+2)) (corner right (d+2)) B.val
    have hA : IsASM A := insert_asm right B.property.1
    have hl : ExactSize (ASMEdge right A) 0 := asm_insert_exact_edge right B.val
    have hr : ExactSize (ASMEdge (!right) A) (d+1) :=
      (asm_insert_exact_opp right (by omega : d+1 < d+2) B.val).mpr B.property.2.1
    obtain ⟨_, hm, hk⟩ := asm_delete_corner right hA hl
    have hd : deleteASMCorner right A = B.val := drop_insert _ _ _
    rw [hd, B.property.2.2.1] at hm
    rw [hd, B.property.2.2.2] at hk
    exact asmOriented_mk (right := right) A hA hl hr hm.symm (by omega)
  left_inv A := by
    apply Subtype.ext
    apply Subtype.ext
    change insertCorner (asmEmb right (d+2)) (corner right (d+2))
      (dropCorner (asmEmb right (d+2)) A.val.val) = A.val.val
    obtain ⟨hA, hl, _, _, _⟩ := asmOriented_data (right := right) (l := 0) (r := d+1) A
    exact insert_drop _ _ _ (asm_corner_top right hA hl) (asm_tail_zero right hA hl)
  right_inv B := by
    apply Subtype.ext
    change dropCorner (asmEmb right (d+2))
      (insertCorner (asmEmb right (d+2)) (corner right (d+2)) B.val) = B.val
    exact drop_insert _ _ _

/-- Deletion of the forced triangle corner, with the opposite boundary still exact. -/
private noncomputable def astCornerEquiv (right : Bool) (d : ℕ) (m k : ℤ) :
    ASTOrientedFiber right (d+3) 0 (d+1) m k ≃
      ASTOppFiber right (d+2) d m (k - shift right (d+2)) where
  toFun T := by
    obtain ⟨hT, hl, hr, hm, hk⟩ := astOriented_data (right := right) (l := 0) (r := d+1) T
    let B := deleteASTCorner T.val.val
    have hn : 1 ≤ d+2 := by omega
    have hinv : insertCorner (astEmb (d+2)) (astCorner right (d+2)) B = T.val.val :=
      insert_drop _ _ _ (ast_corner_top right hn hT hl) (ast_tail_zero hn hT)
    have hr' : ExactSize (ASTEdge (!right) B) d :=
      (ast_insert_exact_opp right hn (by omega : d+1 < d+2) B).mp (by rw [hinv]; exact hr)
    obtain ⟨hB, hm', hk'⟩ := ast_delete_corner right hn hT hl
    exact ⟨B, hB, hr', hm'.trans hm, hk'.trans (by rw [hk])⟩
  invFun B := by
    let T := insertCorner (astEmb (d+2)) (astCorner right (d+2)) B.val
    have hn : 1 ≤ d+2 := by omega
    have hT : IsAST T := insert_ast right hn B.property.1
    have hl : ExactSize (ASTEdge right T) 0 := ast_insert_exact_edge right hn B.property.1
    have hr : ExactSize (ASTEdge (!right) T) (d+1) :=
      (ast_insert_exact_opp right hn (by omega : d+1 < d+2) B.val).mpr B.property.2.1
    obtain ⟨_, hm, hk⟩ := ast_delete_corner right hn hT hl
    have hd : deleteASTCorner T = B.val := drop_insert _ _ _
    rw [hd, B.property.2.2.1] at hm
    rw [hd, B.property.2.2.2] at hk
    exact astOriented_mk (right := right) T hT hl hr hm.symm (by omega)
  left_inv T := by
    apply Subtype.ext
    apply Subtype.ext
    change insertCorner (astEmb (d+2)) (astCorner right (d+2))
      (dropCorner (astEmb (d+2)) T.val.val) = T.val.val
    obtain ⟨hT, hl, _, _, _⟩ := astOriented_data (right := right) (l := 0) (r := d+1) T
    have hn : 1 ≤ d+2 := by omega
    exact insert_drop _ _ _ (ast_corner_top right hn hT hl) (ast_tail_zero hn hT)
  right_inv B := by
    apply Subtype.ext
    change dropCorner (astEmb (d+2))
      (insertCorner (astEmb (d+2)) (astCorner right (d+2)) B.val) = B.val
    exact drop_insert _ _ _

private noncomputable def asmOppSplit (right : Bool) (d : ℕ) (m k : ℤ) :
    ASMOppFiber right (d+2) d m k ≃
      ASMOrientedFiber right (d+2) 0 d m k ⊕ ASMOrientedFiber right (d+2) 1 d m k := by
  classical
  let P : ASMOppFiber right (d+2) d m k → Prop := fun A => ¬ ASMEdge right A.val 1
  let e0 : {A : ASMOppFiber right (d+2) d m k // P A} ≃
      ASMOrientedFiber right (d+2) 0 d m k :=
    { toFun := fun A => asmOriented_mk (right := right) A.val.val A.val.property.1
        ((exact_iff (asm_edge_antitone right A.val.val) 0).mpr
          ⟨asm_edge_zero _ _, A.property⟩)
        A.val.property.2.1 A.val.property.2.2.1 A.val.property.2.2.2
      invFun := fun A => by
        obtain ⟨hA, hl, hr, hm, hk⟩ := asmOriented_data (right := right) (l := 0) (r := d) A
        exact ⟨⟨A.val.val, hA, hr, hm, hk⟩,
          ((exact_iff (asm_edge_antitone right A.val.val) 0).mp hl).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let e1 : {A : ASMOppFiber right (d+2) d m k // ¬ P A} ≃
      ASMOrientedFiber right (d+2) 1 d m k :=
    { toFun := fun A => asmOriented_mk (right := right) A.val.val A.val.property.1
        ((exact_iff (asm_edge_antitone right A.val.val) 1).mpr
          ⟨not_not.mp A.property,
            asm_opp_not_two right (by omega) A.val.property.1
              (by simpa using A.val.property.2.1.1)⟩)
        A.val.property.2.1 A.val.property.2.2.1 A.val.property.2.2.2
      invFun := fun A => by
        obtain ⟨hA, hl, hr, hm, hk⟩ := asmOriented_data (right := right) (l := 1) (r := d) A
        exact ⟨⟨A.val.val, hA, hr, hm, hk⟩, fun hn => hn hl.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  exact (Equiv.sumCompl P).symm.trans (Equiv.sumCongr e0 e1)
private noncomputable def astOppSplit (right : Bool) (d : ℕ) (m k : ℤ) :
    ASTOppFiber right (d+2) d m k ≃
      ASTOrientedFiber right (d+2) 0 d m k ⊕ ASTOrientedFiber right (d+2) 1 d m k := by
  classical
  let P : ASTOppFiber right (d+2) d m k → Prop := fun T => ¬ ASTEdge right T.val 1
  let e0 : {T : ASTOppFiber right (d+2) d m k // P T} ≃
      ASTOrientedFiber right (d+2) 0 d m k :=
    { toFun := fun T => astOriented_mk (right := right) T.val.val T.val.property.1
        ((exact_iff (ast_edge_antitone right T.val.val) 0).mpr
          ⟨ast_edge_zero _ _, T.property⟩)
        T.val.property.2.1 T.val.property.2.2.1 T.val.property.2.2.2
      invFun := fun T => by
        obtain ⟨hT, hl, hr, hm, hk⟩ := astOriented_data (right := right) (l := 0) (r := d) T
        exact ⟨⟨T.val.val, hT, hr, hm, hk⟩,
          ((exact_iff (ast_edge_antitone right T.val.val) 0).mp hl).2⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  let e1 : {T : ASTOppFiber right (d+2) d m k // ¬ P T} ≃
      ASTOrientedFiber right (d+2) 1 d m k :=
    { toFun := fun T => astOriented_mk (right := right) T.val.val T.val.property.1
        ((exact_iff (ast_edge_antitone right T.val.val) 1).mpr
          ⟨not_not.mp T.property,
            ast_opp_not_two right (by omega) T.val.property.1
              (by simpa using T.val.property.2.1.1)⟩)
        T.val.property.2.1 T.val.property.2.2.1 T.val.property.2.2.2
      invFun := fun T => by
        obtain ⟨hT, hl, hr, hm, hk⟩ := astOriented_data (right := right) (l := 1) (r := d) T
        exact ⟨⟨T.val.val, hT, hr, hm, hk⟩, fun hn => hn hl.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext (Subtype.ext rfl) }
  exact (Equiv.sumCompl P).symm.trans (Equiv.sumCongr e0 e1)

/-- Both exact zero margins at order two would force two distinct top-row ones. -/
private theorem asm_base_empty (m k : ℤ) : IsEmpty (ASMFiber 2 0 0 m k) := by
  constructor
  intro A
  have hl := A.val.property.2.1
  have hr := A.val.property.2.2
  have ht := asm_corner_top false A.val.property.1 hl (corner true 1)
  have hn := asm_corner_nonzero true hr
  exact hn (ht.trans (by decide))

/-- The outside columns of the order-two triangle contain only the top-row cell. -/
private theorem ast_base_empty (m k : ℤ) : IsEmpty (ASTFiber 2 0 0 m k) := by
  constructor
  intro T
  have hl := T.val.property.2.1
  have hr := T.val.property.2.2
  have ht := ast_corner_top false (by decide : 1 ≤ 1) T.val.property.1 hl (astCorner true 1)
  have hn := ast_corner_nonzero true (by decide : 1 ≤ 1) T.val.property.1 hr
  exact hn (ht.trans (by decide))
private noncomputable def orientedMaximalEquiv (right : Bool) (d : ℕ) (m k : ℤ) :
    ASTOrientedFiber right (d+2) 1 d m k ≃ ASMOrientedFiber right (d+2) 1 d m k := by
  cases right
  · exact maximalBoundaryFiberEquiv (by omega) (by omega : 1+d = (d+2)-1) m k
  · exact maximalBoundaryFiberEquiv (by omega) (by omega : d+1 = (d+2)-1) m k

/-- The induction step is the disjoint union of the smaller near-maximal slice
    and the already established maximal slice, with the same shifted weights. -/
private noncomputable def orientedNearFiberEquiv (right : Bool) (d : ℕ) (m k : ℤ) :
    ASTOrientedFiber right (d+2) 0 d m k ≃ ASMOrientedFiber right (d+2) 0 d m k := by
  induction d generalizing m k with
  | zero =>
    haveI : IsEmpty (ASTOrientedFiber right 2 0 0 m k) := by
      cases right <;> exact ast_base_empty m k
    haveI : IsEmpty (ASMOrientedFiber right 2 0 0 m k) := by
      cases right <;> exact asm_base_empty m k
    exact Equiv.equivOfIsEmpty _ _
  | succ d ih =>
    let k' := k - shift right (d+2)
    exact (astCornerEquiv right d m k).trans
      ((astOppSplit right d m k').trans
        ((Equiv.sumCongr (ih m k') (orientedMaximalEquiv right d m k')).trans
          ((asmOppSplit right d m k').symm.trans (asmCornerEquiv right d m k).symm)))

/-- The original four-statistic fibers have equal cardinality on either exact edge slice. -/
theorem nearBoundary_counts {n l r : ℕ} (hn : 2 ≤ n)
    (hs : (l = 0 ∧ r = n-2) ∨ (l = n-2 ∧ r = 0)) (m k : ℤ) :
    Nat.card (ASTFiber n l r m k) = Nat.card (ASMFiber n l r m k) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = d+2 := ⟨n-2, by omega⟩
  rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
  · rw [hl, hr]
    have hd : d+2-2 = d := by omega
    rw [hd]
    exact Nat.card_congr (orientedNearFiberEquiv false d m k)
  · rw [hl, hr]
    have hd : d+2-2 = d := by omega
    rw [hd]
    exact Nat.card_congr (orientedNearFiberEquiv true d m k)

end D5.S3.Combinatorics.Latin.NearMaximalASMBoundary
