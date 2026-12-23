/- GID: D5/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/FerreriMartinezLuckyPatternCount
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fin.Tuple.Sort, mathlib/module/Mathlib.Data.List.NodupEquivFin]
   utility: none
   digest: A residual-word recurrence counts pattern-avoiding parking outcomes for arbitrary lucky sets. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.Fintype.Perm

/-! Ordered increasing blocks transport classical pattern occurrences to forbidden subwords.
The first-occurrence schedule and the remaining forbidden suffixes determine the count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount

open scoped List

section Residual

variable {α : Type*} [DecidableEq α]

/-- Consume the next requested letter when it agrees with the input. -/
def consume (x : α) : List α → List α
  | [] => []
  | a :: u => if a = x then u else a :: u

private theorem sublist_cons_iff_consume (u : List α) (x : α) (v : List α) :
    u <+ (x :: v) ↔ consume x u <+ v := by
  cases u with
  | nil => simp [consume]
  | cons a u =>
    rw [List.cons_sublist_cons', consume]
    by_cases h : a = x
    · subst a
      simp only [true_and]
      exact ⟨fun H => H.elim (fun H => (List.sublist_cons_self x u).trans H) id, Or.inr⟩
    · simp [h]

private def AvoidsWords (F : Finset (List α)) (word : List α) : Prop :=
  ∀ u ∈ F, ¬ u <+ word

private theorem avoidsWords_cons (F : Finset (List α)) (x : α) (v : List α) :
    AvoidsWords F (x :: v) ↔ AvoidsWords (F.image (consume x)) v := by
  simp only [AvoidsWords, sublist_cons_iff_consume, Finset.forall_mem_image]

omit [DecidableEq α] in
private theorem avoidsWords_nil (F : Finset (List α)) :
    AvoidsWords F [] ↔ [] ∉ F := by
  simp [AvoidsWords]

variable [Fintype α]

def allowed (new : Bool) (S : Finset α) : Finset α :=
  Finset.univ.filter fun x => (x ∉ S ↔ new = true)

@[simp] private theorem mem_allowed {new : Bool} {S : Finset α} {x : α} :
    x ∈ allowed new S ↔ (x ∉ S ↔ new = true) := by
  simp [allowed]

/-- Recursion in increasing value order. Each flag prescribes a first occurrence. -/
def residualCount :
    {n : ℕ} → (Fin n → Bool) → Finset α → Finset (List α) → ℕ
  | 0, _, _, F => if [] ∈ F then 0 else 1
  | _ + 1, flags, S, F =>
      ∑ x ∈ allowed (flags 0) S,
        residualCount (Fin.tail flags) (insert x S) (F.image (consume x))

/-- The first-occurrence constraints specified independently at each index. -/
private def ValidFrom {n : ℕ} (flags : Fin n → Bool) (S : Finset α) (w : Fin n → α) : Prop :=
  ∀ i, (w i ∉ S ∧ ∀ j, j < i → w j ≠ w i) ↔ flags i = true

private theorem validFrom_succ {n : ℕ} (flags : Fin (n + 1) → Bool)
    (S : Finset α) (w : Fin (n + 1) → α) :
    ValidFrom flags S w ↔
      w 0 ∈ allowed (flags 0) S ∧ ValidFrom (Fin.tail flags) (insert (w 0) S) (Fin.tail w) := by
  unfold ValidFrom
  rw [Fin.forall_fin_succ]
  simp only [mem_allowed, Fin.not_lt_zero, false_implies, implies_true, and_true,
    Fin.tail, Finset.mem_insert, not_or]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  rw [Fin.forall_fin_succ]
  have hi : (0 : Fin (n + 1)) < i.succ := by
    change 0 < i.val + 1
    omega
  simp only [hi, true_implies, Fin.succ_lt_succ_iff]
  rw [ne_comm (a := w 0) (b := w i.succ)]
  simp only [and_assoc, and_left_comm]

private abbrev Continuations {n : ℕ} (flags : Fin n → Bool) (S : Finset α)
    (F : Finset (List α)) :=
  { w : Fin n → α // ValidFrom flags S w ∧ AvoidsWords F (List.ofFn w) }

private theorem continuations_succ_iff {n : ℕ} (flags : Fin (n + 1) → Bool)
    (S : Finset α) (F : Finset (List α)) (w : Fin (n + 1) → α) :
    (ValidFrom flags S w ∧ AvoidsWords F (List.ofFn w)) ↔
      w 0 ∈ allowed (flags 0) S ∧
        (ValidFrom (Fin.tail flags) (insert (w 0) S) (Fin.tail w) ∧
          AvoidsWords (F.image (consume (w 0))) (List.ofFn (Fin.tail w))) := by
  rw [validFrom_succ, List.ofFn_succ, avoidsWords_cons, and_assoc]
  rfl

/-- Partition the continuation set by its first letter. -/
private def continuationsSuccEquiv {n : ℕ} (flags : Fin (n + 1) → Bool)
    (S : Finset α) (F : Finset (List α)) :
    Continuations flags S F ≃
      Σ x : (allowed (flags 0) S),
        Continuations (Fin.tail flags) (insert (x : α) S) (F.image (consume (x : α))) where
  toFun w :=
    let h := (continuations_succ_iff flags S F w.val).mp w.property
    ⟨⟨w.val 0, h.1⟩, ⟨Fin.tail w.val, h.2⟩⟩
  invFun q := ⟨Fin.cons (q.1 : α) q.2.val, by
    apply (continuations_succ_iff flags S F _).mpr
    simpa using And.intro q.1.property q.2.property⟩
  left_inv w := by
    apply Subtype.ext
    exact Fin.cons_self_tail _
  right_inv := by
    rintro ⟨⟨x, hx⟩, ⟨w, hw⟩⟩
    apply Sigma.ext rfl
    apply heq_of_eq
    apply Subtype.ext
    change Fin.tail (Fin.cons (α := fun _ : Fin (n + 1) => α) x w) = w
    exact Fin.tail_cons (α := fun _ : Fin (n + 1) => α) x w

private noncomputable instance continuationFintype {n : ℕ}
    (flags : Fin n → Bool) (S : Finset α) (F : Finset (List α)) :
    Fintype (Continuations flags S F) := Fintype.ofFinite _

private theorem residualCount_eq_card {n : ℕ} (flags : Fin n → Bool)
    (S : Finset α) (F : Finset (List α)) :
    residualCount flags S F = Fintype.card (Continuations flags S F) := by
  classical
  induction n generalizing S F with
  | zero =>
    have hword (w : Fin 0 → α) : List.ofFn w = [] := List.ofFn_zero
    have hvalid (w : Fin 0 → α) : ValidFrom flags S w := fun i => i.elim0
    by_cases h : [] ∈ F
    · have : IsEmpty (Continuations flags S F) :=
        ⟨fun w => (avoidsWords_nil F).mp (hword w.val ▸ w.property.2) h⟩
      simp [residualCount, h]
    · let w : Continuations flags S F :=
        ⟨Fin.elim0, hvalid _, (hword _).symm ▸ (avoidsWords_nil F).mpr h⟩
      let : Unique (Continuations flags S F) :=
        ⟨⟨w⟩, fun v => Subtype.ext (funext fun i => i.elim0)⟩
      simp [residualCount, h]
  | succ n ih =>
    rw [Fintype.card_congr (continuationsSuccEquiv flags S F), Fintype.card_sigma]
    simp only [residualCount, ih]
    exact (Finset.sum_attach (allowed (flags 0) S) _).symm

end Residual

variable {n k m : ℕ}

/-- Ferreri–Martinez Definition 3.1, clauses (1) and (2), with zero-based indices. -/
def LuckyFits (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ p : Fin n, p.val = 0 → σ p ∈ I) ∧
  (∀ p q : Fin n, p.val + 1 = q.val → σ q < σ p → σ q ∈ I)

private def First (w : Fin n → Fin k) (a : Fin n) : Prop :=
  ∀ b < a, w b ≠ w a

private def WordFits (I : Finset (Fin n)) (w : Fin n → Fin k) : Prop :=
  ∀ a, First w a ↔ a ∈ I

private def OrdersBy (w : Fin n → Fin k) (σ : Equiv.Perm (Fin n)) : Prop :=
  Monotone (w ∘ σ) ∧ ∀ p q, p < q → w (σ p) = w (σ q) → σ p < σ q

private theorem ordersBy_sort (w : Fin n → Fin k) : OrdersBy w (Tuple.sort w) :=
  Tuple.eq_sort_iff.1 rfl

private theorem symm_lt_iff_key_lt {w : Fin n → Fin k} {σ : Equiv.Perm (Fin n)}
    (h : OrdersBy w σ) (a b : Fin n) :
    σ.symm a < σ.symm b ↔
      w a < w b ∨ (w a = w b ∧ a < b) := by
  constructor
  · intro hp
    have hle : w a ≤ w b := by simpa using h.1 hp.le
    rcases hle.eq_or_lt with he | hl
    · exact Or.inr ⟨he, by simpa using h.2 _ _ hp (by simpa using he)⟩
    · exact Or.inl hl
  · intro hk
    by_contra! hp
    have hle : w b ≤ w a := by simpa using h.1 hp
    have hp' : σ.symm b < σ.symm a := by
      refine hp.lt_of_ne ?_
      intro he
      have hab := σ.symm.injective he
      subst b
      simp at hk
    rcases hk with hl | ⟨he, hab⟩
    · exact (not_lt_of_ge hle) hl
    · exact hab.not_gt (by simpa using h.2 _ _ hp' (by simpa using he.symm))

private theorem first_of_noEarlierLetter {w : Fin n → Fin k} {σ : Equiv.Perm (Fin n)}
    (h : OrdersBy w σ) (p : Fin n)
    (hp : ∀ q < p, w (σ q) ≠ w (σ p)) : First w (σ p) := by
  intro b hb he
  have hpos := (symm_lt_iff_key_lt h b (σ p)).2 (Or.inr ⟨he, hb⟩)
  exact hp (σ.symm b) (by simpa using hpos) (by simpa using he)

private theorem not_first_of_same_earlier {w : Fin n → Fin k} {σ : Equiv.Perm (Fin n)}
    (h : OrdersBy w σ) {p q : Fin n} (hpq : p < q)
    (he : w (σ p) = w (σ q)) : ¬ First w (σ q) :=
  fun hf => hf (σ p) (h.2 p q hpq he) he

private theorem luckyFits_of_ordersBy {I : Finset (Fin n)} {w : Fin n → Fin k}
    {σ : Equiv.Perm (Fin n)} (h : OrdersBy w σ) (hw : WordFits I w) :
    LuckyFits I σ := by
  constructor
  · intro p hp
    apply (hw (σ p)).1 (first_of_noEarlierLetter h p ?_)
    intro q hq
    exact (by omega : False).elim
  · intro p q hpq hd
    apply (hw (σ q)).1 (first_of_noEarlierLetter h q ?_)
    intro r hr he
    have hrp : r ≤ p := by omega
    have hpq' : p < q := by omega
    have he' : w (σ p) = w (σ q) :=
      le_antisymm (h.1 hpq'.le) (he ▸ h.1 hrp)
    exact hd.not_gt (h.2 p q hpq' he')

private def cuts (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  I.map σ.symm.toEmbedding

@[simp] private theorem mem_cuts {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {p : Fin n} : p ∈ cuts I σ ↔ σ p ∈ I := by
  simp [cuts]

private def cutsBefore (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) (p : Fin n) :=
  (cuts I σ).filter fun q => q ≤ p

private theorem cutsBefore_nonempty {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) (p : Fin n) : (cutsBefore I σ p).Nonempty := by
  let q : Fin n := ⟨0, Nat.zero_lt_of_lt p.isLt⟩
  exact ⟨q, Finset.mem_filter.2 ⟨mem_cuts.2 (h.1 q rfl), Nat.zero_le _⟩⟩

/-- Last block start at or before a given position. -/
private def lastCut {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) (p : Fin n) : cuts I σ :=
  ⟨(cutsBefore I σ p).max' (cutsBefore_nonempty h p),
    (Finset.mem_filter.1 (Finset.max'_mem _ _)).1⟩

private theorem lastCut_le {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) (p : Fin n) : (lastCut h p).val ≤ p :=
  (Finset.mem_filter.1 (Finset.max'_mem (cutsBefore I σ p) (cutsBefore_nonempty h p))).2

private theorem le_lastCut {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) {q p : Fin n} (hq : q ∈ cuts I σ) (hle : q ≤ p) :
    q ≤ (lastCut h p).val :=
  Finset.le_max' _ _ (Finset.mem_filter.2 ⟨hq, hle⟩)

private theorem lastCut_eq_self {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) {p : Fin n} (hp : p ∈ cuts I σ) :
    (lastCut h p).val = p :=
  le_antisymm (lastCut_le h p) (le_lastCut h hp le_rfl)

private theorem monotone_lastCut {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) : Monotone (lastCut h) :=
  fun _ _ hpq => le_lastCut h (lastCut h _).property (le_trans (lastCut_le h _) hpq)

private def cutOrder (I : Finset (Fin n)) (σ : Equiv.Perm (Fin n)) :
    Fin I.card ≃o cuts I σ :=
  (cuts I σ).orderIsoOfFin (by simp [cuts])

/-- Read the zero-based block labels in value order. -/
private def encode {I : Finset (Fin n)} (σ : Equiv.Perm (Fin n)) (h : LuckyFits I σ)
    (a : Fin n) : Fin I.card :=
  (cutOrder I σ).symm (lastCut h (σ.symm a))

private theorem encode_apply_perm {I : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : LuckyFits I σ) (p : Fin n) :
    encode σ h (σ p) = (cutOrder I σ).symm (lastCut h p) := by simp [encode]

private theorem ascending_between {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    (h : LuckyFits I σ) (p q : Fin n) (hpq : p < q)
    (hn : ∀ r : Fin n, p < r → r ≤ q → σ r ∉ I) : σ p < σ q := by
  have aux (d : ℕ) (r : Fin n) (hr : r ≤ q) (hd : r.val = p.val + d) :
      σ p ≤ σ r := by
    induction d generalizing r with
    | zero => have : r = p := by ext; omega
              simp [this]
    | succ d ih =>
      let s : Fin n := ⟨r.val - 1, by omega⟩
      have hsr : s.val + 1 = r.val := by dsimp [s]; omega
      have hs : s ≤ q := by omega
      have hsd : s.val = p.val + d := by omega
      exact (ih s hs hsd).trans (le_of_not_gt (fun hgt => hn r (by omega) hr (h.2 s r hsr hgt)))
  exact lt_of_le_of_ne (aux (q.val - p.val) q le_rfl (by omega))
    (fun he => hpq.ne (σ.injective he))

private theorem ordersBy_encode {I : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : LuckyFits I σ) : OrdersBy (encode σ h) σ := by
  constructor
  · intro p q hpq
    simpa only [Function.comp_apply, encode_apply_perm] using
      (cutOrder I σ).symm.monotone (monotone_lastCut h hpq)
  · intro p q hpq he
    rw [encode_apply_perm, encode_apply_perm] at he
    have hc := (cutOrder I σ).symm.injective he
    apply ascending_between h p q hpq
    intro r hpr hrq hm
    have hr := le_lastCut h (mem_cuts.2 hm) hrq
    rw [← hc] at hr
    exact (not_le_of_gt hpr) (le_trans hr (lastCut_le h p))

private theorem wordFits_encode {I : Finset (Fin n)} (σ : Equiv.Perm (Fin n))
    (h : LuckyFits I σ) : WordFits I (encode σ h) := by
  intro a
  let p := σ.symm a
  have ha : σ p = a := σ.apply_symm_apply _
  rw [← ha]
  constructor
  · intro hf
    by_contra hn
    let r := (lastCut h p).val
    have hr : r ∈ cuts I σ := (lastCut h p).property
    have hrp : r < p := (lastCut_le h p).lt_of_ne (fun he => hn (mem_cuts.1 (he ▸ hr)))
    have he : lastCut h r = lastCut h p := Subtype.ext (lastCut_eq_self h hr)
    exact not_first_of_same_earlier (ordersBy_encode σ h) hrp
      (by simp only [encode_apply_perm, he]) hf
  · intro hp
    have hcut := lastCut_eq_self h (mem_cuts.2 hp)
    apply first_of_noEarlierLetter (ordersBy_encode σ h)
    intro q hqp he
    rw [encode_apply_perm, encode_apply_perm] at he
    have hc := congrArg Subtype.val ((cutOrder I σ).symm.injective he)
    rw [hcut] at hc
    exact (not_le_of_gt hqp) (hc ▸ lastCut_le h q)

/-- In any admissible lexicographic presentation the label of a cut is its rank. -/
private theorem label_of_cut {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {w : Fin n → Fin I.card} (h : OrdersBy w σ) (hw : WordFits I w) (q : cuts I σ) :
    w (σ q.val) = (cutOrder I σ).symm q := by
  let f : Fin I.card → Fin I.card := fun x => w (σ ((cutOrder I σ) x).val)
  have hf : StrictMono f := by
    intro x y hxy
    have hpq : ((cutOrder I σ) x).val < ((cutOrder I σ) y).val :=
      (cutOrder I σ).strictMono hxy
    exact (h.1 hpq.le).lt_of_ne fun he =>
      not_first_of_same_earlier h hpq he
        ((hw _).2 (mem_cuts.1 ((cutOrder I σ) y).property))
  have he := hf.apply_eq (x := (cutOrder I σ).symm q)
  simpa [f] using he

private theorem label_at_lastCut {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {w : Fin n → Fin I.card} (h : OrdersBy w σ) (hw : WordFits I w)
    (p : Fin n) :
    w (σ (lastCut (luckyFits_of_ordersBy h hw) p).val) = w (σ p) := by
  let same : Finset (Fin n) := Finset.univ.filter fun r => w (σ r) = w (σ p)
  have hp : p ∈ same := by simp [same]
  let q := same.min' ⟨p, hp⟩
  have hq : q ∈ same := Finset.min'_mem _ _
  have hqp : q ≤ p := Finset.min'_le _ _ hp
  have he : w (σ q) = w (σ p) := (Finset.mem_filter.1 hq).2
  have hfirst : First w (σ q) := by
    apply first_of_noEarlierLetter h
    intro r hrq hr
    exact hrq.not_ge (Finset.min'_le same r (by simp [same, hr, he]))
  have hcut := le_lastCut (luckyFits_of_ordersBy h hw) (mem_cuts.2 ((hw _).1 hfirst)) hqp
  exact le_antisymm (h.1 (lastCut_le _ _)) (he ▸ h.1 hcut)

private theorem encode_unique {I : Finset (Fin n)} {σ : Equiv.Perm (Fin n)}
    {w : Fin n → Fin I.card} (h : OrdersBy w σ) (hw : WordFits I w) :
    encode σ (luckyFits_of_ordersBy h hw) = w := by
  funext a
  let q := lastCut (luckyFits_of_ordersBy h hw) (σ.symm a)
  calc
    encode σ (luckyFits_of_ordersBy h hw) a = (cutOrder I σ).symm q := rfl
    _ = w (σ q.val) := (label_of_cut h hw q).symm
    _ = w a := by simpa [q] using label_at_lastCut h hw (σ.symm a)

/-- Classical pattern containment, using an increasing choice of positions. -/
def ContainsPattern (σ : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin m)) : Prop :=
  ∃ e : Fin m ↪o Fin n, ∀ i j, σ (e i) < σ (e j) ↔ π i < π j

/-- The lexicographic key test for the subword read in increasing value order. -/
def Forbidden (π : Equiv.Perm (Fin m)) (z : Fin m → Fin k) : Prop :=
  ∀ i j, i < j →
    z (π i) < z (π j) ∨ (z (π i) = z (π j) ∧ π i < π j)

instance (π : Equiv.Perm (Fin m)) (z : Fin m → Fin k) :
    Decidable (Forbidden π z) := inferInstanceAs (Decidable (∀ i j, i < j →
      z (π i) < z (π j) ∨ (z (π i) = z (π j) ∧ π i < π j)))

def forbiddenWords (k : ℕ) (π : Equiv.Perm (Fin m)) : Finset (List (Fin k)) :=
  (Finset.univ.filter (Forbidden π)).image List.ofFn

private theorem subword_iff {α : Type*} (z : Fin m → α) (w : Fin n → α) :
    List.ofFn z <+ List.ofFn w ↔ ∃ v : Fin m ↪o Fin n, ∀ j, z j = w (v j) := by
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let zm := Fin.castOrderIso (List.length_ofFn (f := z)).symm
  let wn := Fin.castOrderIso (List.length_ofFn (f := w))
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨zm.toOrderEmbedding.trans (v.trans wn.toOrderEmbedding), ?_⟩
    intro j
    simpa [zm, wn, Fin.cast] using hv (zm j)
  · rintro ⟨v, hv⟩
    refine ⟨zm.symm.toOrderEmbedding.trans (v.trans wn.symm.toOrderEmbedding), ?_⟩
    intro j
    simpa [zm, wn, Fin.cast] using hv (zm.symm j)

private theorem containsPattern_iff_forbiddenSubword {σ : Equiv.Perm (Fin n)}
    {w : Fin n → Fin k} (h : OrdersBy w σ) (π : Equiv.Perm (Fin m)) :
    ContainsPattern σ π ↔ ∃ u ∈ forbiddenWords k π, u <+ List.ofFn w := by
  constructor
  · rintro ⟨e, he⟩
    let v : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun i => σ (e (π.symm i))) (by
        intro i j hij
        apply (he _ _).2
        simpa using hij)
    have hv (i : Fin m) : v (π i) = σ (e i) := by
      change σ (e (π.symm (π i))) = σ (e i)
      rw [Equiv.symm_apply_apply]
    let z := w ∘ v
    have hz : Forbidden π z := by
      intro i j hij
      have hk := (symm_lt_iff_key_lt h (v (π i)) (v (π j))).1 (by
        simpa only [hv, Equiv.symm_apply_apply] using e.strictMono hij)
      rcases hk with hl | ⟨heq, hlt⟩
      · exact Or.inl hl
      · exact Or.inr ⟨heq, v.lt_iff_lt.1 hlt⟩
    exact ⟨List.ofFn z, Finset.mem_image.2 ⟨z, by simp [hz], rfl⟩,
      (subword_iff z w).2 ⟨v, fun _ => rfl⟩⟩
  · rintro ⟨u, hu, hsub⟩
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    have hforb : Forbidden π z := (Finset.mem_filter.1 hz).2
    obtain ⟨v, hv⟩ := (subword_iff z w).1 hsub
    have hm : StrictMono (fun i => σ.symm (v (π i))) := by
      intro i j hij
      apply (symm_lt_iff_key_lt h _ _).2
      rcases hforb i j hij with hl | ⟨he, hlt⟩
      · exact Or.inl (by simpa only [hv] using hl)
      · exact Or.inr ⟨by simpa only [hv] using he, v.strictMono hlt⟩
    refine ⟨OrderEmbedding.ofStrictMono _ hm, fun i j => ?_⟩
    simp [v.lt_iff_lt]

/-- A 0/1 schedule for the lucky values. -/
def luckyFlags (I : Finset (Fin n)) : Fin n → Bool := fun i => decide (i ∈ I)

private theorem validFrom_empty_iff {I : Finset (Fin n)} {w : Fin n → Fin k} :
    ValidFrom (luckyFlags I) ∅ w ↔ WordFits I w := by
  simp [ValidFrom, luckyFlags, WordFits, First]

abbrev AvoidingOutcomes (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)) :=
  { σ : Equiv.Perm (Fin n) // LuckyFits I σ ∧ ¬ ContainsPattern σ π }

noncomputable instance outcomesFintype (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)) :
    Fintype (AvoidingOutcomes I π) := Fintype.ofFinite _

private theorem avoidance_iff {σ : Equiv.Perm (Fin n)} {w : Fin n → Fin k}
    (h : OrdersBy w σ) (π : Equiv.Perm (Fin m)) :
    (¬ ContainsPattern σ π) ↔ AvoidsWords (forbiddenWords k π) (List.ofFn w) := by
  rw [containsPattern_iff_forbiddenSubword h]
  simp only [AvoidsWords, not_exists, not_and]

private def avoidingWordEquiv (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)) :
    AvoidingOutcomes I π ≃ Continuations (luckyFlags I) ∅ (forbiddenWords I.card π) where
  toFun s := ⟨encode s.val s.property.1,
    validFrom_empty_iff.2 (wordFits_encode s.val s.property.1),
    (avoidance_iff (ordersBy_encode s.val s.property.1) π).1 s.property.2⟩
  invFun w := ⟨Tuple.sort w.val,
    luckyFits_of_ordersBy (ordersBy_sort w.val) (validFrom_empty_iff.1 w.property.1),
    (avoidance_iff (ordersBy_sort w.val) π).2 w.property.2⟩
  left_inv s := Subtype.ext (Tuple.eq_sort_iff.mpr (ordersBy_encode s.val s.property.1)).symm
  right_inv w := Subtype.ext (encode_unique (ordersBy_sort w.val)
    (validFrom_empty_iff.1 w.property.1))

/-- The count obtained by scanning values in increasing order. -/
def outcomeCount (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)) : ℕ :=
  residualCount (luckyFlags I) ∅ (forbiddenWords I.card π)

/-- Exact count of the outcomes in Ferreri–Martinez §5. -/
theorem result (I : Finset (Fin n)) (π : Equiv.Perm (Fin m)) :
    Fintype.card (AvoidingOutcomes I π) = outcomeCount I π :=
  (Fintype.card_congr (avoidingWordEquiv I π)).trans (residualCount_eq_card _ _ _).symm

end D5.S3.Combinatorics.Parking.FerreriMartinezLuckyPatternCount
