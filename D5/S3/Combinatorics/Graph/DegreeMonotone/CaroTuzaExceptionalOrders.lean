/- GID: D5/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DegreeMonotone/CaroTuzaExceptionalOrders
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite word criterion classifies all exceptional orders for degree-monotone paths. -/

/-
Proof shape: result is content. The degree-monotone path condition is preserved
in both directions by the word representation with exact capacities. The
reverse construction restores the cross-part graph on the given number of
vertices. The square bound excludes all sufficiently large quotients.
These constructions are used in the result and cannot be obtained by
instantiating the previous order-49 witness.

Basis: constructive mathematical content, tracked in issue 44293.
Direct frozen dependencies: none. This argument uses the pinned Mathlib.
The finite sets describe a universal classification and are not evaluated
as a bounded computer search or numerical certificate.
-/

import D5.S3.Combinatorics.Graph.DegreeMonotone.CaroTuzaExceptionalOrderBounds

/-! A finite classification of exceptional orders for degree-monotone paths. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.DegreeMonotone.CaroTuzaExceptionalOrders

open CaroTuzaExceptionalOrderBounds
open scoped BigOperators

private def ctPathBound {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (r : ℕ) : Prop :=
  ∀ (u v : Fin n) (p : G.Walk u v), p.IsPath →
    ((p.support.IsChain fun a b => G.degree a ≤ G.degree b) ∨
      (p.support.IsChain fun a b => G.degree b ≤ G.degree a)) →
    p.support.length ≤ r

private def ctExceptional (r n : ℕ) : Prop :=
  (r + 1).choose 2 ≤ n ∧
    ∃ (G : SimpleGraph (Fin n)) (d : DecidableRel G.Adj) (part : Fin n → Fin r),
      letI := d
      Function.Surjective part ∧
      (∀ ⦃u v⦄, G.Adj u v → part u ≠ part v) ∧
      (∃ u v, part u ≠ part v ∧ ¬ G.Adj u v) ∧
      ctPathBound G r ∧
      ∀ a : List ℕ,
        (a.length = r ∧ a.sum = n ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x) →
        n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card

private def ctBaseSize {r : ℕ} (s : ℕ) (i : Fin r) : ℕ :=
  i.val + 1 + if r - s ≤ i.val then 1 else 0

private def ctSquareBudget (r s : ℕ) : ℕ :=
  ∑ i : Fin r, ctBaseSize s i ^ 2

private def ctPrototypeFits {r k : ℕ} (q : ℕ) (offset : Fin r → ℤ)
    (part : Fin k → Fin r) : Prop :=
  ∀ i : Fin r, ((max 1 ((Finset.univ.filter fun v => part v = i).card)) : ℤ)
    ≤ (q : ℤ) + offset i

private def ctWordFits {r k : ℕ} (q : ℕ) (offset : Fin r → ℤ)
    (part : Fin k → Fin r) (missing : Finset (Fin k × Fin k))
    (word : Fin (r + 1) → Sum (Fin r) (Fin k)) : Prop :=
  let color := Sum.elim (id : Fin r → Fin r) part
  let penalty := fun letter : Sum (Fin r) (Fin k) =>
    offset (color letter) + Sum.elim (fun _ => (0 : ℤ)) (fun v =>
      ((missing.filter fun e => e.1 = v ∨ e.2 = v).card : ℤ)) letter
  let available := fun a b : Sum (Fin r) (Fin k) =>
    match a, b with
    | Sum.inr u, Sum.inr v => (u, v) ∉ missing ∧ (v, u) ∉ missing
    | _, _ => True
  (∀ (j l : Fin (r + 1)) (v : Fin k),
    word j = Sum.inr v → word l = Sum.inr v → j = l) ∧
  (∀ j : Fin r,
    let a := word j.castSucc
    let b := word j.succ
    color a ≠ color b ∧ available a b ∧ penalty b ≤ penalty a) ∧
  ∀ i : Fin r,
    (((Finset.univ.filter fun v => part v = i).card +
      (Finset.univ.filter fun j => word j = Sum.inl i).card : ℕ) : ℤ)
      ≤ (q : ℤ) + offset i

private def ctAccepts (r s q : ℕ) : Prop :=
  let B := ctSquareBudget r s
  ∃ (k : Fin (B + 1)) (digits : Fin r → Fin (2 * B + 1))
    (part : Fin k.val → Fin r) (missing : Finset (Fin k.val × Fin k.val)),
    let offset := fun i => ((digits i).val : ℤ) - (B : ℤ)
    (∑ i : Fin r, offset i) = (((r + 1).choose 2 + s : ℕ) : ℤ) ∧
    missing.Nonempty ∧
    (∀ e ∈ missing, e.1 < e.2 ∧ part e.1 ≠ part e.2) ∧
    (∑ i : Fin r, (offset i).natAbs ^ 2) + 2 * missing.card < B ∧
    ctPrototypeFits q offset part ∧
    ∀ word : Fin (r + 1) → Sum (Fin r) (Fin k.val),
      ¬ ctWordFits q offset part missing word

private noncomputable def ctOrders (r : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range r).biUnion fun s =>
    (((Finset.range (2 * ctSquareBudget r s + r + 1)).filter
      (fun q => ctAccepts r s q)).image fun q => (r + 1).choose 2 + r * q + s)

private noncomputable def ctLargest (r : ℕ) : Option ℕ := by
  classical
  exact if (ctOrders r).Nonempty then some ((ctOrders r).sup id) else none

private theorem exceptional_base_sum {r s : ℕ} (hs : s < r) :
    (∑ i : Fin r, ctBaseSize s i) = (r + 1).choose 2 + s := by
  classical
  have first : (∑ i : Fin r, (i.val + 1)) = (r + 1).choose 2 := by
    have hadd : (∑ i : Fin r, (i.val + 1)) = (∑ i : Fin r, i.val) + ∑ _i : Fin r, (1 : ℕ) :=
      Finset.sum_add_distrib (s := Finset.univ) (f := fun i : Fin r => i.val) (g := fun _ => 1)
    have hindex : (∑ i : Fin r, i.val) = ∑ i ∈ Finset.range r, i :=
      Fin.sum_univ_eq_sum_range (fun x : ℕ => x) r
    calc
      (∑ i : Fin r, (i.val + 1)) = r.choose 2 + r := by
        rw [hadd, hindex, Finset.sum_const]
        simp [Finset.sum_range_id, Nat.choose_two_right]
      _ = (r + 1).choose 2 := by
        rw [show r + 1 = Nat.succ r by rfl, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have extras : (∑ i : Fin r, if r - s ≤ i.val then (1 : ℕ) else 0) = s := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    by_cases hz : s = 0
    · subst s
      simp
    · let cut : Fin r := ⟨r - s, by omega⟩
      have heq : (Finset.univ.filter fun i : Fin r => r - s ≤ i.val) = Finset.Ici cut := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ici]
        rfl
      rw [heq, Fin.card_Ici]
      dsimp [cut]
      omega
  calc
    (∑ i : Fin r, ctBaseSize s i) =
        (∑ i : Fin r, (i.val + 1)) + (∑ i : Fin r, if r - s ≤ i.val then 1 else 0) :=
      Finset.sum_add_distrib (s := Finset.univ) (f := fun i : Fin r => i.val + 1)
        (g := fun i => if r - s ≤ i.val then 1 else 0)
    _ = _ := by rw [first, extras]

private theorem exceptional_base_energy {r s : ℕ} (hs : s < r) (d : Fin r → ℤ)
    (hinj : Function.Injective d)
    (hSum : (∑ i, d i) = (((r + 1).choose 2 + s : ℕ) : ℤ)) :
    ctSquareBudget r s ≤ ∑ i, (d i).natAbs ^ 2 := by
  classical
  have hbalance :
      (∑ i, d i) = ∑ i : Fin r, ((i.val : ℤ) + 1 + if r - s ≤ i.val then 1 else 0) := by
    rw [hSum, ← exceptional_base_sum hs, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp [ctBaseSize, apply_ite Nat.cast]
  have henergy := staircase_energy_of_injective d hinj hbalance
  have hcast : (↑(ctSquareBudget r s) : ℤ) ≤ ↑(∑ i, (d i).natAbs ^ 2) := by
    simpa [ctSquareBudget, ctBaseSize, apply_ite Nat.cast, Int.natAbs_sq] using henergy
  exact_mod_cast hcast

private theorem exceptional_cutoff {r s q : ℕ} (hs : s < r)
    (hq : 2 * ctSquareBudget r s + r + 1 ≤ q) : ¬ ctAccepts r s q := by
  classical
  intro h
  obtain ⟨k, digits, part, missing, hsum, hmissing, hcross, henergy, hparts, hwords⟩ := h
  let B := ctSquareBudget r s
  let d : Fin r → ℤ := fun i => (digits i).val - (B : ℤ)
  change (∑ i, d i) = _ at hsum
  change (∑ i, (d i).natAbs ^ 2) + 2 * missing.card < B at henergy
  change ∀ word, ¬ ctWordFits q d part missing word at hwords
  have hinj : ¬ Function.Injective d := by
    intro hi
    have h := exceptional_base_energy hs d hi hsum
    omega
  obtain ⟨a, b, hd, hab⟩ := Function.not_injective_iff.mp hinj
  have large (i : Fin r) : (↑(k.val + (r + 1)) : ℤ) ≤ (q : ℤ) + d i := by
    have hk : k.val ≤ B := by have := k.isLt; omega
    have hdigit : -(B : ℤ) ≤ d i := by dsimp [d]; omega
    omega
  let word : Fin (r + 1) → Sum (Fin r) (Fin k.val) :=
    fun j => Sum.inl (if j.val % 2 = 0 then a else b)
  apply hwords word
  change (_ ∧ _ ∧ _)
  refine ⟨?_, ?_, ?_⟩
  · intro j l v hj
    simp [word] at hj
  · intro j
    have hm : (j.val + 1) % 2 = 0 ↔ ¬ (j.val % 2 = 0) := by omega
    change (if j.val % 2 = 0 then a else b) ≠ (if (j.val + 1) % 2 = 0 then a else b)
      ∧ True ∧
      d (if (j.val + 1) % 2 = 0 then a else b) + 0 ≤ d (if j.val % 2 = 0 then a else b) + 0
    by_cases hj : j.val % 2 = 0
    · simp [hj, hm, hd, hab]
    · simp [hj, hm, hd, Ne.symm hab]
  · intro i
    have hlabels : (Finset.univ.filter fun v => part v = i).card ≤ k.val := by
      simpa using (Finset.card_filter_le Finset.univ (fun v => part v = i))
    have hplain : (Finset.univ.filter fun j => word j = Sum.inl i).card ≤ r + 1 := by
      simpa using (Finset.card_filter_le Finset.univ (fun j => word j = Sum.inl i))
    exact le_trans (by exact_mod_cast Nat.add_le_add hlabels hplain) (large i)


private theorem exceptional_benchmark {r s q n edges : ℕ} (hs : s < r)
    (hn : n = (r + 1).choose 2 + r * q + s) :
    (∀ a : List ℕ,
        (a.length = r ∧ a.sum = n ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x) →
        n.choose 2 - (a.map fun x => x.choose 2).sum < edges) ↔
    n ^ 2 < 2 * edges + ∑ i : Fin r, (q + ctBaseSize s i) ^ 2 := by
  classical
  let base : Fin r → ℕ := fun i => q + ctBaseSize s i
  have hbase_sum : (∑ i, base i) = n := by
    have hadd : (∑ i, base i) = (∑ _i : Fin r, q) + ∑ i : Fin r, ctBaseSize s i :=
      Finset.sum_add_distrib (s := Finset.univ) (f := fun _ : Fin r => q) (g := ctBaseSize s)
    rw [hadd, Finset.sum_const, exceptional_base_sum hs, hn]
    simp
    omega
  have hbase_mono : StrictMono base := by
    intro i j hij
    change i.val < j.val at hij
    dsimp [base, ctBaseSize]
    split <;> split <;> omega
  have hbase_pos (i : Fin r) : 1 ≤ base i := by
    dsimp [base, ctBaseSize]
    omega
  change _ ↔ n ^ 2 < 2 * edges + ∑ i, base i ^ 2
  constructor
  · intro h
    let a := List.ofFn base
    have hsum : a.sum = n := List.sum_ofFn.trans hbase_sum
    have hvalid : a.length = r ∧ a.sum = n ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x := by
      refine ⟨List.length_ofFn, hsum, List.pairwise_ofFn.mpr hbase_mono, ?_⟩
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
      exact hbase_pos i
    simpa [a, List.map_ofFn, List.sum_ofFn, Function.comp_def] using
      (benchmark_square_energy hsum).mp (h a hvalid)
  · intro h a ⟨hlen, hsum, horder, hpos⟩
    apply (benchmark_square_energy hsum).mpr
    let index : Fin r → ℕ := fun i => a[(Fin.cast hlen.symm i).val]
    have ha : a = List.ofFn index := by
      apply List.ext_getElem
      · simp [hlen]
      · intro j hja hjb
        simp [index]
    have hd : StrictMono (fun i => (index i : ℤ) - q) := by
      intro i j hij
      have hstrict := List.pairwise_ofFn.mp (ha ▸ horder) hij
      exact sub_lt_sub_right (by exact_mod_cast hstrict) _
    have hindex : (∑ i, index i) = n := by
      rw [← List.sum_ofFn, ← ha, hsum]
    have hsumZ : (∑ i, ((index i : ℤ) - q)) = (((r + 1).choose 2 + s : ℕ) : ℤ) := by
      rw [Finset.sum_sub_distrib, ← Nat.cast_sum, hindex, Finset.sum_const]
      simp [hn]; ring
    have hbalance :
        (∑ i, ((index i : ℤ) - q)) =
        ∑ i : Fin r, ((i.val : ℤ) + 1 + if r - s ≤ i.val then 1 else 0) := by
      rw [hsumZ, ← exceptional_base_sum hs, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp [ctBaseSize, apply_ite Nat.cast]
    have henergy := staircase_energy (fun i => (index i : ℤ) - q) hd hbalance
    have hb : (∑ i, ((base i : ℤ) ^ 2)) ≤ ∑ i, ((index i : ℤ) ^ 2) := by
      have hB := square_energy_translate (fun i : Fin r => (ctBaseSize s i : ℤ)) (q : ℤ)
      have hD := square_energy_translate (fun i => (index i : ℤ) - q) (q : ℤ)
      have hc : ((∑ i : Fin r, ctBaseSize s i) : ℤ) = ((r + 1).choose 2 + s : ℕ) := by
        rw [← Nat.cast_sum, exceptional_base_sum hs]
      simp only [show ∀ i, (base i : ℤ) = (q : ℤ) + (ctBaseSize s i : ℤ) by simp [base]] at *
      rw [hB]
      simp only [add_sub_cancel] at hD
      rw [hD, hsumZ, hc]
      apply add_le_add_left
      apply add_le_add_left
      simpa [ctBaseSize, apply_ite Nat.cast] using henergy
    have hbNat : (∑ i, base i ^ 2) ≤ ∑ i, index i ^ 2 := by exact_mod_cast hb
    have haSq : (a.map fun x => x ^ 2).sum = ∑ i, index i ^ 2 := by
      rw [ha, List.map_ofFn, List.sum_ofFn]
      rfl
    rw [haSq]
    omega


private theorem exceptional_graph_budget {r s q n : ℕ} (hs : s < r)
    (hn : n = (r + 1).choose 2 + r * q + s)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (part : Fin n → Fin r)
    (hpart : ∀ ⦃u v⦄, G.Adj u v → part u ≠ part v) :
    let off := fun i : Fin r => ((Finset.univ.filter fun v => part v = i).card : ℤ) - q
    let F := (crossPartGraph part).edgeFinset \ G.edgeFinset
    (∀ a : List ℕ,
        (a.length = r ∧ a.sum = n ∧ a.Pairwise (· < ·) ∧ ∀ x ∈ a, 1 ≤ x) →
        n.choose 2 - (a.map fun x => x.choose 2).sum < G.edgeFinset.card) ↔
      (∑ i : Fin r, (off i).natAbs ^ 2) + 2 * F.card < ctSquareBudget r s := by
  classical
  dsimp only
  rw [exceptional_benchmark hs hn]
  let a : Fin r → ℕ := fun i => (Finset.univ.filter fun v => part v = i).card
  let F := (crossPartGraph part).edgeFinset \ G.edgeFinset
  change (n ^ 2 < 2 * G.edgeFinset.card + ∑ i : Fin r, (q + ctBaseSize s i) ^ 2) ↔
    (∑ i : Fin r, ((a i : ℤ) - q).natAbs ^ 2) + 2 * F.card < ctSquareBudget r s
  have graphEnergy : 2 * G.edgeFinset.card + (∑ i, a i ^ 2) + 2 * F.card = n ^ 2 := by
    simpa [a, F] using graph_edges_square_budget part G hpart
  have ha : (∑ i, a i) = n := by
    simpa [a] using (Finset.card_eq_sum_card_fiberwise (f := part)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
  have haZ : (∑ i, ((a i : ℤ) - (q : ℤ))) = (((r + 1).choose 2 + s : ℕ) : ℤ) := by
    rw [Finset.sum_sub_distrib, ← Nat.cast_sum, ha, Finset.sum_const]
    simp [hn]; ring
  have hbZ : (∑ i : Fin r, (ctBaseSize s i : ℤ)) = (((r + 1).choose 2 + s : ℕ) : ℤ) := by
    rw [← Nat.cast_sum, exceptional_base_sum hs]
  have aSq := square_energy_translate (fun i => (a i : ℤ) - q) (q : ℤ)
  have bSq := square_energy_translate (fun i : Fin r => (ctBaseSize s i : ℤ)) (q : ℤ)
  have eqA : ((∑ i : Fin r, a i ^ 2) : ℤ) =
      ((∑ i : Fin r, ((a i : ℤ) - q).natAbs ^ 2) : ℤ) +
        2 * (q : ℤ) * (((r + 1).choose 2 + s : ℕ) : ℤ) + (r : ℤ) * (q : ℤ) ^ 2 := by
    simpa [Nat.cast_sum, Int.natAbs_sq, haZ] using aSq
  have eqB : ((∑ i : Fin r, (q + ctBaseSize s i) ^ 2) : ℤ) =
      (ctSquareBudget r s : ℤ) + 2 * (q : ℤ) * (((r + 1).choose 2 + s : ℕ) : ℤ) +
        (r : ℤ) * (q : ℤ) ^ 2 := by
    simpa [ctSquareBudget, Nat.cast_sum, hbZ] using bSq
  have hg : (2 : ℤ) * G.edgeFinset.card + ((∑ i, a i ^ 2) : ℤ) + 2 * F.card = (n : ℤ) ^ 2 := by
    exact_mod_cast graphEnergy
  constructor <;> intro hh
  · have hi : (n : ℤ) ^ 2 < 2 * G.edgeFinset.card + ((∑ i : Fin r, (q + ctBaseSize s i) ^ 2) : ℤ) := by
      exact_mod_cast hh
    rw [eqA] at hg
    rw [eqB] at hi
    have : ((∑ i : Fin r, ((a i : ℤ) - q).natAbs ^ 2) : ℤ) + 2 * F.card <
        (ctSquareBudget r s : ℤ) := by linarith
    exact_mod_cast this
  · have hi : ((∑ i : Fin r, ((a i : ℤ) - q).natAbs ^ 2) : ℤ) + 2 * F.card <
        (ctSquareBudget r s : ℤ) := by exact_mod_cast hh
    rw [eqA] at hg
    have : (n : ℤ) ^ 2 <
        2 * G.edgeFinset.card + ((∑ i : Fin r, (q + ctBaseSize s i) ^ 2) : ℤ) := by
      rw [eqB]
      linarith
    exact_mod_cast this


private def letterPart {r k : ℕ} (part : Fin k → Fin r) : Fin r ⊕ Fin k → Fin r :=
  Sum.elim id part

private def letterAvailable {r k : ℕ} (F : Finset (Fin k × Fin k))
    (a b : Fin r ⊕ Fin k) : Prop :=
  match a, b with
  | Sum.inr u, Sum.inr v => (u,v) ∉ F ∧ (v,u) ∉ F
  | _, _ => True

private def letterPenalty {r k : ℕ} (d : Fin r → ℤ) (part : Fin k → Fin r)
    (F : Finset (Fin k × Fin k)) (a : Fin r ⊕ Fin k) : ℤ :=
  d (letterPart part a) + Sum.elim (fun _ => (0 : ℤ)) (fun v =>
    (F.filter fun e => e.1 = v ∨ e.2 = v).card) a

private theorem representation_paths {r k q n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin r → ℤ)
    (part : Fin k → Fin r) (F : Finset (Fin k × Fin k)) (encode : Fin n → Fin r ⊕ Fin k)
    (hnamed : ∀ v, (Finset.univ.filter fun u => encode u = Sum.inr v).card = 1)
    (hplain : ∀ i, (((Finset.univ.filter fun v => part v = i).card +
        (Finset.univ.filter fun u => encode u = Sum.inl i).card : ℕ) : ℤ) = (q : ℤ) + d i)
    (hAdj : ∀ u v, G.Adj u v ↔
      letterPart part (encode u) ≠ letterPart part (encode v) ∧
        letterAvailable F (encode u) (encode v))
    (hdegree : ∀ u, (G.degree u : ℤ) + letterPenalty d part F (encode u) = (n : ℤ) - q) :
    ctPathBound G r ↔ ∀ word, ¬ ctWordFits q d part F word := by
  classical
  have hcompare (u v : Fin n) :
      G.degree u ≤ G.degree v ↔ letterPenalty d part F (encode v) ≤
        letterPenalty d part F (encode u) := by
    have h₁ := hdegree u
    have h₂ := hdegree v
    omega
  change (∀ _ _ _, _ → _ → _) ↔ _
  rw [degree_path_bound_iff_no_increasing_embedding]
  constructor
  · intro forbid word hw
    obtain ⟨hwNamed, hwSteps, hwCapacity⟩ := hw
    have cap : ∀ c : Fin r ⊕ Fin k, (Finset.univ.filter fun j => word j = c).card ≤
        (Finset.univ.filter fun u => encode u = c).card := by
      intro c
      cases c with
      | inl i =>
          have a := hplain i
          have b := hwCapacity i
          omega
      | inr v =>
          rw [hnamed, Finset.card_le_one]
          intro j hj l hl
          exact hwNamed j l v (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hl).2
    obtain ⟨f, hf⟩ := finite_fiber_lift word encode cap
    apply forbid f
    intro j
    have h := hwSteps j
    change (letterPart part (word j.castSucc) ≠ letterPart part (word j.succ) ∧
      letterAvailable F (word j.castSucc) (word j.succ) ∧
        letterPenalty d part F (word j.succ) ≤ letterPenalty d part F (word j.castSucc)) at h
    rw [hAdj, hcompare, hf, hf]
    exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  · intro forbid f hf
    let word := encode ∘ f
    apply forbid word
    refine ⟨?_, ?_, ?_⟩
    · intro j l v hj hl
      have hsingle := Finset.card_le_one.mp (by
        rw [hnamed] : (Finset.univ.filter fun u => encode u = Sum.inr v).card ≤ 1)
      exact f.injective (hsingle (f j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        (f l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩))
    · intro j
      have hp := (hAdj _ _).mp (hf j).1
      have hd := (hcompare _ _).mp (hf j).2
      exact ⟨hp.1, hp.2, hd⟩
    · intro i
      have hc := finite_fiber_count_le word encode f (fun _ => rfl) (Sum.inl i)
      have hp := hplain i
      omega


private noncomputable def encodeVertex {n r k : ℕ}
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (u : Fin n) : Fin r ⊕ Fin k := by
  classical
  exact if h : ∃ j, named j = u then Sum.inr (Classical.choose h) else Sum.inl (part u)

private theorem encodeVertex_named_iff {n r k : ℕ}
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (u : Fin n) (j : Fin k) :
    encodeVertex part named u = Sum.inr j ↔ named j = u := by
  classical
  unfold encodeVertex
  split
  next h =>
    have he := Classical.choose_spec h
    simp only [Sum.inr.injEq]
    exact ⟨fun hu => hu ▸ he, fun hu => named.injective (he.trans hu.symm)⟩
  next h =>
    simp only [reduceCtorEq, false_iff]
    exact fun hu => h ⟨j, hu⟩

private theorem encodeVertex_part {n r k : ℕ}
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (u : Fin n) :
    letterPart (part ∘ named) (encodeVertex part named u) = part u := by
  classical
  unfold encodeVertex
  split
  next he => exact congrArg part (Classical.choose_spec he)
  next _ => rfl

private theorem encodeVertex_named_card {n r k : ℕ}
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (j : Fin k) :
    (Finset.univ.filter fun u => encodeVertex part named u = Sum.inr j).card = 1 := by
  have H : (Finset.univ.filter fun u => encodeVertex part named u = Sum.inr j) = {named j} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      encodeVertex_named_iff]
    exact eq_comm
  simp [H]

private theorem named_and_plain_card {n r k : ℕ}
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (i : Fin r) :
    (Finset.univ.filter fun j => part (named j) = i).card +
      (Finset.univ.filter fun u => encodeVertex part named u = Sum.inl i).card =
    (Finset.univ.filter fun u => part u = i).card := by
  classical
  let names := Finset.univ.filter fun j => part (named j) = i
  let others := Finset.univ.filter fun u => encodeVertex part named u = Sum.inl i
  have hdisj : Disjoint (names.map named) others := by
    rw [Finset.disjoint_left]
    intro u hu hv
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hu
    have hh := (encodeVertex_named_iff part named (named j) j).mpr rfl
    have conflict := (Finset.mem_filter.mp hv).2.symm.trans hh
    cases conflict
  have hUnion : names.map named ∪ others = Finset.univ.filter fun u => part u = i := by
    ext u
    simp only [Finset.mem_union, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      names, others]
    constructor
    · rintro (⟨j, hj, rfl⟩ | h)
      · exact hj
      · have hu := encodeVertex_part part named u
        rw [h] at hu
        exact hu.symm
    · intro h
      cases henc : encodeVertex part named u with
      | inl p =>
        have hp := encodeVertex_part part named u
        rw [henc, h] at hp
        exact Or.inr (congrArg Sum.inl hp)
      | inr j =>
        have hEq := (encodeVertex_named_iff part named u j).mp henc
        exact Or.inl ⟨j, by rwa [hEq], hEq⟩
  rw [← hUnion, Finset.card_union_of_disjoint hdisj, Finset.card_map]

private def unorderedNamed {n k : ℕ} (named : Fin k ↪ Fin n)
    (e : Fin k × Fin k) : Sym2 (Fin n) := s(named e.1, named e.2)

private theorem unorderedNamed_eq_iff {n k : ℕ} (named : Fin k ↪ Fin n)
    {e f : Fin k × Fin k} :
    unorderedNamed named e = unorderedNamed named f ↔
      (e.1 = f.1 ∧ e.2 = f.2) ∨ (e.1 = f.2 ∧ e.2 = f.1) := by
  simp only [unorderedNamed, Sym2.eq_iff, named.injective.eq_iff]

private theorem unorderedNamed_card {n k : ℕ} (named : Fin k ↪ Fin n)
    (F : Finset (Fin k × Fin k)) (hord : ∀ e ∈ F, e.1 < e.2) :
    (F.image (unorderedNamed named)).card = F.card := by
  apply Finset.card_image_of_injOn
  intro e he f hf h
  rcases (unorderedNamed_eq_iff named).mp h with h | h
  · exact Prod.ext h.1 h.2
  · have h₁ := hord e he
    have h₂ := hord f hf
    omega

private theorem unorderedNamed_incident {n k : ℕ} (named : Fin k ↪ Fin n)
    (F : Finset (Fin k × Fin k)) (hord : ∀ e ∈ F, e.1 < e.2) (j : Fin k) :
    ((F.image (unorderedNamed named)).filter fun e => named j ∈ e).card =
      (F.filter fun e => e.1 = j ∨ e.2 = j).card := by
  rw [Finset.filter_image]
  have hf : (F.filter fun e => named j ∈ unorderedNamed named e) =
      (F.filter fun e => e.1 = j ∨ e.2 = j) := by
    apply Finset.filter_congr
    intro e _
    simp [unorderedNamed, Sym2.mem_iff, named.injective.eq_iff, eq_comm]
  rw [hf]
  apply unorderedNamed_card
  intro e he
  exact hord e (Finset.mem_filter.mp he).1

private theorem unorderedNamed_mem_pair {n k : ℕ} (named : Fin k ↪ Fin n)
    (F : Finset (Fin k × Fin k)) (j l : Fin k) :
    s(named j, named l) ∈ F.image (unorderedNamed named) ↔ (j,l) ∈ F ∨ (l,j) ∈ F := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e, he, hh⟩
    change unorderedNamed named e = unorderedNamed named (j,l) at hh
    rcases (unorderedNamed_eq_iff named).mp hh with h | h
    · exact Or.inl ((Prod.ext h.1 h.2) ▸ he)
    · have hpair : e = (l,j) := Prod.ext h.1 h.2
      exact Or.inr (hpair ▸ he)
  · rintro (h | h)
    · exact ⟨(j,l), h, rfl⟩
    · exact ⟨(l,j), h, Sym2.eq_swap⟩


private theorem degree_add_missing {V : Type*} [Fintype V] [DecidableEq V]
    (A G : SimpleGraph V) [DecidableRel A.Adj] [DecidableRel G.Adj] (h : G ≤ A) (u : V) :
    G.degree u + ((A.edgeFinset \ G.edgeFinset).filter fun e => u ∈ e).card = A.degree u := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, ← SimpleGraph.card_incidenceFinset_eq_degree]
  have he : (A.edgeFinset \ G.edgeFinset).filter (fun e => u ∈ e) =
      A.incidenceFinset u \ G.incidenceFinset u := by
    rw [SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.incidenceFinset_eq_filter]
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    tauto
  rw [he, add_comm]
  apply Finset.card_sdiff_add_card_eq_card
  rw [SimpleGraph.incidenceFinset_eq_filter, SimpleGraph.incidenceFinset_eq_filter]
  exact Finset.filter_subset_filter _ (SimpleGraph.edgeFinset_mono h)

private theorem representation_paths_from_missing {r k q n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (d : Fin r → ℤ)
    (part : Fin n → Fin r) (named : Fin k ↪ Fin n) (F : Finset (Fin k × Fin k))
    (hpart : ∀ ⦃u v⦄, G.Adj u v → part u ≠ part v)
    (hord : ∀ e ∈ F, e.1 < e.2)
    (hc : ∀ i, ((Finset.univ.filter fun u => part u = i).card : ℤ) = (q : ℤ) + d i)
    (hm : F.image (unorderedNamed named) = (crossPartGraph part).edgeFinset \ G.edgeFinset) :
    ctPathBound G r ↔ ∀ word, ¬ ctWordFits q d (part ∘ named) F word := by
  classical
  let encode := encodeVertex part named
  let miss := F.image (unorderedNamed named)
  have hpartG : G ≤ crossPartGraph part := fun _ _ h => hpart h
  have hcross (u : Fin n) : (crossPartGraph part).degree u =
      n - (Finset.univ.filter fun v => part v = part u).card := by
    simpa using crossPartGraph_degree part u
  have hmiss (u v : Fin n) :
      s(u,v) ∈ miss ↔ part u ≠ part v ∧ ¬ G.Adj u v := by
    rw [show miss = (crossPartGraph part).edgeFinset \ G.edgeFinset from hm]
    rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, SimpleGraph.mem_edgeSet]
    rfl
  have hnamely (u v : Fin n) :
      s(u,v) ∉ miss ↔ letterAvailable F (encode u) (encode v) := by
    have restrict (a b : Fin n) (h : s(a,b) ∈ miss) : ∃ i, named i = a := by
      obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
      change s(named e.1, named e.2) = s(a,b) at he
      rcases Sym2.eq_iff.mp he with he | he
      · exact ⟨e.1, he.1⟩
      · exact ⟨e.2, he.2⟩
    cases hu : encode u with
    | inl i =>
      simp only [letterAvailable, iff_true]
      intro h
      obtain ⟨j, hj⟩ := restrict u v h
      have hcontra := (encodeVertex_named_iff part named u j).mpr hj
      rw [show encodeVertex part named u = Sum.inl i from hu] at hcontra
      cases hcontra
    | inr i =>
      cases hv : encode v with
      | inl j =>
        simp only [letterAvailable, iff_true]
        intro h
        have hs : s(v,u) ∈ miss := Sym2.eq_swap ▸ h
        obtain ⟨l, hl⟩ := restrict v u hs
        have hcontra := (encodeVertex_named_iff part named v l).mpr hl
        rw [show encodeVertex part named v = Sum.inl j from hv] at hcontra
        cases hcontra
      | inr j =>
        have hi := (encodeVertex_named_iff part named u i).mp hu
        have hj := (encodeVertex_named_iff part named v j).mp hv
        rw [← hi, ← hj]
        change s(named i,named j) ∉ F.image (unorderedNamed named) ↔ _
        rw [unorderedNamed_mem_pair]
        exact not_or
  apply representation_paths G d (part ∘ named) F encode
  · exact encodeVertex_named_card part named
  · intro i
    have hh := named_and_plain_card part named i
    exact (congrArg Int.ofNat hh).trans (hc i)
  · intro u v
    rw [← hnamely, hmiss, encodeVertex_part, encodeVertex_part]
    exact ⟨fun h => ⟨hpart h, fun hm => hm.2 h⟩, fun h => by
      by_contra hn
      exact h.2 ⟨h.1, hn⟩⟩
  · intro u
    have hdeg := degree_add_missing _ G hpartG u
    rw [← hm, hcross] at hdeg
    let a := (Finset.univ.filter fun v => part v = part u).card
    have ha : a ≤ n := by
      simpa [a] using Finset.card_filter_le Finset.univ (fun v => part v = part u)
    change G.degree u + (miss.filter fun e => u ∈ e).card = n - a at hdeg
    have hcount :
        ((miss.filter fun e => u ∈ e).card : ℤ) = Sum.elim (fun _ => (0 : ℤ)) (fun v =>
          (F.filter fun e => e.1 = v ∨ e.2 = v).card) (encode u) := by
      cases hu : encode u with
      | inl i =>
        simp only [Sum.elim_inl]
        have hz : (miss.filter fun e => u ∈ e) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro e he
          obtain ⟨he, huedge⟩ := Finset.mem_filter.mp he
          obtain ⟨ee, _, rfl⟩ := Finset.mem_image.mp he
          change u ∈ s(named ee.1, named ee.2) at huedge
          obtain ⟨j, hj⟩ : ∃ j, named j = u := by
            rcases Sym2.mem_iff.mp huedge with h | h
            · exact ⟨ee.1, h.symm⟩
            · exact ⟨ee.2, h.symm⟩
          have hinr := (encodeVertex_named_iff part named u j).mpr hj
          rw [show encodeVertex part named u = Sum.inl i from hu] at hinr
          cases hinr
        simp [hz]
      | inr j =>
        have he := (encodeVertex_named_iff part named u j).mp hu
        rw [← he]
        simp only [Sum.elim_inr]
        exact congrArg Int.ofNat (unorderedNamed_incident named F hord j)
    have hs := hc (part u)
    change (a : ℤ) = (q : ℤ) + d (part u) at hs
    unfold letterPenalty
    rw [encodeVertex_part, ← hcount]
    omega


private theorem compress_missing_edges {n : ℕ} (A : Finset (Sym2 (Fin n)))
    (hdiag : ∀ e ∈ A, ¬ e.IsDiag) :
    ∃ (k : ℕ) (named : Fin k ↪ Fin n) (F : Finset (Fin k × Fin k)),
      k ≤ 2 * A.card ∧ (∀ e ∈ F, e.1 < e.2) ∧ F.image (unorderedNamed named) = A := by
  classical
  let ends := A.biUnion Sym2.toFinset
  let k := ends.card
  let label : ends ≃ Fin k := ends.equivFinOfCardEq rfl
  let named : Fin k ↪ Fin n := label.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let F : Finset (Fin k × Fin k) :=
    Finset.univ.filter (fun e => e.1 < e.2 ∧ unorderedNamed named e ∈ A)
  have hEnd (e : Sym2 (Fin n)) (he : e ∈ A) {u : Fin n} (hu : u ∈ e) : u ∈ ends :=
    Finset.mem_biUnion.mpr ⟨e, he, Sym2.mem_toFinset.mpr hu⟩
  have hLookup (u : Fin n) (hu : u ∈ ends) : named (label ⟨u, hu⟩) = u := by
    change (label.symm (label ⟨u, hu⟩)).val = u
    rw [Equiv.symm_apply_apply]
  refine ⟨k, named, F, ?_, ?_, ?_⟩
  · calc
      k ≤ ∑ e ∈ A, e.toFinset.card := Finset.card_biUnion_le
      _ = 2 * A.card := by
        have h : (∑ e ∈ A, e.toFinset.card) = A.card * 2 :=
          Finset.sum_const_nat fun e he => Sym2.card_toFinset_of_not_isDiag _ (hdiag e he)
        omega
  · intro e he
    exact (Finset.mem_filter.mp he).2.1
  · ext e
    constructor
    · rintro h
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hf).2.2
    · revert e
      refine Sym2.ind ?_
      intro u v he
      have hu := hEnd _ he (u := u) (by simp [Sym2.mem_iff])
      have hv := hEnd _ he (u := v) (by simp [Sym2.mem_iff])
      let j := label ⟨u, hu⟩
      let l := label ⟨v, hv⟩
      have hj : named j = u := hLookup u hu
      have hl : named l = v := hLookup v hv
      have hne : j ≠ l := by
        intro eq
        have huv := hj.symm.trans ((congrArg named eq).trans hl)
        exact hdiag _ he (by simp [huv])
      apply Finset.mem_image.mpr
      rcases lt_or_gt_of_ne hne with hjl | hlj
      · have heq : unorderedNamed named (j,l) = s(u,v) := by simp [unorderedNamed, hj, hl]
        exact ⟨(j,l), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjl, heq ▸ he⟩, heq⟩
      · have heq : unorderedNamed named (l,j) = s(u,v) := by
          simp only [unorderedNamed]
          rw [hj, hl]
          exact Sym2.eq_swap
        exact ⟨(l,j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlj, heq ▸ he⟩, heq⟩


private theorem sum_part_sizes {r n : ℕ} (part : Fin n → Fin r) :
    (∑ i : Fin r, (Finset.univ.filter fun u => part u = i).card) = n := by
  simpa using (Finset.card_eq_sum_card_fiberwise (f := part) (s := Finset.univ)
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm

private theorem exceptional_to_arithmetic {r n s q : ℕ} (hs : s < r)
    (hn : n = (r + 1).choose 2 + r * q + s)
    (hE : ctExceptional r n) : ctAccepts r s q := by
  classical
  obtain ⟨_, G, adj_dec, part, hSurj, hPart, ⟨u, v, huv, hNonadj⟩, hPath, hBench⟩ := hE
  let _ : DecidableRel G.Adj := adj_dec
  let B := ctSquareBudget r s
  let A := (crossPartGraph part).edgeFinset \ G.edgeFinset
  let a : Fin r → ℕ := fun i => (Finset.univ.filter fun v => part v = i).card
  let d : Fin r → ℤ := fun i => (a i : ℤ) - q
  have hBudget : (∑ i, (d i).natAbs ^ 2) + 2 * A.card < B :=
    (exceptional_graph_budget hs hn G part hPart).mp hBench
  have hSum : (∑ i, d i) = (((r + 1).choose 2 + s : ℕ) : ℤ) := by
    simp only [d, Finset.sum_sub_distrib, ← Nat.cast_sum, show (∑ i, a i) = n from sum_part_sizes part,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp [hn]; ring
  have hA : A.Nonempty := by
    refine ⟨s(u,v), ?_⟩
    simpa only [A, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
      (show (crossPartGraph part).Adj u v ∧ ¬ G.Adj u v from ⟨huv, hNonadj⟩)
  have hDiag (e) (he : e ∈ A) : ¬ e.IsDiag :=
    (crossPartGraph part).not_isDiag_of_mem_edgeFinset (Finset.mem_sdiff.mp he).1
  obtain ⟨k, named, F, hk, hOrd, hImage⟩ := compress_missing_edges A hDiag
  have hCard : F.card = A.card := by rw [← unorderedNamed_card named F hOrd, hImage]
  have hF : F.Nonempty := Finset.card_pos.mp (hCard ▸ Finset.card_pos.mpr hA)
  have hCross (e) (he : e ∈ F) : part (named e.1) ≠ part (named e.2) := by
    have h : unorderedNamed named e ∈ A := hImage ▸ Finset.mem_image_of_mem _ he
    have he := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp h).1
    change s(named e.1, named e.2) ∈ (crossPartGraph part).edgeSet at he
    rwa [SimpleGraph.mem_edgeSet] at he
  have hCount (i : Fin r) : (a i : ℤ) = (q : ℤ) + d i := by dsimp [d]; omega
  have hWords := (representation_paths_from_missing (q := q) G d part named F
    hPart hOrd hCount hImage).mp hPath
  have hFit : ctPrototypeFits q d (part ∘ named) := by
    intro i
    have hnamed := named_and_plain_card part named i
    change (Finset.univ.filter fun j => part (named j) = i).card +
      (Finset.univ.filter fun u => encodeVertex part named u = Sum.inl i).card = a i at hnamed
    have hpos : 1 ≤ a i := by
      obtain ⟨v, hv⟩ := hSurj i
      exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
    have hci := hCount i
    change max 1 (↑(Finset.univ.filter fun j => part (named j) = i).card : ℤ) ≤ _
    rw [← hci]
    exact max_le (by exact_mod_cast hpos) (by exact_mod_cast (show
      (Finset.univ.filter fun j => part (named j) = i).card ≤ a i from by omega))
  have hAbs (i : Fin r) : (d i).natAbs ≤ B := by
    have hSingle : (d i).natAbs ^ 2 ≤ ∑ x, (d x).natAbs ^ 2 :=
      Finset.single_le_sum (f := fun x => (d x).natAbs ^ 2)
        (fun x _ => Nat.zero_le _) (Finset.mem_univ i)
    exact (Nat.le_self_pow (by decide : (2 : ℕ) ≠ 0) _).trans (by omega)
  have hBounds (i : Fin r) : -(B : ℤ) ≤ d i ∧ d i ≤ B := by
    have h0 : (↑(d i).natAbs : ℤ) ≤ (B : ℤ) := by exact_mod_cast hAbs i
    exact abs_le.mp (by simpa only [Int.natCast_natAbs] using h0)
  let digits : Fin r → Fin (2 * B + 1) :=
    fun i => ⟨(d i + B).toNat, by have h := hBounds i; omega⟩
  have dEq : (fun i => ((digits i).val : ℤ) - (B : ℤ)) = d := by
    funext i
    dsimp only [digits]
    have h := hBounds i
    omega
  refine ⟨⟨k, by omega⟩, digits, part ∘ named, F, ?_⟩
  dsimp only
  rw [dEq]
  refine ⟨hSum, hF, fun e he => ⟨hOrd e he, hCross e he⟩,
    ?_, hFit, hWords⟩
  change (∑ i : Fin r, (((digits i).val : ℤ) - (B : ℤ)).natAbs ^ 2) + 2 * F.card < B
  simp only [congrFun dEq, hCard]
  exact hBudget


private theorem realize_parts {r k n : ℕ} (a : Fin r → ℕ) (labels : Fin k → Fin r)
    (hsum : ∑ i, a i = n)
    (hfit : ∀ i, (Finset.univ.filter fun j => labels j = i).card ≤ a i) :
    ∃ (part : Fin n → Fin r) (named : Fin k ↪ Fin n),
      part ∘ named = labels ∧
      ∀ i, (Finset.univ.filter fun v => part v = i).card = a i := by
  classical
  let p (i : Fin r) := (Finset.univ.filter fun j => labels j = i).card
  let rest (i : Fin r) := a i - p i
  have hp : ∑ i, p i = k := sum_part_sizes labels
  have hrest : ∑ i, rest i = n - k := by
    rw [show (∑ i, rest i) = (∑ i, a i) - ∑ i, p i from
      Finset.sum_tsub_distrib _ (fun i _ => hfit i), hsum, hp]
  have hkn : k ≤ n := by
    rw [← hp, ← hsum]
    exact Finset.sum_le_sum fun i _ => hfit i
  let e : (Fin k ⊕ (Σ i : Fin r, Fin (rest i))) ≃ Fin n := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin, hrest]
    omega)
  let part : Fin n → Fin r := fun u => Sum.elim labels Sigma.fst (e.symm u)
  let named : Fin k ↪ Fin n := ⟨e ∘ Sum.inl, e.injective.comp Sum.inl_injective⟩
  refine ⟨part, named, ?_, ?_⟩
  · funext j
    simp [part, named, Function.comp_def]
  · intro i
    let plain : Fin (rest i) ↪ Fin n :=
      ⟨fun j => e (Sum.inr ⟨i, j⟩), fun _ _ h => by
        simpa using e.injective h⟩
    let A := (Finset.univ.filter fun j => labels j = i).map named
    let C := Finset.univ.map plain
    have hdisj : Disjoint A C := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨l, _, he⟩ := Finset.mem_map.mp hw
      have he' : (Sum.inr ⟨i,l⟩ : Fin k ⊕ (Σ i : Fin r, Fin (rest i))) = Sum.inl j :=
        e.injective he
      cases he'
    have hsplit : (Finset.univ.filter fun v => part v = i) = A ∪ C := by
      ext u
      rw [Finset.mem_filter, Finset.mem_union]
      simp only [Finset.mem_univ, true_and]
      constructor
      · intro hpart
        cases ht : e.symm u with
        | inl j =>
          have hj : labels j = i := by simpa [part, ht] using hpart
          exact Or.inl (Finset.mem_map.mpr ⟨j, by simp [hj], by
            simpa [named, ht] using e.apply_symm_apply u⟩)
        | inr x =>
          obtain ⟨b, j⟩ := x
          have hi : b = i := by simpa [part, ht] using hpart
          subst b
          apply Or.inr
          refine Finset.mem_map.mpr ⟨j, Finset.mem_univ _, ?_⟩
          change e (Sum.inr ⟨i, j⟩) = u
          simpa only [ht] using e.apply_symm_apply u
      · intro h
        rcases h with hA | hC
        · obtain ⟨j, hj, he⟩ := Finset.mem_map.mp hA
          rw [← he]
          simpa [part, named, Function.comp_def] using (Finset.mem_filter.mp hj).2
        · obtain ⟨j, _, he⟩ := Finset.mem_map.mp hC
          rw [← he]
          change Sum.elim labels Sigma.fst (e.symm (e (Sum.inr ⟨i, j⟩))) = i
          rw [e.symm_apply_apply]
          rfl
    rw [hsplit, Finset.card_union_of_disjoint hdisj]
    simp only [A, C, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    change p i + (a i - p i) = a i
    have hi := hfit i
    change p i ≤ a i at hi
    omega

private theorem arithmetic_to_exceptional {r n s q : ℕ} (hs : s < r)
    (hn : n = (r + 1).choose 2 + r * q + s)
    (hA : ctAccepts r s q) : ctExceptional r n := by
  classical
  obtain ⟨k, digits, labels, F, hsum, hnonempty, hF, henergy, hfit, hwords⟩ := hA
  let d (i : Fin r) : ℤ := (digits i).val - (ctSquareBudget r s : ℤ)
  let a (i : Fin r) : ℕ := ((q : ℤ) + d i).toNat
  have hq (i : Fin r) : 1 ≤ (q : ℤ) + d i :=
    (le_max_left _ _).trans (hfit i)
  have ha (i : Fin r) : (a i : ℤ) = (q : ℤ) + d i := by dsimp [a]; have := hq i; omega
  have hsum_a : ∑ i, a i = n := by
    have hh : ((∑ i, a i : ℕ) : ℤ) = (n : ℤ) := by
      push_cast
      simp only [ha, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, show (∑ i, d i) = _ from hsum]
      simp [hn]
      ring
    exact_mod_cast hh
  have hpos (i : Fin r) : 0 < a i := by have := ha i; have := hq i; omega
  have hfit' (i : Fin r) : (Finset.univ.filter fun j => labels j = i).card ≤ a i := by
    have h := (le_max_right _ _).trans (hfit i)
    rw [← ha i] at h
    exact_mod_cast h
  obtain ⟨part, named, hlabels, hsize⟩ := realize_parts a labels hsum_a hfit'
  have hpart_surj : Function.Surjective part := by
    intro i
    have hp := hpos i
    rw [← hsize i] at hp
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hp
    exact ⟨u, (Finset.mem_filter.mp hu).2⟩
  let miss := F.image (unorderedNamed named)
  let K := crossPartGraph part
  let G := K \ SimpleGraph.fromEdgeSet (miss : Set (Sym2 (Fin n)))
  let _ : DecidableRel G.Adj := Classical.decRel _
  let _ : Fintype G.edgeSet := G.fintypeEdgeSet
  have hpart : ∀ ⦃u v⦄, G.Adj u v → part u ≠ part v := fun {_ _} h => h.1
  have hc (i : Fin r) :
      ((Finset.univ.filter fun v => part v = i).card : ℤ) = (q : ℤ) + d i := by
    rw [hsize, ha]
  have hcross (j l : Fin k.val) (h : s(named j,named l) ∈ miss) :
      part (named j) ≠ part (named l) := by
    have hh (x : Fin k.val) : part (named x) = labels x := congrFun hlabels x
    rw [hh j, hh l]
    rcases (unorderedNamed_mem_pair named F j l).mp h with h | h
    · exact (hF _ h).2
    · exact (hF _ h).2.symm
  have hm : miss = K.edgeFinset \ G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | h u v =>
      simp only [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        G, SimpleGraph.sdiff_adj, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe]
      change s(u,v) ∈ miss ↔ part u ≠ part v ∧ ¬ (part u ≠ part v ∧
        ¬ (s(u,v) ∈ miss ∧ u ≠ v))
      have hab (h : s(u,v) ∈ miss) : part u ≠ part v := by
        obtain ⟨pair, _, he⟩ := Finset.mem_image.mp h
        change s(named pair.1,named pair.2) = s(u,v) at he
        rcases Sym2.eq_iff.mp he with he | he
        · rw [← he.1, ← he.2]
          exact hcross _ _ (Finset.mem_image_of_mem _ (by assumption))
        · rw [← he.2, ← he.1]
          exact (hcross _ _ (Finset.mem_image_of_mem _ (by assumption))).symm
      constructor
      · intro h
        exact ⟨hab h, fun ht => ht.2 ⟨h, fun he => hab h (congrArg part he)⟩⟩
      · intro h
        by_contra hh
        exact h.2 ⟨h.1, fun hh' => hh hh'.1⟩
  have hOrd (e) (he : e ∈ F) : e.1 < e.2 := (hF e he).1
  have hcard : F.card = (K.edgeFinset \ G.edgeFinset).card := by
    rw [← hm, ← unorderedNamed_card named F hOrd]
  have hEdges := (exceptional_graph_budget hs hn G part hpart).mpr (by
    change (∑ i, ((↑(Finset.univ.filter fun v => part v = i).card : ℤ) - q).natAbs ^ 2) +
      2 * (K.edgeFinset \ G.edgeFinset).card < ctSquareBudget r s
    simp only [hc, add_sub_cancel_left, ← hcard]
    exact henergy)
  have hPath : ctPathBound G r := (representation_paths_from_missing (q := q)
    G d part named F hpart hOrd hc hm).mpr (by simpa only [hlabels] using hwords)
  obtain ⟨pair, hp⟩ := hnonempty
  refine ⟨by omega, G, inferInstance, part, hpart_surj, hpart, ?_, hPath, hEdges⟩
  have hmiss : s(named pair.1,named pair.2) ∈ miss := Finset.mem_image_of_mem _ hp
  have he := Finset.mem_sdiff.mp (hm ▸ hmiss)
  exact ⟨named pair.1, named pair.2, hcross _ _ hmiss,
    fun h => he.2 (SimpleGraph.mem_edgeFinset.mpr h)⟩


/-- The bounded word classification gives all exceptional orders and their greatest order. -/
def claim : Prop :=
  ∀ r : ℕ, 2 ≤ r →
    (∀ n : ℕ, n ∈ ctOrders r ↔ ctExceptional r n) ∧
    (match ctLargest r with
     | none => ∀ n : ℕ, ¬ ctExceptional r n
     | some m => IsGreatest {n : ℕ | ctExceptional r n} m)

/-- The classification holds for every number of parts at least two. -/
theorem result : claim := by
  classical
  intro r hr
  have hclass (n : ℕ) : n ∈ ctOrders r ↔ ctExceptional r n := by
    constructor
    · intro h
      rcases Finset.mem_biUnion.mp h with ⟨s, hs, h⟩
      rcases Finset.mem_image.mp h with ⟨q, hq, hn⟩
      exact arithmetic_to_exceptional (Finset.mem_range.mp hs) hn.symm
        (Finset.mem_filter.mp hq).2
    · intro h
      let D := (r + 1).choose 2
      have hD : D ≤ n := h.1
      let q := (n - D) / r
      let s := (n - D) % r
      have hs : s < r := Nat.mod_lt _ (by omega)
      have hdiv : r * q + s = n - D := Nat.div_add_mod _ _
      have hn : n = D + r * q + s := by omega
      have hA := exceptional_to_arithmetic hs hn h
      have hq : q < 2 * ctSquareBudget r s + r + 1 := by
        by_contra! hh
        exact exceptional_cutoff hs hh hA
      exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr hs,
        Finset.mem_image.mpr ⟨q,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, hA⟩, hn.symm⟩⟩
  refine ⟨hclass, ?_⟩
  by_cases h : (ctOrders r).Nonempty
  · simp only [ctLargest, ite_eq_left h]
    have hmem : (ctOrders r).sup id ∈ ctOrders r := by
      obtain ⟨n, hn, he⟩ := (ctOrders r).exists_mem_eq_sup h id
      simpa [he] using hn
    refine ⟨(hclass _).mp hmem, ?_⟩
    intro n hn
    exact Finset.le_sup (f := id) ((hclass n).mpr hn)
  · simp only [ctLargest, ite_eq_right h]
    intro n hn
    exact h ⟨n, (hclass n).mpr hn⟩

end D5.S3.Combinatorics.Graph.DegreeMonotone.CaroTuzaExceptionalOrders
