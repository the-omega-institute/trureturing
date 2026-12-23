/- GID: D5/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Geometry/AdjacentBlockPolytopes/WordTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered products of capacity transfer matrices count actual path and cycle dilates. -/

import D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes.HeightFibers
import D5.S3.Combinatorics.Kozlov.TransferCount
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Path and cycle counts for finite words of edge capacities. -/

set_option autoImplicit false

open scoped BigOperators
open Matrix

namespace D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes

variable {a H n : ℕ}

/-- The Kozlov initial vector on bounded block compositions. -/
def initialWeight (a H : ℕ) : Fin (H + 1) → ℕ :=
  Kozlov.uG (Finset.univ : Finset (BoundedBlock a H)) height

/-- Transfer at an edge admitting height sums at most c. -/
def heightTransfer (a H c : ℕ) : Matrix (Fin (H + 1)) (Fin (H + 1)) ℕ :=
  Kozlov.TG (Finset.univ : Finset (BoundedBlock a H)) height
    (fun r x => r.val + (height x).val ≤ c)

/-- Apply the letter transitions in the order in which the capacities occur. -/
def wordProduct (a H : ℕ) (cs : List ℕ) : Matrix (Fin (H + 1)) (Fin (H + 1)) ℕ :=
  (cs.map (heightTransfer a H)).prod

theorem wordProduct_append (cs ds : List ℕ) :
    wordProduct a H (cs ++ ds) = wordProduct a H cs * wordProduct a H ds := by
  simp [wordProduct, List.prod_append]

private theorem initialWeight_apply (ha : 0 < a) (s : Fin (H + 1)) :
    initialWeight a H s = heightWeight a s.val := by
  rw [← card_heightFiber ha s]
  simp [initialWeight, Kozlov.uG, Fintype.card_subtype]

private theorem transfer_apply (ha : 0 < a) (c : ℕ) (r s : Fin (H + 1)) :
    heightTransfer a H c r s =
      if r.val + s.val ≤ c then heightWeight a s.val else 0 := by
  unfold heightTransfer Kozlov.TG
  rw [Matrix.of_apply]
  by_cases h : r.val + s.val ≤ c
  · rw [ite_eq_left h, ← initialWeight_apply ha s]
    unfold initialWeight Kozlov.uG
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.left, fun hx => ⟨hx, hx ▸ h⟩⟩
  · rw [ite_eq_right h]
    apply Finset.card_eq_zero.mpr
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    exact fun hx => h (hx.1 ▸ hx.2)

private def Adjacent (c : Fin n → ℕ) (s : Fin (n + 1) → Fin (H + 1)) : Prop :=
  ∀ i : Fin n, (s i.castSucc).val + (s i.succ).val ≤ c i

private instance (c : Fin n → ℕ) (s : Fin (n + 1) → Fin (H + 1)) :
    Decidable (Adjacent c s) := by unfold Adjacent; infer_instance

private theorem adjacent_cons (c : Fin (n + 1) → ℕ) (r : Fin (H + 1))
    (s : Fin (n + 1) → Fin (H + 1)) :
    Adjacent c (Fin.cons r s) ↔
      r.val + (s 0).val ≤ c 0 ∧ Adjacent (fun i => c i.succ) s := by
  simp [Adjacent, Fin.forall_fin_succ, Fin.castSucc_succ]

private theorem sum_cons {α : Type*} [Fintype α] (f : (Fin (n + 1) → α) → ℕ) :
    ∑ x, f x = ∑ r : α, ∑ s : Fin n → α, f (Fin.cons r s) := by
  calc
    _ = ∑ p : α × (Fin n → α), f (Fin.cons p.1 p.2) :=
      (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α)) _ _
        (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

private theorem suffix_transfer (ha : 0 < a) (c : Fin n → ℕ)
    (r : Fin (H + 1)) (v : Fin (H + 1) → ℕ) :
    (wordProduct a H (List.ofFn c)).mulVec v r =
      ∑ s : Fin n → Fin (H + 1),
        if Adjacent c (Fin.cons r s) then
          (∏ i, heightWeight a (s i).val) *
            v ((Fin.cons r s : Fin (n + 1) → Fin (H + 1)) (Fin.last n)) else 0 := by
  induction n generalizing r with
  | zero =>
    simp [wordProduct, Adjacent, Fin.last_zero, Finset.univ_unique]
  | succ n ih =>
    rw [List.ofFn_succ, wordProduct, List.map_cons, List.prod_cons, ← wordProduct,
      ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, sum_cons]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [transfer_apply ha, ih]
    by_cases h : r.val + s.val ≤ c 0
    · rw [ite_eq_left h, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [adjacent_cons, Fin.cons_zero, h, true_and, Fin.prod_univ_succ,
        Fin.cons_succ, ← Fin.succ_last]
      split_ifs <;> simp [mul_assoc]
    · rw [ite_eq_right h, zero_mul]
      symm
      apply Finset.sum_eq_zero
      intro t _
      simp [adjacent_cons, h]

private theorem observes_word (ha : 0 < a) (c : Fin n → ℕ)
    (f : Fin (H + 1) → Fin (H + 1) → ℕ) :
    (∑ s : Fin (n + 1) → Fin (H + 1), if Adjacent c s then
        (∏ i, heightWeight a (s i).val) * f (s 0) (s (Fin.last n)) else 0) =
      ∑ r, initialWeight a H r * (wordProduct a H (List.ofFn c)).mulVec (f r) r := by
  rw [sum_cons]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [suffix_transfer ha, initialWeight_apply ha, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> simp [mul_assoc]

private theorem active_iff_adjacent (g : Shape (n + 1)) (c : Fin (n + 1) → ℕ)
    (s : Fin (n + 1) → Fin (H + 1)) :
    (∀ e, g.Active e → (s e).val + (s (next e)).val ≤ c e) ↔
      Adjacent (fun i => c i.castSucc) s ∧
        (g.cyclic = true → (s (Fin.last n)).val + (s 0).val ≤ c (Fin.last n)) := by
  have hnext (i : Fin n) : next i.castSucc = i.succ := by
    apply Fin.ext
    rw [next_val g, ite_eq_left (by exact Nat.succ_lt_succ i.isLt)]
    rfl
  have hlast : next (Fin.last n) = 0 := by
    apply Fin.ext
    rw [next_val g, ite_eq_right (by simp)]
    rfl
  rw [Fin.forall_fin_succ']
  simp only [Adjacent, hnext, hlast, Shape.Active, Fin.val_last, lt_self_iff_false, or_false]
  have hactive (i : Fin n) : g.cyclic = true ∨ i.castSucc.val + 1 < n + 1 :=
    Or.inr (Nat.succ_lt_succ i.isLt)
  simp only [hactive, true_implies]

private theorem sum_height_cases (g : Shape (n + 1)) (c : Fin (n + 1) → ℕ) :
    (∑ s : AdmissibleHeights g c H, ∏ i, heightWeight a (s.val i).val) =
      ∑ s : Fin (n + 1) → Fin (H + 1),
        if Adjacent (fun i => c i.castSucc) s ∧
            (g.cyclic = true → (s (Fin.last n)).val + (s 0).val ≤ c (Fin.last n))
        then ∏ i, heightWeight a (s i).val else 0 := by
  classical
  let p (s : Fin (n + 1) → Fin (H + 1)) :=
    ∀ e, g.Active e → (s e).val + (s (next e)).val ≤ c e
  let f (s : Fin (n + 1) → Fin (H + 1)) := ∏ i, heightWeight a (s i).val
  calc
    _ = ∑ s ∈ Finset.univ.filter p, f s :=
      (Finset.sum_subtype _ (fun _ => by simp [p]) _).symm
    _ = ∑ s, if p s then f s else 0 := Finset.sum_filter ..
    _ = _ := by simp only [p, f, active_iff_adjacent]

/-- The integer points of a path dilation are counted by its ordered transfer product. -/
theorem card_path_dilate (g : Shape (n + 1)) (hg : g.cyclic = false) (ha : 0 < a)
    {b : Fin (n + 1) → ℝ} (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ)
    (hH : ∀ e, g.Active e → edgeThreshold q (b e) ≤ H) :
    Nat.card (DilateLattice g b a q) =
      initialWeight a H ᵥ* wordProduct a H (List.ofFn fun i : Fin n =>
        edgeThreshold q (b i.castSucc)) ⬝ᵥ (fun _ => 1) := by
  classical
  rw [card_dilate_eq_heightSum g ha hb q hH, sum_height_cases]
  simp only [hg, Bool.false_eq_true, false_implies, and_true]
  rw [← Matrix.dotProduct_mulVec]
  simpa only [mul_one, dotProduct] using
    (observes_word (H := H) ha (fun i : Fin n => edgeThreshold q (b i.castSucc))
      (fun _ _ => 1))

/-- The trace counts actual labeled cycle points with the closing edge included once. -/
theorem card_cycle_dilate (g : Shape (n + 1)) (hg : g.cyclic = true) (ha : 0 < a)
    {b : Fin (n + 1) → ℝ} (hb : ∀ e, g.Active e → 0 < b e) (q : ℕ)
    (hH : ∀ e, g.Active e → edgeThreshold q (b e) ≤ H) :
    Nat.card (DilateLattice g b a q) =
      trace (wordProduct a H (List.ofFn fun i => edgeThreshold q (b i))) := by
  classical
  let c (i : Fin (n + 1)) := edgeThreshold q (b i)
  rw [card_dilate_eq_heightSum g ha hb q hH, sum_height_cases]
  change _ = trace (wordProduct a H (List.ofFn c))
  simp only [hg, true_implies]
  have hclose (s : Fin (n + 1) → Fin (H + 1)) :
      (if Adjacent (fun i => c i.castSucc) s ∧
        (s (Fin.last n)).val + (s 0).val ≤ c (Fin.last n)
      then ∏ i, heightWeight a (s i).val else 0) =
      if Adjacent (fun i => c i.castSucc) s then (∏ i, heightWeight a (s i).val) *
        (if (s (Fin.last n)).val + (s 0).val ≤ c (Fin.last n) then 1 else 0)
      else 0 := by
    by_cases h : Adjacent (fun i => c i.castSucc) s <;> simp [h]
  refine (Finset.sum_congr rfl fun s _ => hclose s).trans ?_
  rw [observes_word ha (fun i => c i.castSucc)
    (fun r s => if s.val + r.val ≤ c (Fin.last n) then 1 else 0),
    List.ofFn_succ', List.concat_eq_append, wordProduct_append, Matrix.trace]
  have hsingle : wordProduct a H [c (Fin.last n)] = heightTransfer a H (c (Fin.last n)) :=
    by simp [wordProduct]
  rw [hsingle]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [transfer_apply ha, initialWeight_apply ha]
  split_ifs <;> simp [mul_comm]

end D5.S3.Combinatorics.Geometry.AdjacentBlockPolytopes
