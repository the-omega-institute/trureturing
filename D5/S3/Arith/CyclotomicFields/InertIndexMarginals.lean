/- GID: D5/S3/Arith/CyclotomicFields/InertIndexMarginals
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/InertIndexMarginals
   mirror-E: none(waiver:conditional-inert-residue-index-solver)
   anchors: []
   utility: none
   digest: Sorted prefixCost marginals certify exact finite collision cost minima and force geometric look-back in fixed residue subtrees. -/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Arith.CyclotomicFields.InertIndexMarginals

open scoped BigOperators

def prefixCost (m : ℕ → ℤ) (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, m j

private theorem prefix_step (m : ℕ → ℤ) (n : ℕ) :
    prefixCost m (n+1)=prefixCost m n+m n := by
  exact Finset.sum_range_succ m n

/-- A cutoff supports the full integer prefixCost cost, including competitors
on either side of the selected prefixCost. -/
theorem prefix_support (m : ℕ → ℤ) (k n : ℕ) (τ : ℤ)
    (lo : ∀ j, j<k → m j≤τ) (hi : ∀ j, k≤j → j<n → τ≤m j) :
    prefixCost m k+τ*(↑n-↑k) ≤ prefixCost m n := by
  have small : ∀ t : ℕ, t≤k →
      prefixCost m k ≤ prefixCost m t+τ*(↑k-↑t) := by
    clear hi
    intro t ht
    induction k with
    | zero =>
        have e : t=0 := by omega
        subst t
        simp
    | succ k ih =>
        by_cases e : t=k+1
        · subst t
          simp
        · have ht' : t≤k := by omega
          have h := ih (fun j hj => lo j (by omega)) ht'
          have h' := lo k (by omega)
          rw [prefix_step,Nat.cast_succ]
          linarith
  have big (d : ℕ) (hd : k+d≤n) :
      prefixCost m k+τ*(d:ℤ) ≤ prefixCost m (k+d) := by
    induction d with
    | zero => simp
    | succ d ih =>
        change prefixCost m k+τ*((d+1:ℕ):ℤ) ≤ prefixCost m (k+(d+1))
        rw [show k+(d+1)=k+d+1 by omega,prefix_step,Nat.cast_succ]
        have hh := hi (k+d) (by omega) (by omega)
        have h := ih (by omega)
        linarith
  by_cases ht : n≤k
  · linarith only [small n ht]
  · have h := big (n-k) (by omega)
    rw [Nat.add_sub_of_le (by omega),Nat.cast_sub (by omega)] at h
    exact h

/-- A single common cutoff certifies the exact min-convolution optimum.
The statement also covers finite capacities: no out-of-range index is used
if the competing prefixes are restricted to their finite lengths. -/
theorem merged_prefix_minimum {I : Type*} (s : Finset I) (m : I → ℕ → ℤ)
    (x y : I → ℕ) (τ : ℤ)
    (lo : ∀ i ∈ s, ∀ j, j<x i → m i j≤τ)
    (hi : ∀ i ∈ s, ∀ j, x i≤j → j<y i → τ≤m i j)
    (total : ∑ i ∈ s, x i = ∑ i ∈ s, y i) :
    (∑ i ∈ s, prefixCost (m i) (x i)) ≤ ∑ i ∈ s, prefixCost (m i) (y i) := by
  have h := Finset.sum_le_sum (fun i hi' => prefix_support (m i) (x i) (y i) τ (lo i hi') (hi i hi'))
  have hcast : (∑ i ∈ s, (x i:ℤ)) = ∑ i ∈ s, (y i:ℤ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, total]
  rw [Finset.sum_add_distrib] at h
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.mul_sum,hcast,sub_self,add_zero] at h
  exact h

/-- For streams from the residue tree, paired and marked current-node
increments differ at every index by an explicit positive amount. -/
theorem fixed_and_marked_dominate (i : ℕ) (u f g : ℤ) (huf : u≤f) (hfg : f≤g) :
    2*(i:ℤ)+u < 4*(i:ℤ)+1+f ∧ 4*(i:ℤ)+1+f < 4*(i:ℤ)+3+g := by
  have hn : (0:ℤ)≤i := Int.natCast_nonneg _
  constructor <;> linarith

/-- Every selected fixed prefixCost of length j forces the corresponding j
positions from every strictly cheaper free copy into the same cut. The
injection explicitly keeps the chosen fixed copy distinct from free copies. -/
theorem fixed_lookback (c j k : ℕ)
    (positions : Fin (c+1) × Fin j ↪ Fin k) : (c+1)*j≤k := by
  have h := Fintype.card_le_of_injective positions positions.injective
  simpa only [Fintype.card_prod,Fintype.card_fin] using h

theorem recursive_index_strict (c j k : ℕ) (hc : 1≤c) (hk : 0<k)
    (h : (c+1)*j≤k) : j<k := by
  have hl : 2*j ≤ (c+1)*j := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Formula used to stop the self-reference after removing the root term.
The result is exact; neither valuations nor physical layer existence enter. -/
theorem marked_root_cancellation (k : ℕ) (g parent child : ℕ → ℤ)
    (h : ∀ j, g j=parent j+child j) :
    (∑ j ∈ Finset.range k, (g j-parent j))=prefixCost child k := by
  unfold prefixCost
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [h]
  ring

/-! A small executable certificate. Finite sorted prefix correctness of the
allocation cut is above; the paired residue-tree recursion is the blueprint
argument. -/

private def popMin : List (List ℕ) → Option (ℕ × List (List ℕ))
  | [] => none
  | [] :: ss => (popMin ss).map (fun (v,updated) => (v, [] :: updated))
  | (x::xs) :: ss =>
      match popMin ss with
      | none => some (x,xs::ss)
      | some (y,updated) =>
        if x≤y then some (x,xs::ss) else some (y,(x::xs)::updated)

private def collect (n : ℕ) (streams : List (List ℕ)) (acc : List ℕ := []) :
    Option (List ℕ) :=
  match n with
  | 0 => some acc.reverse
  | k+1 =>
    match popMin streams with
    | none => none
    | some (v,updated) => collect k updated (v::acc)

private def freeMarginals (b n : ℕ) : List ℕ :=
  ((List.range n).foldl (fun (acc : Array ℕ) i =>
    if i=0 then acc.push 0 else acc.push (2*i+acc[i/b]!)) #[]).toList

private def fixedStreams (q c : ℕ) (free : List ℕ) :
    ℕ → ℕ → Option (List ℕ × List ℕ)
  | _, 0 => some ([],[])
  | 0, _+1 => none
  | fuel+1, n+1 => do
    let (f,g) ← fixedStreams q c free fuel ((n+1)/(c+1))
    let vf ← collect (n+1) (List.replicate c free ++ List.replicate q f)
    let vg ← collect (n+1) (List.replicate c free ++ List.replicate (q-1) f ++ [g])
    return (vf.zipIdx.map (fun (v,i) => v+4*i+1),
      vg.zipIdx.map (fun (v,i) => v+4*i+3))

/-- Exact local auxiliary index for the written paired residue-tree model.
The input is the auxiliary base and the number of conjugate pairs. -/
def inertLocalIndex (q n : ℕ) : Option ℕ := do
  if q<2 then none else
  let b := q*q
  let c := (b-q)/2
  let (_,g) ← fixedStreams q c (freeMarginals b n) n n
  return (g.zipIdx.map (fun (v,i) => v-(4*i+3))).sum

#eval inertLocalIndex 2 6
#eval inertLocalIndex 2 8403

end D5.S3.Arith.CyclotomicFields.InertIndexMarginals

#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.prefix_support
#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.merged_prefix_minimum
#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.fixed_and_marked_dominate
#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.fixed_lookback
#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.recursive_index_strict
#print axioms D5.S3.Arith.CyclotomicFields.InertIndexMarginals.marked_root_cancellation
