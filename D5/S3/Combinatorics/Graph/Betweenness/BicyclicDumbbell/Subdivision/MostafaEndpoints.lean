/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaEndpoints
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Enumerate endpoint patterns and sort segment slots. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.Sort

open Finset
open scoped BigOperators

namespace MostafaLeaf

abbrev Endpoints (k : ℕ) := Fin k × Fin k

def endpointKey {k : ℕ} (p : Endpoints k) : ℕ :=
  p.1.val * k + p.2.val

def ports {k : ℕ} (p : Endpoints k) (v : Fin k) : ℕ :=
  (if v = p.1 then 1 else 0) + (if v = p.2 then 1 else 0)

def endpointChoices (k : ℕ) : List (Endpoints k) :=
  (List.finRange k).flatMap fun a => ((List.finRange k).filter (a ≤ ·)).map (a, ·)

theorem mem_endpointChoices {k : ℕ} {p : Endpoints k} :
    p ∈ endpointChoices k ↔ p.1 ≤ p.2 := by
  rcases p with ⟨a,b⟩
  simp [endpointChoices, List.mem_flatMap, List.mem_map, List.mem_finRange]

/-- Recursion on the number of edge slots, consuming the two ports of
each chosen pair from the remaining degree function. -/
def endpointArrays {k : ℕ} : (m : ℕ) → (Fin k → ℕ) → ℕ → List (Fin m → Endpoints k)
  | 0, degree, _ => if ∀ v, degree v = 0 then [Fin.elim0] else []
  | m + 1, degree, floor =>
    ((endpointChoices k).filter fun p =>
      decide (floor ≤ endpointKey p ∧ ∀ v, ports p v ≤ degree v)).flatMap fun p =>
        (endpointArrays m (fun v => degree v - ports p v) (endpointKey p)).map (Fin.cons p)

theorem mem_endpointArrays {k m floor : ℕ} {degree : Fin k → ℕ}
    {a : Fin m → Endpoints k} :
    a ∈ endpointArrays m degree floor ↔
      (∀ i, (a i).1 ≤ (a i).2 ∧ floor ≤ endpointKey (a i)) ∧
      (∀ i j, i < j → endpointKey (a i) ≤ endpointKey (a j)) ∧
      (∀ v, ∑ i, ports (a i) v = degree v) := by
  induction m generalizing degree floor with
  | zero =>
    have h : a = Fin.elim0 := funext fun i => Fin.elim0 i
    subst a
    by_cases hd : ∀ v, degree v = 0
    · simp [endpointArrays, Finset.univ_eq_empty, hd]
    · simp [endpointArrays, hd, Finset.univ_eq_empty, eq_comm]
  | succ m ih =>
    simp only [endpointArrays, List.mem_flatMap, List.mem_filter, mem_endpointChoices,
      decide_eq_true_eq, List.mem_map]
    constructor
    · rintro ⟨p, ⟨hp, hf, hd⟩, tail, ht, rfl⟩
      obtain ⟨ht, hs, hsum⟩ := ih.mp ht
      refine ⟨?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using And.intro hp hf
        · simpa only [Fin.cons_succ] using And.intro (ht j).1 (hf.trans (ht j).2)
      · intro i j hij
        revert hij
        refine Fin.cases ?_ (fun i' => ?_) i
        · refine Fin.cases (fun h => (lt_irrefl _ h).elim) (fun j' _ => ?_) j
          simpa only [Fin.cons_zero, Fin.cons_succ] using (ht j').2
        · refine Fin.cases (fun h => (Fin.not_lt_zero _ h).elim) (fun j' h => ?_) j
          simpa only [Fin.cons_succ] using hs i' j' (Fin.succ_lt_succ_iff.mp h)
      · intro v
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, hsum]
        exact Nat.add_sub_of_le (hd v)
    · rintro ⟨ha,hs,hd⟩
      refine ⟨a 0, ⟨(ha 0).1,(ha 0).2,?_⟩, Fin.tail a, ih.mpr ⟨?_,?_,?_⟩,
        Fin.cons_self_tail a⟩
      · intro v
        have h := hd v
        rw [Fin.sum_univ_succ] at h
        omega
      · intro i
        exact ⟨(ha i.succ).1, hs 0 i.succ (Fin.succ_pos i)⟩
      · intro i j h
        exact hs i.succ j.succ (Fin.succ_lt_succ_iff.mpr h)
      · intro v
        have h := hd v
        rw [Fin.sum_univ_succ] at h
        exact Nat.eq_sub_of_add_eq' h

/-- Every finite key function has a permutation which visits its indices
in nondecreasing order. Sorting indices preserves repeated keys. -/
theorem exists_sortPerm {m : ℕ} (key : Fin m → ℕ) :
    ∃ p : Equiv.Perm (Fin m), ∀ i j, i < j → key (p i) ≤ key (p j) := by
  let cmp (a b : Fin m) : Bool := decide (key a ≤ key b)
  let sorted := (List.finRange m).mergeSort cmp
  have hp : sorted.Perm (List.finRange m) := List.mergeSort_perm _ _
  have hl : sorted.length = m := hp.length_eq.trans List.length_finRange
  have hn : sorted.Nodup := hp.nodup_iff.mpr (List.nodup_finRange m)
  let f (i : Fin m) := sorted.get (Fin.cast hl.symm i)
  have hfi : Function.Injective f := by
    intro i j h
    apply Fin.ext
    exact hn.getElem_inj_iff.mp h
  have hfs : Function.Surjective f := by
    intro i
    have hi : i ∈ sorted := hp.mem_iff.mpr (List.mem_finRange i)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp hi
    exact ⟨Fin.cast hl j, hj⟩
  refine ⟨Equiv.ofBijective f ⟨hfi,hfs⟩, ?_⟩
  have hsort : sorted.Pairwise (fun a b => key a ≤ key b) := by
    simpa only [cmp, decide_eq_true_eq] using
      (List.pairwise_mergeSort (le := cmp)
        (by simpa only [cmp, decide_eq_true_eq] using fun a b c =>
          Nat.le_trans (n := key a) (m := key b) (k := key c))
        (by simpa only [cmp, Bool.or_eq_true, decide_eq_true_eq] using fun a b =>
          Nat.le_total (key a) (key b)) (List.finRange m))
  intro i j hij
  exact List.pairwise_iff_getElem.mp hsort i.val j.val (by omega) (by omega) hij

end MostafaLeaf
