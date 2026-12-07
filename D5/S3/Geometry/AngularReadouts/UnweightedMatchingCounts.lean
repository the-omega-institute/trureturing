/- GID: D5/S3/Geometry/AngularReadouts/UnweightedMatchingCounts
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnweightedMatchingCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite lists of binary weights compile into zero-one bipartite matrices with their permanent preserved and dimension controlled by the binary input lengths. -/
import D5.S3.Geometry.AngularReadouts.BinaryMatchingExtension

namespace D5.S3.Geometry.AngularReadouts.UnweightedMatchingCounts
open BinaryMatchingExtension
set_option autoImplicit false

abbrev Slot (α : Type*) := (α × α) × ℕ
def budget {α : Type*} (ps : List (Slot α)) := (ps.map fun p => p.2.size).sum
def Covers {α : Type*} (A : Matrix α α ℚ) (ps : List (Slot α)) :=
  ∀ i j, IsBit (A i j) ∨ ∃ w : ℕ, ((i,j),w) ∈ ps ∧ A i j = w

/-- A finite square zero-one matrix of bounded dimension and prescribed permanent. -/
def Realizes (q : ℚ) (cap : ℕ) : Prop :=
  ∃ (β : Type) (_f : Fintype β) (_e : DecidableEq β) (B : Matrix β β ℚ),
    Fintype.card β ≤ cap ∧ (∀ i j, IsBit (B i j)) ∧ B.permanent = q

private theorem budget_map {α β : Type} (g : α → β) (ps : List (Slot α)) :
    budget (ps.map (fun p => ((g p.1.1,g p.1.2),p.2))) = budget ps := by
  simp [budget,List.map_map,Function.comp_def]

/-- Compile all exceptional coefficients listed by position and binary weight. -/
theorem realize_slots {α : Type} [Fintype α] [DecidableEq α] (A : Matrix α α ℚ)
    (ps : List (Slot α)) (hc : Covers A ps) :
    Realizes A.permanent (Fintype.card α + 2*budget ps) := by
  match ps with
  | [] =>
    exact ⟨α,inferInstance,inferInstance,A,by simp [budget],fun i j => by simpa using hc i j,rfl⟩
  | ((r,c),w) :: tail =>
    by_cases matchWeight : A r c = w
    · let g := @old w.bits.length α
      let B := compile w.bits A r c
      let next : List (Slot (Domain w.bits.length α)) :=
        tail.map (fun p => ((g p.1.1,g p.1.2),p.2))
      have cover : Covers B next := by
        intro i j
        rcases compile_local w.bits A r c i j with h|⟨x,y,hx,hy,hne,ha⟩
        · exact Or.inl h
        rcases hc x y with hu|⟨v,hm,hv⟩
        · exact Or.inl (show IsBit (compile w.bits A r c i j) by rw [ha]; exact hu)
        have ht : ((x,y),v) ∈ tail := by
          rcases List.mem_cons.mp hm with he|ht
          · cases he
            exact False.elim (hne ⟨rfl,rfl⟩)
          · exact ht
        exact Or.inr ⟨v,hx ▸ hy ▸ List.mem_map_of_mem ht,ha.trans hv⟩
      have hp : B.permanent = A.permanent := by
        rw [show B = compile w.bits A r c from rfl,permanent_compile,value_bits]
        congr 1
        ext i j
        by_cases h : i = r ∧ j = c
        · rcases h with ⟨rfl,rfl⟩
          exact (ite_eq_left ⟨rfl,rfl⟩).trans matchWeight.symm
        · exact ite_eq_right h
      have res := realize_slots B next cover
      rw [hp,show budget next = budget tail from budget_map g tail,dimension,Nat.size_eq_bits_len] at res
      convert res using 1
      simp [budget]
      omega
    · have cover : Covers A tail := by
        intro i j
        rcases hc i j with h|⟨v,hm,hv⟩
        · exact Or.inl h
        rcases List.mem_cons.mp hm with he|ht
        · cases he
          exact False.elim (matchWeight hv)
        · exact Or.inr ⟨v,ht,hv⟩
      obtain ⟨β,f,e,B,hsize,hu,hp⟩ := realize_slots A tail cover
      exact ⟨β,f,e,B,by simp [budget] at hsize ⊢; omega,hu,hp⟩
termination_by ps.length
decreasing_by all_goals simp_all

open SignedMatchingCounts Finset

/-- Each of the two marked-row counts is the permanent of a square zero-one
matrix. Its dimension is bounded in terms of the binary rational input. -/
theorem unweighted_class {n : ℕ} (a d : Entries n) (r : Fin n) (S : Finset (Fin n)) (b : Bool) :
    Realizes (count (integer a d) r S b : ℚ) (n + 2*(n * ∑ i, rowBits a d i)) := by
  classical
  let w := integer a d
  let A := masked w r S b
  let pairs := (univ : Finset (Fin n × Fin n)).toList
  let ps : List (Slot (Fin n)) := pairs.map (fun x => (x,w x.1 x.2))
  have cover : Covers A ps := by
    intro i j
    by_cases no : i = r ∧ decide (j ∈ S) ≠ b
    · exact Or.inl (Or.inl (ite_eq_left no))
    · exact Or.inr ⟨w i j,List.mem_map.mpr ⟨(i,j),by simp [pairs],rfl⟩,ite_eq_right no⟩
  have bound : budget ps ≤ n * ∑ i, rowBits a d i := by
    simp only [budget,ps,pairs,List.map_map,Function.comp_apply,Finset.sum_map_toList]
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i : Fin n, ∑ _j : Fin n, rowBits a d i :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => integer_bits a d i j
      _ = _ := by simp [Finset.mul_sum]
  obtain ⟨β,f,e,B,hsize,hu,hp⟩ := realize_slots A ps cover
  refine ⟨β,f,e,B,?_,hu,hp.trans (masked_permanent w r S b)⟩
  simpa only [Fintype.card_fin] using hsize.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) _)

/-- For the supplied rational encoding, both counts have bounded unweighted
realizations and equality of the counts decides fixed-scale cancellation. -/
theorem fixed_zero_unweighted {n : ℕ} (a d : Entries n) (hd : ∀ i j, 0 < d i j)
    (r : Fin n) (S : Finset (Fin n)) :
    ∃ p q : ℕ, Realizes (p : ℚ) (n + 2*(n * ∑ i, rowBits a d i)) ∧
      Realizes (q : ℚ) (n + 2*(n * ∑ i, rowBits a d i)) ∧
      (GridPortPartition.partition (fun c : GridIncidence.Cell n =>
        SignedRowPartition.matrix (rational a d) r S 1 c.1 c.2) = 0 ↔ p = q) := by
  refine ⟨_,_,unweighted_class a d r S false,unweighted_class a d r S true,?_⟩
  simpa only [witness_card] using fixed_zero_iff a d hd r S

end D5.S3.Geometry.AngularReadouts.UnweightedMatchingCounts
