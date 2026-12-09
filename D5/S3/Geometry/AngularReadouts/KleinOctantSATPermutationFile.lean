/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATPermutationFile
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATPermutationFile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An explicit unary-indexed SAT file lists one column clause and each necessary row exclusion for a permutation board. Its used variables are exactly the board cells and the encoded file has polynomial bit length. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATProjectionSize
import D5.S3.Geometry.AngularReadouts.KleinOctantRookMasks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATPermutationFile
set_option autoImplicit false

open Complexity KleinOctantRookMasks KleinOctantLiteralListReduction KleinOctantSATPadding
variable {q : ℕ}

private def pairsList (q : ℕ) : List (Pair q) :=
  ((List.finRange q) ×ˢ (List.finRange q)).filterMap fun p =>
    if h : p.1<p.2 then some ⟨p,h⟩ else none

private theorem mem_pairs (p : Pair q) : p∈pairsList q := by
  rw [pairsList,List.mem_filterMap]
  exact ⟨p.val,List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩,by simp [p.property]⟩

private def exclusions (q : ℕ) := (List.finRange q) ×ˢ (pairsList q)
def tests (q : ℕ) : List (Test q) :=
  (List.finRange q).map Sum.inl ++ (exclusions q).map Sum.inr

theorem mem_tests (r : Test q) : r∈tests q := by
  rcases r with j|⟨i,p⟩ <;> simp [tests,exclusions,mem_pairs]

def lit (t : Fin (q*q)) (p : Bool) : SAT.Literal := ⟨t.val,p⟩
def clause : Test q → SAT.Clause
  | .inl j => List.ofFn fun i => lit (cell i j) true
  | .inr (i,p) => [lit (cell i p.val.1) false,lit (cell i p.val.2) false]

def file (q : ℕ) : SAT.CNF := (tests q).map clause
abbrev lengthBits (q : ℕ) := (SAT.encode (file q)).length

theorem literal_mem (r : Test q) (t : Fin (q*q)) (p : Bool) :
    lit t p∈clause r ↔ mask r t=true ∧ p=polarity r := by
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective t
  have eq (a b : Fin (q*q)) (x y : Bool) : lit a x=lit b y ↔ a=b ∧ x=y := by
    simp [lit,Fin.ext_iff]
  rcases r with k|⟨k,s⟩
  · simp [clause,mask,polarity,List.mem_ofFn,eq,cell,eq_comm]
  · simp only [clause,mask,polarity,Sum.elim_inr,List.mem_cons,List.not_mem_nil,or_false,eq,decide_eq_true_eq]
    tauto

theorem literal_bound (r : Test q) (l : SAT.Literal) (hl : l∈clause r) : l.var<q*q := by
  rcases r with j|⟨i,p⟩
  · obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hl
    exact (cell k j).isLt
  · simp only [clause,List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl|rfl <;> exact Fin.isLt _

private theorem col_mem (t : Fin (q*q)) :
    lit t true ∈ clause (.inl (finProdFinEquiv.symm t).2) := by
  apply (literal_mem ..).2
  simp [mask,polarity]

def usedCell (t : Fin (q*q)) : Used (incidence (file q)) := by
  let r : Test q := .inl (finProdFinEquiv.symm t).2
  have mem : clause r∈file q := List.mem_map_of_mem (mem_tests r)
  have hl := col_mem t
  exact ⟨⟨t.val,index_lt mem hl⟩,(occurs_iff ..).2 ⟨clause r,mem,true,hl⟩⟩

def cells (q : ℕ) : Fin (q*q) ≃ Used (incidence (file q)) where
  toFun := usedCell
  invFun j := ⟨j.val.val,by
    obtain ⟨a,mem,p,hl⟩ := (occurs_iff ..).1 j.property
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp mem
    exact literal_bound r _ hl⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem write_bound {α : Type} (xs : List α) (enc : α → SAT.Word) (B : ℕ)
    (h : ∀ x∈xs, (enc x).length≤B) : (SAT.writeValues enc xs).length≤xs.length*B := by
  induction xs with
  | nil => simp [SAT.writeValues]
  | cons x xs ih =>
    simp only [SAT.writeValues,List.length_append,List.length_cons,Nat.add_mul,one_mul]
    have := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem append_cost {α : Type} (xs ys : List α) (enc : α → SAT.Word) :
    SAT.writeValues enc (xs++ys)=SAT.writeValues enc xs++SAT.writeValues enc ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [SAT.writeValues,ih,List.append_assoc]

theorem size (q : ℕ) : lengthBits q≤10*(q+1)^5 := by
  let cs : List SAT.Clause := (List.finRange q).map (fun j => clause (.inl j))
  let ns : List SAT.Clause := (exclusions q).map (fun p => clause (.inr p))
  have cat : file q=cs++ns := by simp [file,tests,cs,ns,List.map_map,Function.comp_def]
  have a : cs.length=q := by simp [cs]
  have b : ns.length≤q^3 := by
    have bound := List.length_filterMap_le (l:=(List.finRange q) ×ˢ (List.finRange q))
      (f:=fun p => if h : p.1<p.2 then some (⟨p,h⟩ : Pair q) else none)
    change (pairsList q).length≤((List.finRange q) ×ˢ (List.finRange q)).length at bound
    rw [List.length_product,List.length_finRange] at bound
    simpa [ns,exclusions,List.length_product,pow_succ,Nat.mul_comm,Nat.mul_assoc] using Nat.mul_le_mul_left q bound
  have row (r : Test q) : (SAT.encodeClause (clause r)).length≤(clause r).length*(q*q+3)+1 := by
    have h := write_bound (clause r) SAT.encodeLiteral (q*q+2) (fun l hl => by
      rw [SATBounds.encodeLiteral_length]; have := literal_bound r l hl; omega)
    simp only [SAT.encodeClause,SAT.writeList,List.length_append,SATBounds.writeNat_length,Nat.mul_add] at *
    omega
  have col := write_bound cs SAT.encodeClause (q*(q*q+3)+1) (by
    intro x hx; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx; simpa [clause] using row (.inl j))
  have neg := write_bound ns SAT.encodeClause (2*(q*q+3)+1) (by
    intro x hx; obtain ⟨⟨i,p⟩,_,rfl⟩ := List.mem_map.mp hx; simpa [clause] using row (.inr (i,p)))
  change (SAT.writeList SAT.encodeClause (file q)).length≤_
  rw [cat,SAT.writeList,append_cost,List.length_append,SATBounds.writeNat_length,List.length_append,List.length_append,a]
  rw [a] at col
  have large := Nat.mul_le_mul_right (2*(q*q+3)+1) b
  nlinarith [Nat.zero_le (q^4),Nat.zero_le (q^3),Nat.zero_le (q^2)]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATPermutationFile
