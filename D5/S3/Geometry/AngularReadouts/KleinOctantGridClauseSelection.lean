/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantGridClauseSelection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantGridClauseSelection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: On the full grid, imposing the local bit predicates is equivalent to the clause fiber. The equivalence checks the physical rational numerators and transfers across every choice of signed lift. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantClausePinTable
import D5.S3.Geometry.AngularReadouts.KleinOctantGridReadback

namespace D5.S3.Geometry.AngularReadouts.KleinOctantGridClauseSelection
set_option autoImplicit false

open KleinOctantClauseLayout KleinOctantClausePinTable KleinOctantClauseReduction KleinOctantClauseFiber
open KleinOctantThirdsLink KleinOctantGridReadback KleinOctantFoldedChain KleinOctantSynchronousRows
open KleinOctantClauseBits TernarySupportTransfer
variable {m n : ℕ}

def num (n : ℕ) (a : KleinOctantGridReadback.Array m) (i : Fin (m+1)) (j : Fin 107) :=
  ⌊(3*(scale m n:ℚ))*a i j⌋₊

theorem num_spec {a : KleinOctantGridReadback.Array m} (ok : on (3*scale m n) a) (i j) :
    num n a i j<2^width m n ∧ ((num n a i j:ℕ):ℚ)=3*(scale m n:ℚ)*a i j := by
  obtain ⟨t,le,eq⟩ := integer_value ok (physical i j)
  change (t:ℚ)=((3*scale m n:ℕ):ℚ)*a i j at eq
  push_cast at eq
  have e : num n a i j=t := by unfold num; rw [←eq,Nat.floor_natCast]
  exact ⟨e ▸ le.trans_lt capacity,e ▸ eq⟩

private theorem rules_cast (s : Clauses m n) (pos : Fin (m+1) → Bool) (a : KleinOctantGridReadback.Array m)
    (f : Chain m) (z : Fin (m+1) → Fin 107 → ℕ)
    (er : rootWord a (scale m n)=(z 0 (coord 4 0):ℚ))
    (ez : ∀ i j, numeral (scale m n) (f i) j=(z i j:ℚ)) :
    restrictions s pos z ↔ ((∃ x : Bits n, rootWord a (scale m n)=scale m n+(2:ℚ)^n+readWord x) ∧
      ∀ i, fixedWords (scale m n) (4^i.val) (s i) (pos i) (f i)) := by
  unfold restrictions fixedWords
  simp only [er,ez]
  apply and_congr
  · apply exists_congr; intro x; norm_cast
  · apply forall_congr'; intro i
    have hb := (blue_lt i (s i) (pos i)).le
    rw [←Nat.cast_sub (R:=ℚ) hb]
    cases h : pos i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> norm_cast

theorem selected (s : Clauses m n) (pos : Fin (m+1) → Bool) (a : KleinOctantGridReadback.Array m)
    (ok : on (3*scale m n) a) :
    (∀ i j (h : Fin (width m n)), permits s pos i j h.val ((num n a i j).testBit h.val)) ↔ keeps s pos a := by
  obtain ⟨f,hf,hg,ha⟩ := ok
  have spec := num_spec (show on (3*scale m n) a from ⟨f,hf,hg,ha⟩)
  have cast (g : Chain m) (eg : ∀ i j, (g i j).1=a i j) i j :
      numeral (scale m n) (g i) j=(num n a i j:ℚ) := by
    unfold numeral; rw [eg]; exact (spec i j).2.symm
  have row (i) : num n a i (coord 3 0)+num n a i (coord 3 1)+num n a i (coord 3 2)=3*scale m n := by
    have t := congrArg Prod.fst ((hf.1 i).2.1 (vertexRow 3))
    change (f i (coord 3 0)).1+(f i (coord 3 1)).1+(f i (coord 3 2)).1=1 at t
    simp only [ha] at t
    exact_mod_cast (show (num n a i (coord 3 0):ℚ)+num n a i (coord 3 1)+num n a i (coord 3 2)=
      3*(scale m n:ℚ) by simp only [(spec _ _).2]; linear_combination 3*(scale m n:ℚ)*t)
  rw [table_iff s pos _ (fun i j => (spec i j).1) row]
  have root : rootWord a (scale m n)=(num n a 0 (coord 4 0):ℚ) := (spec _ _).2.symm
  constructor
  · intro h
    exact ⟨f,hf,hg,ha,(rules_cast s pos a f _ root (cast f ha)).1 h⟩
  · rintro ⟨g,_,_,eg,h⟩
    exact (rules_cast s pos a g _ root (cast g eg)).2 h


end D5.S3.Geometry.AngularReadouts.KleinOctantGridClauseSelection
