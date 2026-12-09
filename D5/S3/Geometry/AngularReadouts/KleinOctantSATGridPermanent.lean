/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATGridPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATGridPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid at the bit length of the explicit permutation SAT file projects onto the rational permanent with identical gate budget; the imported permanent bound transfers to this fixed-length grid family. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATPermutationFile

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATGridPermanent
set_option autoImplicit false

open MvPolynomial KleinOctantSATPermutationFile KleinOctantRookMasks KleinOctantLiteralListReduction
open KleinOctantSATPadding KleinOctantSATProjection KleinOctantSATProjectionSize KleinOctantClauseBits
open TernarySupportTransfer
variable {q : ℕ}
abbrev F (q : ℕ) := incidence (file q)
abbrev Slots (q : ℕ) := Used (F q)

private def digits (a : Slots q → Bool) (t : Fin (q*q)) : Digit :=
  finTwoEquiv.symm (a (cells q t))

private theorem row_sat (r : Test q) (a : Slots q → Bool) :
    sat (polarity r) (mask r) (digits a) ↔ ∃ t, lit t (a (cells q t))∈clause r := by
  simp only [literal_mem,sat]
  cases p : polarity r <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
    apply exists_congr <;> intro t <;> apply and_congr_right <;> intro _ <;>
    unfold digits <;> cases a (cells q t) <;> decide

private theorem valid (a : Slots q → Bool) :
    (∀ r, ∃ j, F q r j.val (a j)=true) ↔ ∀ r, sat (polarity r) (mask r) (digits a) := by
  simp only [row_sat]
  constructor
  · intro good r
    obtain ⟨k,eq⟩ := List.get_of_mem (List.mem_map_of_mem (f:=clause) (mem_tests r))
    obtain ⟨j,h⟩ := good k
    obtain ⟨t,rfl⟩ := (cells q).surjective j
    exact ⟨t,eq ▸ of_decide_eq_true h⟩
  · intro good k
    obtain ⟨r,_,eq⟩ := List.mem_map.mp (List.get_mem (file q) k)
    obtain ⟨t,ok⟩ := good r
    refine ⟨cells q t,decide_eq_true ?_⟩
    rw [←eq]
    exact ok

private def mark (σ : Equiv.Perm (Fin q)) (j : Slots q) :=
  finTwoEquiv (board σ ((cells q).symm j))

private theorem read_mark (σ : Equiv.Perm (Fin q)) : digits (mark σ)=board σ := by
  funext t
  simp [digits,mark]

private def assignment (σ : Equiv.Perm (Fin q)) : Supported (F q) :=
  ⟨mark σ,(valid _).2 (fun r => read_mark σ ▸ board_ok σ r)⟩

noncomputable def boards (q : ℕ) : Equiv.Perm (Fin q) ≃ Supported (F q) := by
  apply Equiv.ofBijective assignment
  constructor
  · intro σ τ e
    apply board_injective
    rw [←read_mark,←read_mark]
    exact congrArg digits (congrArg Subtype.val e)
  · intro a
    obtain ⟨σ,e⟩ := decode _ ((valid _).1 a.property)
    refine ⟨σ,Subtype.ext ?_⟩
    funext j
    obtain ⟨t,rfl⟩ := (cells q).surjective j
    change finTwoEquiv (board σ ((cells q).symm (cells q t)))=_
    rw [Equiv.symm_apply_apply,←e]
    exact finTwoEquiv.apply_symm_apply _

def matrixLeaf (q : ℕ) (s : Slots q × Bool) : (Fin q × Fin q) ⊕ ℚ :=
  if s.2 then .inl (finProdFinEquiv.symm ((cells q).symm s.1)) else .inr 1

private theorem monomial (σ : Equiv.Perm (Fin q)) :
    (∏ j : Slots q, OmegaMatching.leaf (matrixLeaf q (j,(boards q σ).val j)))=
      ∏ j, X (R:=ℚ) (σ j,j) := by
  classical
  rw [←(cells q).prod_comp,←finProdFinEquiv.prod_comp,Fintype.prod_prod_type,Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro j _
  have value (i : Fin q) : OmegaMatching.leaf
      (matrixLeaf q (cells q (finProdFinEquiv (i,j)),(boards q σ).val (cells q (finProdFinEquiv (i,j)))))=
      (if i=σ j then X (R:=ℚ) (i,j) else 1) := by
    change OmegaMatching.leaf (matrixLeaf q (cells q (cell i j),mark σ (cells q (cell i j))))=_
    by_cases yes : i=σ j <;> simp [matrixLeaf,mark,cell,board,yes,OmegaMatching.leaf] <;> rfl
  simp_rw [value]
  rw [Finset.prod_eq_single (σ j)]
  · simp
  · intro i _ ne; simp [ne]
  · simp

theorem assignment_projection (q : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ matrixLeaf q) (enumerator (F q))=Statement.perm ℚ q := by
  classical
  let : Fintype (Supported (F q)) := Fintype.ofFinite _
  rw [enumerator,map_sum,←(boards q).sum_comp]
  apply Finset.sum_congr rfl
  intro σ _
  simpa only [map_prod,bind₁_X_right,Function.comp_apply] using monomial σ

def direct (q : ℕ) (v : Address (lengthBits q)) : (Fin q × Fin q) ⊕ ℚ :=
  (substitution (F q) v).elim (matrixLeaf q) Sum.inr

theorem direct_range (q : ℕ) (v : Address (lengthBits q)) :
    (∃ ij, direct q v=.inl ij) ∨ direct q v=.inr 0 ∨ direct q v=.inr 1 := by
  rcases substitution_range (F q) v with ⟨⟨j,b⟩,h⟩|h|h
  · cases b <;> simp [direct,h,matrixLeaf]
  · simp [direct,h]
  · simp [direct,h]

theorem project_permanent (q : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ direct q) (gridPoly (lengthBits q))=Statement.perm ℚ q := by
  have h := assignment_projection q
  rw [←formula_projection (file q),bind₁_bind₁] at h
  convert h using 2
  apply congrArg bind₁
  funext v
  rcases eq : substitution (F q) v with s|a <;> simp [direct,eq,OmegaMatching.leaf]

theorem computes_permanent (q s : ℕ) (h : Statement.Computes (gridPoly (lengthBits q)) s) :
    Statement.Computes (Statement.perm ℚ q) s :=
  project_permanent q ▸ OmegaMatching.computes_project (direct q) h

theorem circuit_bound : ∃ q₀, ∀ q≥q₀, ∀ s, Statement.Computes (gridPoly (lengthBits q)) s →
    Statement.Beyond (1/1600^2) q s := by
  obtain ⟨q₀,lower⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨q₀,fun q hq s hc => lower q hq s (computes_permanent q s hc)⟩

theorem not_vp : gridFamily ∉ Statement.VP ℚ := by
  intro vp
  have len (q : ℕ) : lengthBits q≤q^(max (7*6) (6^7))+max (7*6) (6^7) := by
    have lim := SharedSlotBoxVP.power_envelope 7 1 q (q+4) (by simp)
    have h : 10*(q+1)^5≤(q+4)^7 := by
      calc
        _ ≤ (q+4)^2*(q+4)^5 := Nat.mul_le_mul ((by decide : 10≤4^2).trans (Nat.pow_le_pow_left (by omega) 2)) (Nat.pow_le_pow_left (by omega) _)
        _ = _ := by ring
    exact (size q).trans (h.trans lim)
  obtain ⟨d,bound⟩ := vp_transfer file _ len vp
  obtain ⟨q₀,lower⟩ := OmegaMatching.rationalPermanentFixed
  obtain ⟨q,hq,small⟩ := Paper.exists_beyond_poly (c:=(1:ℝ)/1600^2) (by norm_num) (q₀+1) d
  have circuit : Statement.Computes (enumerator (F q)) (q^d+d) := (bound q).2.2
  have per := OmegaMatching.computes_project (matrixLeaf q) circuit
  rw [assignment_projection] at per
  exact small (lower q (by omega) _ per)


end D5.S3.Geometry.AngularReadouts.KleinOctantSATGridPermanent
