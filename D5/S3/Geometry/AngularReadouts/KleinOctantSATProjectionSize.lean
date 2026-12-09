/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATProjectionSize
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATProjectionSize
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The grid polynomial at encoded length L is nonzero homogeneous of explicit quadratic degree. Every satisfiable target is homogeneous of exact support size; polynomial-size circuits transfer to formula sequences without increasing gate count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATProjection
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import D5.S3.Geometry.AngularReadouts.SharedSlotBoxVP

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATProjectionSize
set_option autoImplicit false

open MvPolynomial KleinOctantSATProjection KleinOctantSATPadding KleinOctantMixedClausePairs
open KleinOctantLiteralListReduction KleinOctantUnrestrictedSum KleinOctantClauseLayout
open Complexity.SAT (CNF)
variable {n c : ℕ}

/-- The number of physical binary positions in every monomial. -/
def positions (n : ℕ) := 107*(3*n+1)*(8*n+8)

theorem address_count (n : ℕ) : Fintype.card (Address n)=2*positions n := by
  let e : Address n ≃ Fin (3*n+1) × Fin 107 × Fin (8*n+8) × Bool :=
    Equiv.prodCongr (finCongr (by ring)) (Equiv.prodCongr (Equiv.refl _)
      (Equiv.prodCongr (finCongr (by unfold width; ring)) (Equiv.refl _)))
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod]
  simp [positions]; ring

theorem grid_homogeneous (n : ℕ) : (gridPoly n).IsHomogeneous (positions n) := by
  classical
  rw [gridPoly,expansion]
  apply IsHomogeneous.sum
  intro a _
  unfold term
  have prod {k : ℕ} (f : Fin k → MvPolynomial (Address n) ℚ) (d : ℕ)
      (h : ∀ j, (f j).IsHomogeneous d) : (∏ j, f j).IsHomogeneous (k*d) := by
    simpa using IsHomogeneous.prod Finset.univ f (fun _ => d) (fun i _ => h i)
  have eq : positions n=(n+n*2+1)*(107*(width (n+n*2) (n*2+1)*1)) := by unfold positions width; ring
  rw [eq]
  apply prod
  intro i
  apply prod
  intro j
  apply prod
  exact fun h => isHomogeneous_X ℚ _

theorem enumerator_homogeneous (f : Matrix c n) :
    (enumerator f).IsHomogeneous (Fintype.card (Used f)) := by
  classical
  unfold enumerator
  apply IsHomogeneous.sum
  intro x _
  simpa using IsHomogeneous.prod Finset.univ (fun j : Used f => X (R:=ℚ) (j,x.val j))
    (fun _ => 1) (fun j _ => isHomogeneous_X ℚ _)

theorem at_one (f : Matrix c n) :
    MvPolynomial.eval (fun _ => (1:ℚ)) (enumerator f)=(Nat.card (Supported f):ℚ) := by
  classical
  let : Fintype (Supported f) := Fintype.ofFinite _
  simp [enumerator,Nat.card_eq_fintype_card]

theorem target_nonzero (f : Matrix c n) : enumerator f≠0 ↔ Nonempty (Supported f) := by
  classical
  constructor
  · intro nz
    by_contra! empty
    exact nz (by simp [enumerator])
  · intro h eq
    have cnt := at_one f
    rw [eq,map_zero] at cnt
    have := Nat.card_pos (α:=Supported f)
    exact (Nat.cast_ne_zero.mpr this.ne' : (Nat.card (Supported f):ℚ)≠0) cnt.symm

theorem grid_degree (n : ℕ) : (gridPoly n).totalDegree=positions n := by
  apply (grid_homogeneous n).totalDegree
  let f : Matrix 0 n := fun r => r.elim0
  have yes : Nonempty (Supported f) := ⟨⟨fun _ => false,fun r => r.elim0⟩⟩
  intro zero
  have e := project f (Nat.zero_le _)
  rw [zero,map_zero] at e
  exact ((target_nonzero f).2 yes) e.symm

theorem target_degree (f : Matrix c n) (sat : Nonempty (Supported f)) :
    (enumerator f).totalDegree=Fintype.card (Used f) :=
  (enumerator_homogeneous f).totalDegree ((target_nonzero f).2 sat)

theorem used_le (f : Matrix c n) : Fintype.card (Used f)≤n :=
  (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans_eq (Fintype.card_fin n)

theorem rows_le_bits (f : CNF) : f.length≤(Complexity.SAT.encode f).length := by
  simp only [Complexity.SAT.encode,Complexity.SAT.writeList,List.length_append,Complexity.SATBounds.writeNat_length]
  omega

theorem formula_projection (f : CNF) :
    bind₁ (OmegaMatching.leaf ∘ substitution (incidence f)) (gridPoly (Complexity.SAT.encode f).length)=
      enumerator (incidence f) := project _ (rows_le_bits f)

noncomputable def gridFamily : Statement.Family ℚ where
  vars := Address
  poly := gridPoly

noncomputable def assignments (seq : ℕ → CNF) : Statement.Family ℚ where
  vars k := Used (incidence (seq k)) × Bool
  poly k := enumerator (incidence (seq k))

/-- File lengths may depend on the family index, subject only to a polynomial bound. -/
theorem vp_transfer (seq : ℕ → CNF) (b : ℕ)
    (len : ∀ k, (Complexity.SAT.encode (seq k)).length≤k^b+b)
    (vp : gridFamily ∈ Statement.VP ℚ) : assignments seq ∈ Statement.VP ℚ := by
  obtain ⟨d,hd⟩ := vp
  refine ⟨max ((d+2)*(b+5)) ((b+5)^(d+2)),fun k => ?_⟩
  let f := incidence (seq k)
  let L := (Complexity.SAT.encode (seq k)).length
  have lim : L≤k^b+b := len k
  have env := SharedSlotBoxVP.power_envelope (d+2) b k (L+2) (by omega)
  have g : d≤(L+2)^d := (Nat.lt_two_pow_self (n:=d)).le.trans (Nat.pow_le_pow_left (by omega) d)
  have base : L^d≤(L+2)^d := Nat.pow_le_pow_left (by omega) d
  have gates : L^d+d≤(L+2)^(d+2) := by
    rw [pow_add]
    have step := Nat.mul_le_mul_left ((L+2)^d) (show 2≤(L+2)^2 by nlinarith)
    omega
  have double : 2*L≤(L+2)^(d+2) := (show 2*L≤(L+2)^2 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by omega))
  have used : Fintype.card (Used f)≤L := used_le _
  have budget := (hd L).2.2
  have circuit := computes f (rows_le_bits _) (L^d+d) budget
  change Fintype.card (Used f × Bool)≤_ ∧ (enumerator f).totalDegree≤_ ∧ Statement.Computes (enumerator f) _
  rw [Fintype.card_prod,Fintype.card_bool]
  exact ⟨(by omega : Fintype.card (Used f)*2≤2*L).trans (double.trans env),
    (enumerator_homogeneous f).totalDegree_le.trans (used.trans ((by omega : L≤2*L).trans (double.trans env))),
    Nc.Computes.mono circuit (gates.trans env)⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATProjectionSize
