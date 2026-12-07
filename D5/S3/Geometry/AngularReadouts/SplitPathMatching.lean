/- GID: D5/S3/Geometry/AngularReadouts/SplitPathMatching
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SplitPathMatching
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Choosing one edge at each terminal of the alternating row and column paths gives the permutation tilings and their permanent weights. -/
import D5.S3.Geometry.AngularReadouts.PermutationTiles

namespace D5.S3.Geometry.AngularReadouts.SplitPathMatching
open PermutationTiles
set_option autoImplicit false

variable {n : ℕ}

/-- An internal separator chooses the terminal on its right when its bit is true.
    The two virtual separators point away from the path. -/
structure PathMatching (direction : Fin (n + 1) → Bool) (externalEdge : Fin n → Bool) : Prop where
  first : direction 0 = false
  last : direction (Fin.last n) = true
  terminal : ∀ j, ∃! k : Fin 3,
    (![direction j.castSucc, !(direction j.succ), externalEdge j] : Fin 3 → Bool) k = true

private theorem terminal_iff (l r m : Bool) :
    (∃! k : Fin 3, (![l, !r, m] : Fin 3 → Bool) k = true) ↔
      r.toNat = l.toNat + m.toNat := by
  cases l <;> cases r <;> cases m <;>
    simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ]

theorem path_iff {direction : Fin (n + 1) → Bool} {externalEdge : Fin n → Bool} :
    PathMatching direction externalEdge ↔ Line direction externalEdge := by
  constructor
  · intro h
    exact ⟨h.first, h.last, fun j => (terminal_iff _ _ _).1 (h.terminal j)⟩
  · intro h
    exact ⟨h.start, h.finish, fun j => (terminal_iff _ _ _).2 (h.step j)⟩

/-- The matrix edge joins terminal j of row i to terminal i of column j.
    Suppressed completion edges play no part in the surviving matchings. -/
def Supports (g : Grid n) : Prop :=
  (∀ i, PathMatching (g.hor i) (g.mark i)) ∧
    ∀ j, PathMatching (g.ver j) (fun i => g.mark i j)

abbrev Witness (n : ℕ) := {g : Grid n // Supports g}

def tilingEquiv (n : ℕ) : Witness n ≃ Tiling n where
  toFun a := ⟨a.val, fun i => path_iff.mp (a.property.1 i), fun j => path_iff.mp (a.property.2 j)⟩
  invFun g := ⟨g.val, fun i => path_iff.mpr (g.property.1 i), fun j => path_iff.mpr (g.property.2 j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every permutation extends uniquely to the matching choices on all of the paths. -/
noncomputable def permutationEquiv (n : ℕ) : Witness n ≃ Equiv.Perm (Fin n) :=
  (tilingEquiv n).trans (tileEquiv n)

noncomputable instance : Fintype (Witness n) := Fintype.ofEquiv _ (tilingEquiv n).symm

theorem sum_eq_permanent {R : Type*} [CommSemiring R] (X : Matrix (Fin n) (Fin n) R) :
    (∑ a : Witness n, ∏ j, ∏ i, if a.val.mark i j then X i j else 1) = X.permanent := by
  classical
  rw [← partition_eq_permanent]
  exact (tilingEquiv n).sum_comp (weight X)

end D5.S3.Geometry.AngularReadouts.SplitPathMatching
