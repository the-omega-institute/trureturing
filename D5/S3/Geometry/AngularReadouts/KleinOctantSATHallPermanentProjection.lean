/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATHallPermanentProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATHallPermanentProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A strict rational p-projection from one full Hall polynomial to the generic permanent. Each Hall input is a scalar or an unmodified variable, and the projection transfers division-free circuit bounds at exactly the same gate budget. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallSingleAffineProjection
import D5.S3.Geometry.AngularReadouts.KleinOctantSATHallComplementBlock

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentProjection
set_option autoImplicit false

open Finset Equiv MvPolynomial KleinOctantSATBalancedCellPacking KleinOctantSATHallThreshold
open KleinOctantSATHallPermanentQuery (query size)
open KleinOctantSATHallComplementBlock (Board board)
open KleinOctantSATHallSingleAffineProjection (probe)
variable {n : ℕ}

def order (n : ℕ) := size (n+n)

theorem dimension (n : ℕ) : order n=164*n^2+88*n+19 := by
  rw [order,KleinOctantSATHallPermanentQuery.order]
  ring

def readout (A : Board n) : Cell (order n) → ℚ := query (board A)

theorem entry_form (p : Cell (order n)) :
    (∀ A : Board n,readout A p=readout 0 p) ∨
    ∃ u : Cell n,∀ A : Board n,readout A p=A u.1 u.2 := by
  rcases KleinOctantSATHallSingleAffineProjection.entry_form p with h|⟨q,h⟩
  · left; exact fun A => (h (board A)).trans (h (board 0)).symm
  · rcases KleinOctantSATHallComplementBlock.coordinate q with ⟨c,e⟩|⟨i,j,e⟩
    · left; intro A; simp only [readout,h,e]
    · right; exact ⟨(i,j),fun A => by simp only [readout,h,e,sub_sub_cancel]⟩

private def cellsList (n : ℕ) : List (Cell n) := List.ofFn (fun k : Fin (n*n) => finProdFinEquiv.symm k)
private def locate (p : Cell (order n)) : Option (Cell n) :=
  (cellsList n).find? (fun u => decide (readout (probe u) p≠readout 0 p))

def substitution (n : ℕ) (p : Cell (order n)) : Cell n ⊕ ℚ :=
  match locate p with
  | some u => .inl u
  | none => .inr (readout 0 p)

theorem evaluates (A : Board n) (p : Cell (order n)) :
    Sum.elim (fun u : Cell n => A u.1 u.2) id (substitution n p)=readout A p := by
  rcases entry_form p with h|⟨u,h⟩
  · have missing : locate p=none := by simp [locate,h,List.find?_eq_none]
    simp [substitution,missing,h A]
  · have inside : u∈cellsList n := List.mem_ofFn.mpr ⟨finProdFinEquiv u,symm_apply_apply _ _⟩
    have found : locate p=some u := by
      cases e : locate p with
      | none =>
        have miss := List.find?_eq_none.mp e u inside
        simp [h,probe] at miss
      | some x =>
        have hit := List.find?_some e
        by_cases same : x=u
        · simp [same]
        · simp [h,probe,same] at hit
    simp [substitution,found,h]

theorem project (n : ℕ) :
    bind₁ (OmegaMatching.leaf ∘ substitution n) (polynomial (bank (order n) (order n))) =
      Statement.perm ℚ n := by
  let : Infinite ℚ := Infinite.of_injective (fun k : ℕ => (k:ℚ)) Nat.cast_injective
  apply MvPolynomial.funext
  intro v
  let A : Board n := Matrix.of fun i j => v (i,j)
  have entries (p : Cell (order n)) :
      aeval v ((OmegaMatching.leaf ∘ substitution n) p)=readout A p := by
    have h := evaluates A p
    cases e : substitution n p with
    | inl u => simpa [Function.comp_apply,e,OmegaMatching.leaf,A] using (show v u=readout A p by simpa [e,A] using h)
    | inr q => simpa [Function.comp_apply,e,OmegaMatching.leaf] using (show q=readout A p by simpa [e] using h)
  change aeval v (bind₁ _ _) = _
  rw [aeval_bind₁,show (fun p => aeval v ((OmegaMatching.leaf ∘ substitution n) p))=readout A from funext entries]
  calc
    _ = (board A).permanent := KleinOctantSATHallPermanentQuery.single (board A)
    _ = A.permanent := KleinOctantSATHallComplementBlock.board_permanent A
    _ = _ := by simp only [Statement.perm,Matrix.permanent,map_sum,map_prod,eval_X,A,Matrix.of_apply]

theorem size_transfer {s : ℕ} (h : Statement.Computes (polynomial (bank (order n) (order n))) s) :
    Statement.Computes (Statement.perm ℚ n) s := by
  simpa only [project] using OmegaMatching.computes_project (substitution n) h

theorem lower_bound : ∃ n₀ : ℕ,∀ n≥n₀,∀ s : ℕ,Statement.Computes (polynomial (bank (order n) (order n))) s →
    Statement.Beyond (1/1600^2) n s := by
  obtain ⟨n₀,h⟩ := OmegaMatching.rationalPermanentFixed
  exact ⟨n₀,fun n hn s hs => h n hn s (size_transfer hs)⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATHallPermanentProjection
