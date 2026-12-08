/- GID: D5/S3/Geometry/AngularReadouts/FirstArrivalProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FirstArrivalProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rays first seen in the last frame suffice for the unit-slab permanent projection and the positive two-slot evaluation of graph colorability. -/
import D5.S3.Geometry.AngularReadouts.CentralTailPolynomial
import D5.S3.Geometry.AngularReadouts.UnitSlabVisibleProjection

namespace D5.S3.Geometry.AngularReadouts.FirstArrivalProjection
open CentralTailPolynomial UnitSlabRecords UnitSlabVisibleProjection IntervalDifferenceCompiler
open AxisFramePolynomial FreeSlotPolynomial SparseSlotOrientations SparsePinnedRay
open IntervalTape IntervalSlotReader BlueprintRayAddress MvPolynomial
set_option autoImplicit false
variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Setting the last central slot to zero kills precisely the inherited summand
    in the depth decomposition. Further variables may also be specialized. -/
theorem last_zero {m : ℕ} (f : Var (m+1) → R) (ps : Pins (m+1)) (ws : List Window)
    (c : Fin 3) (b : Ray) (zero : f (Fin.last m,name (IntervalSlotReader.slot 63))=0) :
    aeval f (fresh (m:=m) (k:=1) ps ws c b)=aeval f (polynomial ps ws c b) := by
  have last : (0 : Fin 1).natAdd m=Fin.last m := Fin.ext (Nat.add_zero m)
  have tail : aeval f (suffix m 1)=0 := by simpa [suffix,Fin.prod_univ_one,last] using zero
  rw [CentralTailPolynomial.split (m:=m) (k:=1),map_add]
  split <;> simp [tail]

omit [Algebra ℚ R] in
private theorem center {m : ℕ} (v : Fin (m+1) → R) :
    row v (Fin.last m,name (IntervalSlotReader.slot 63))=0 := by
  rfl

/-- This shell has width one frame, irrespective of matrix order. -/
theorem permanent {r : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    let es := bans r
    let m := length es
    aeval (labels A) (fresh (m:=m) (k:=1) ∅ (compile es) 0 (box (m+1)))=A.permanent := by
  dsimp only
  rw [last_zero (labels A) _ _ _ _ (center _)]
  exact UnitSlabVisibleProjection.permanent A

theorem size_transfer (r s : ℕ) :
    let es := bans r
    let m := length es
    Statement.Computes (fresh (m:=m) (k:=1) ∅ (compile es) 0 (box (m+1))) s →
      Statement.Computes (Statement.perm ℚ r) s := by
  dsimp only
  intro h
  let A := Matrix.of fun i j : Fin r => (X (i,j) : MvPolynomial _ ℚ)
  have choices (p) : ∃ v : (Fin r × Fin r) ⊕ ℚ, OmegaMatching.leaf v=labels A p := by
    rcases ordinary A p with ⟨q,eq⟩|⟨i,j,eq⟩
    · exact ⟨.inr q,eq.symm⟩
    · exact ⟨.inl (i,j),eq.symm⟩
  choose ρ eq using choices
  have projected := OmegaMatching.computes_project ρ h
  rwa [show OmegaMatching.leaf ∘ ρ=labels A from funext eq,← aeval_eq_bind₁,permanent] at projected

/-- The final frame suffices for the two-slot support test on every nonempty compiled tape. -/
theorem graph {v m : ℕ} (es : List (IntervalGraphCompiler.Edge v)) (frames : IntervalGraphCompiler.length es=m+1) :
    0 < aeval (row (fun _ : Fin (m+1) => (1:ℚ))) (fresh (m:=m) (k:=1) ∅
      (IntervalGraphCompiler.compile es) 0 (box (m+1))) ↔
      ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es := by
  rw [last_zero _ _ _ _ _ (center _)]
  have h := UnitSlabVisibleProjection.graph es
  dsimp only at h
  rw [frames] at h
  exact h

end D5.S3.Geometry.AngularReadouts.FirstArrivalProjection
