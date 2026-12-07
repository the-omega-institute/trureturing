/- GID: D5/S3/Geometry/AngularReadouts/IntervalSlotTransfer
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/IntervalSlotTransfer
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting native subdivision cells with two local slot readers preserves the full record partition and the permanent projection, while a positive short ray witnesses each feasible graph. -/
import D5.S3.Geometry.AngularReadouts.IntervalBlueprintSlots
import D5.S3.Geometry.AngularReadouts.IntervalGraphCompiler
import D5.S3.Geometry.AngularReadouts.IntervalRookPermanent

namespace D5.S3.Geometry.AngularReadouts.IntervalSlotTransfer
open IntervalTape IntervalBlueprintSlots IntervalRecordCount
set_option autoImplicit false

private theorem size (bs : List Bool) : (blocks false bs).length=bs.length := by
  rw [← gates_length _ (RetainedRayFrames.offset false),read_blocks,List.length_map]

noncomputable def cells (n : ℕ) (ws : List Window) : Finset (List Block) := by
  classical
  exact ((Finset.univ : Finset (Fin n → Block)).image List.ofFn).filter (Observed ws)

theorem mem_cells (n : ℕ) (ws : List Window) (ks : List Block) :
    ks ∈ cells n ws ↔ ks.length=n ∧ Observed ws ks := by
  classical
  simp only [cells,Finset.mem_filter,Finset.mem_image,Finset.mem_univ,true_and]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨v,rfl⟩; simp
  · intro h
    subst n
    exact ⟨ks.get,by simp⟩

theorem cells_image (n : ℕ) (ws : List Window) :
    cells n ws = (records n ws).image (blocks false) := by
  classical
  ext ks
  rw [mem_cells,observed_iff,Finset.mem_image]
  constructor
  · rintro ⟨h,bs,rfl,hw⟩
    exact ⟨bs,(mem_records _ _ _).mpr ⟨(size _).symm.trans h,hw⟩,rfl⟩
  · rintro ⟨bs,h,rfl⟩
    obtain ⟨hl,hw⟩ := (mem_records _ _ _).mp h
    exact ⟨(size _).trans hl,bs,rfl,hw⟩

theorem sum_cells {R : Type*} [AddCommMonoid R] (n : ℕ) (ws : List Window) (weight : List Bool → R) :
    ∑ ks ∈ cells n ws, weight (firstMessage ks) = ∑ bs ∈ records n ws, weight bs := by
  classical
  have inj : Function.Injective (blocks false) := Function.LeftInverse.injective first_blocks
  rw [cells_image,Finset.sum_image (fun _ _ _ _ h => inj h)]
  simp only [first_blocks]

/-- The decision witness is the interior positive integer direction and its actual cell address. -/
def feasible (n : ℕ) (ws : List Window) :=
  ∃ (p : BlueprintRayAddress.Ray) (ks : List Block), BlueprintRayAddress.positive p ∧
    BlueprintRayAddress.mass p ≤ 3*2^(3*n) ∧ ks.length=n ∧
    BlueprintRayAddress.read (3*n) p=some (word ks) ∧ Observed ws ks

theorem feasible_iff (n : ℕ) (ws : List Window) :
    feasible n ws ↔ ∃ bs, bs.length=n ∧ passes ws bs := by
  constructor
  · rintro ⟨_,ks,_,_,hl,_,h⟩
    obtain ⟨bs,rfl,hw⟩ := (observed_iff _ _).mp h
    exact ⟨bs,(size _).symm.trans hl,hw⟩
  · rintro ⟨bs,hl,hw⟩
    let ks := blocks false bs
    have obs : Observed ws ks := (observed_iff _ _).mpr ⟨bs,rfl,hw⟩
    have len : ks.length=n := (size _).trans hl
    obtain ⟨hp,hr,hm⟩ := observed_ray ws ks obs
    exact ⟨_,ks,hp,len ▸ hm,len,len ▸ hr,obs⟩

theorem graph_feasible {v : ℕ} (es : List (IntervalGraphCompiler.Edge v)) :
    feasible (IntervalGraphCompiler.length es) (IntervalGraphCompiler.compile es) ↔
    ∃ c : IntervalGraphCompiler.Coloring v, IntervalGraphCompiler.Proper c es :=
  (feasible_iff _ _).trans (IntervalGraphCompiler.feasible_iff es)

open IntervalDifferenceCompiler IntervalTerminalWeight IntervalWeightedSum

noncomputable def cellFamily (n : ℕ) : MvPolynomial (IntervalRookPermanent.Coordinate n) ℚ :=
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard n)
  ∑ ks ∈ cells (length es+1) (compile es),
    let xs := firstMessage ks
    monomial (fun i => MvPolynomial.X (some i)) (decode xs) *
      (if xs[length es]?.getD false then MvPolynomial.X none else 1)

theorem same_family (n : ℕ) : cellFamily n = IntervalRookPermanent.family n := by
  unfold cellFamily IntervalRookPermanent.family padded
  dsimp only
  let es := IntervalLiteralProjection.bans (ThreeLiteralRookClauses.markedBoard n)
  exact sum_cells (R:=MvPolynomial (IntervalRookPermanent.Coordinate n) ℚ) (length es+1) (compile es)
    (fun xs => monomial (fun i => MvPolynomial.X (some i)) (decode xs) *
      (if xs[length es]?.getD false then MvPolynomial.X none else 1))

theorem permanent {n : ℕ} {R : Type*} [CommRing R] [Algebra ℚ R] (A : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.aeval (IntervalRookPermanent.projectVariable A) (cellFamily n) = A.permanent := by
  rw [same_family,IntervalRookPermanent.aeval_family]

end D5.S3.Geometry.AngularReadouts.IntervalSlotTransfer
