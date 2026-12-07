/- GID: D5/S3/Geometry/AngularReadouts/ThreeLiteralClauseFactors
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ThreeLiteralClauseFactors
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: With the variable vertices covered exactly once, each residual block is the concrete seven-node clause minor. -/
import D5.S3.Geometry.AngularReadouts.ThreeLiteralEndpoints
import Mathlib.Data.List.NodupEquivFin

namespace D5.S3.Geometry.AngularReadouts.ThreeLiteralClauseFactors
open ThreeLiteralClausePermanent ThreeLiteralWireContraction ThreeLiteralSourceMatrix ThreeLiteralResidualMatching
open ThreeLiteralEndpoints Finset
open scoped Classical
set_option autoImplicit false
variable {n m : ℕ}

theorem matching_reindex {C R C' R' : Type*} [Fintype C] [Fintype R] [Fintype C'] [Fintype R']
    [DecidableEq C] [DecidableEq R] [DecidableEq C'] [DecidableEq R']
    (u : C' ≃ C) (v : R' ≃ R) (A : R → C → ℤ) :
    matching A = matching (fun i j => A (v i) (u j)) := by
  unfold matching
  rw [← (u.equivCongr v).sum_comp]
  apply sum_congr rfl
  intro e _
  rw [← u.prod_comp]
  simp

abbrev Free (s : Side) (L : Layout n m) (x : Edges L) := ((Set.range (usedPoint s L x))ᶜ : Set _)
abbrev Block (s : Side) (L : Layout n m) (x : Edges L) (b : Option (Fin m)) :=
  Fiber (fun v : Free s L x => owner v.val) b

private def asBlock (s : Side) (L : Layout n m) (x : Edges L) (c : Fin m) :
    {i // i ∈ nodes s L x c} ≃ Block s L x (some c) where
  toFun i := ⟨⟨.inr (c,i.val),(free_clause s L x c _).mpr i.property⟩,rfl⟩
  invFun := fun
    | ⟨⟨.inr (d,i),hi⟩,h⟩ => by
      obtain rfl := Option.some.inj (show some d = some c from h)
      exact ⟨i,(free_clause _ _ _ _ _).mp hi⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v,hv⟩,h⟩
    cases v with
    | inl _ => cases h
    | inr p =>
      obtain ⟨d,i⟩ := p
      obtain rfl := Option.some.inj (show some d = some c from h)
      rfl

private def blockIndex (s : Side) (L : Layout n m) (x : Edges L) (c : Fin m) :
    Fin (nodes s L x c).length ≃ Block s L x (some c) :=
  (List.Nodup.getEquiv (nodes s L x c) (by apply List.Nodup.filter; exact List.nodup_finRange 7)).trans (asBlock s L x c)

private theorem rectangular_signature (ins outs : Mask) :
    matching (fun (i : Fin (remaining outputRow outs).length) (j : Fin (remaining inputCol ins).length) =>
      matrix ((remaining outputRow outs).get i) ((remaining inputCol ins).get j)) = signature ins outs := by
  unfold signature
  dsimp only
  split
  next h =>
    let u := finCongr h
    exact (matching_reindex u (Equiv.refl _) _).trans (by rfl)
  next h => exact matching_card_ne _ (by simpa using Ne.symm h)

noncomputable def blockWeight (L : Layout n m) (x : Edges L) (b : Option (Fin m)) :=
  matching (fun (r : Block .row L x b) (c : Block .col L x b) => internal r.val.val c.val.val)

theorem clause_factor (L : Layout n m) (x : Edges L) (c : Fin m) :
    blockWeight L x (some c) =
      signature (mask (fun i => incoming L x (c,i))) (mask (fun i => outgoing L x (c,i))) := by
  unfold blockWeight
  rw [matching_reindex (blockIndex .col L x c) (blockIndex .row L x c)]
  have h (r : Fin (nodes .row L x c).length) (j : Fin (nodes .col L x c).length) :
      internal ((blockIndex .row L x c r).val.val) ((blockIndex .col L x c j).val.val) =
        matrix ((nodes .row L x c).get r) ((nodes .col L x c).get j) := by
    change (if c = c then _ else 0) = _
    exact ite_eq_left rfl
  simp only [h]
  exact rectangular_signature _ _

private theorem empty_root_block (s : Side) (L : Layout n m) (x : Edges L) (h : balanced s L x) :
    IsEmpty (Block s L x none) := by
  refine ⟨?_⟩
  rintro ⟨⟨w,hw⟩,eq⟩
  cases w with
  | inl v => exact hw (((balanced_iff s L x).mp h).2 v)
  | inr _ => cases eq

theorem selected_of_rootOK (L : Layout n m) (x : Edges L) (h : rootOK L x) :
    (selected L x).permanent = mass L x := by
  have hr : balanced .row L x := fun v => (h v).1
  have hc : balanced .col L x := fun v => (h v).2
  rw [selected_peel L x ((balanced_iff .row L x).mp hr).1 ((balanced_iff .col L x).mp hc).1]
  change matching (fun (r : Free .row L x) (c : Free .col L x) => internal r.val c.val) = _
  rw [factor (fun c : Free .col L x => owner c.val) (fun r : Free .row L x => owner r.val)]
  · change (∏ b, blockWeight L x b) = _
    rw [Fintype.prod_option]
    have empty : blockWeight L x none = 1 := by
      let := empty_root_block .row L x hr
      let := empty_root_block .col L x hc
      let : Unique (Block .col L x none ≃ Block .row L x none) :=
        uniqueOfSubsingleton (Equiv.equivOfIsEmpty _ _)
      simp [blockWeight,matching]
    simp only [empty,one_mul,clause_factor,mass,ite_eq_left h]
  · rintro ⟨r,_⟩ ⟨c,_⟩ neq
    cases r with
    | inl _ => cases c <;> rfl
    | inr u =>
      cases c with
      | inl _ => rfl
      | inr v =>
        exact ite_eq_right (fun eq => neq (congrArg some eq))

end D5.S3.Geometry.AngularReadouts.ThreeLiteralClauseFactors
