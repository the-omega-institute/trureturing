import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven
open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.TwentyFourToTwentySeven.FiberOccupancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open CappedAxes WrappedFibers Finset
open scoped BigOperators Classical
attribute [local instance] submoduleFintype

noncomputable section

namespace OrdinaryLoss

abbrev Params := Σ n : ℕ, Finset (Ambient n)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun p => Ambient p.1 → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p loss => ∑ u ∈ p.2, loss u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {H : Submodule F (Ambient n)}
      (L X Y : Finset (Ambient n)) (_hH : Nat.card H = 81)
      (_hlarge : 28 ≤ L.card) (_hord : X.card = Y.card + 26) (_hedit : X.card + Y.card ≤ 100)
      (_hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40 ∧
        (productFiber (coordinates H).toAddEquiv Y w).card ≤ 40)
      (_hcost : (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv X w).card) +
        (∑ w, cap25Cost (productFiber (coordinates H).toAddEquiv Y w).card) ≤ 100)
      (_hloss : ∀ a ∈ L, Y.card - shiftCount Y a ≤ 25),
    26 * (L.card - 26) ≤ R.readout () ⟨n, L⟩ (fun a => X.card - shiftCount X a) +
      ∑ a ∈ L, (Y.card - shiftCount Y a)

private theorem top_size : Nat.card (⊤ : Submodule F (Ambient 4)) = 81 := by
  rw [Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_eq_fintype_card]
  simp

private theorem productFiber_empty {n : ℕ} (H : Submodule F (Ambient n))
    (w : ↥(Submodule.exists_isCompl H).choose) :
    productFiber (coordinates H).toAddEquiv ∅ w = ∅ := by
  ext p
  simp

private theorem top_complement :
    Subsingleton ↥(Submodule.exists_isCompl (⊤ : Submodule F (Ambient 4))).choose := by
  have e := (Submodule.exists_isCompl (⊤ : Submodule F (Ambient 4))).choose_spec.disjoint.eq_bot
  rw [top_inf_eq] at e
  rw [e]
  infer_instance

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let H : Submodule F (Ambient 4) := ⊤
  let W := ↥(Submodule.exists_isCompl H).choose
  let e := (coordinates H).toAddEquiv
  let : Subsingleton W := top_complement
  have hW (w : W) : w = 0 := Subsingleton.elim _ _
  have h81 : (univ : Finset (Ambient 4)).card = 81 := by simp
  obtain ⟨X, _, hX⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Ambient 4)))
    (show 26 ≤ univ.card by omega)
  have htotal := card_eq_sum_productFibers e X
  rw [Finset.sum_eq_single (0 : W) (fun w _ hw => (hw (hW w)).elim)
    (fun hmem => (hmem (mem_univ _)).elim)] at htotal
  have hfiber (w : W) : (productFiber e X w).card = 26 := by
    rw [hW w, ← htotal, hX]
  have hcap : ∀ w : W, (productFiber e X w).card ≤ 40 ∧
      (productFiber e ∅ w).card ≤ 40 := by
    intro w
    rw [hfiber, productFiber_empty H]
    decide
  have hcost : (∑ w : W, cap25Cost (productFiber e X w).card) +
      (∑ w : W, cap25Cost (productFiber e ∅ w).card) ≤ 100 := by
    simp only [hfiber, show ∀ w : W, productFiber e ∅ w = ∅ from productFiber_empty H, card_empty]
    rw [Finset.sum_eq_single (0 : W) (fun w _ hw => (hw (hW w)).elim)
      (fun hmem => (hmem (mem_univ _)).elim)]
    simp [show cap25Cost 0 = 0 by decide +kernel]
    decide +kernel
  have bad := @h 4 H univ X ∅ top_size (by omega) (by simpa using hX)
    (by simp [hX]) hcap hcost (by simp)
  change 26 * ((univ : Finset (Ambient 4)).card - 26) ≤
    0 + ∑ a ∈ (univ : Finset (Ambient 4)), ((∅ : Finset (Ambient 4)).card - shiftCount ∅ a) at bad
  simp [h81] at bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, {0}⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 0) u) ≠
    ∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 1) u
  simp

def family : Registration arena (type_of% (@ordinary26_loss)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ordinary26_loss, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordinary26_loss) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit.ordinary26_loss.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary.OrdinaryLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p loss => ∑ u ∈ p.2, loss u)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end OrdinaryLoss

namespace HorizontalLoss

abbrev Params := Σ n : ℕ, Finset (Ambient n)

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Params (fun p => Ambient p.1 → ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p loss => ∑ u ∈ p.2, loss u) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {H : Submodule F (Ambient n)}
      (L X : Finset (Ambient n)) (_hH : Nat.card H = 81)
      (_hL : ∀ a ∈ L, a ∈ H) (_hlarge : 28 ≤ L.card)
      (_hxlo : 55 ≤ X.card) (_hxhi : X.card ≤ 77)
      (_hcap : ∀ w, (productFiber (coordinates H).toAddEquiv X w).card ≤ 40),
    26 * (L.card - 26) + 2 ≤ R.readout () ⟨n, L⟩ (fun a => X.card - shiftCount X a)

private def last : Ambient 5 →ₗ[F] F :=
  { toFun := fun x => x 4
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

private def horizontal : Submodule F (Ambient 5) := last.ker

private def embed : Ambient 4 ≃ horizontal where
  toFun x := ⟨Fin.snoc (α := fun _ => F) x 0, by
    change (Fin.snoc (α := fun _ => F) x 0) (Fin.last 4) = 0
    exact Fin.snoc_last (α := fun _ : Fin 5 => F) 0 x⟩
  invFun x := fun i => (x : Ambient 5) i.castSucc
  left_inv x := by ext i; simp
  right_inv x := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.snoc (α := fun _ => F) (fun j : Fin 4 => (x : Ambient 5) j.castSucc) 0 (Fin.last 4) =
        (x : Ambient 5) (Fin.last 4)
      rw [Fin.snoc_last]
      exact x.property.symm
    · simp

private theorem horizontal_size : Nat.card horizontal = 81 := by
  rw [Nat.card_congr embed.symm, Nat.card_eq_fintype_card]
  simp

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  let W := ↥(Submodule.exists_isCompl horizontal).choose
  let e := (coordinates horizontal).toAddEquiv
  have h81 : Fintype.card horizontal = 81 := Nat.card_eq_fintype_card.symm.trans horizontal_size
  have h243 : Fintype.card (Ambient 5) = 243 := by simp
  have hprod := Fintype.card_congr e.toEquiv
  change Fintype.card (Ambient 5) = Fintype.card (horizontal × W) at hprod
  rw [Fintype.card_prod, h81, h243] at hprod
  have hW : 1 < Fintype.card W := by omega
  let : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp hW
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have hU : (univ : Finset horizontal).card = 81 := by simpa using h81
  obtain ⟨A, _, hA⟩ := Finset.exists_subset_card_eq (s := (univ : Finset horizontal))
    (show 28 ≤ univ.card by omega)
  obtain ⟨B, _, hB⟩ := Finset.exists_subset_card_eq (s := (univ : Finset horizontal))
    (show 27 ≤ univ.card by omega)
  let S (z : W) : Finset horizontal := if z ∈ ({0} : Finset W) then A else if z = w then B else ∅
  let X := assembleProductFibers e S
  let L := (univ : Finset horizontal).map ⟨Subtype.val, Subtype.val_injective⟩
  have hL : ∀ a ∈ L, a ∈ horizontal := by
    intro a ha
    obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp ha
    exact p.property
  have hLsize : L.card = 81 := by simp [L, h81]
  have hX : X.card = 55 := by
    rw [card_eq_sum_productFibers e X]
    simp_rw [show ∀ z, productFiber e X z = S z from productFiber_assembleProductFibers e S]
    have hscore (z : W) :
        (S z).card = (if z = 0 then 28 else 0) + (if z = w then 27 else 0) := by
      by_cases hz : z = 0
      · subst z
        simp [S, Ne.symm hw, hA]
      · by_cases hzw : z = w
        · subst z
          simp [S, hw, hB]
        · simp [S, hz, hzw]
    simp_rw [hscore]
    rw [Finset.sum_add_distrib]
    simp
  have hcap : ∀ z, (productFiber e X z).card ≤ 40 := by
    intro z
    rw [productFiber_assembleProductFibers e S]
    simp only [S]
    split
    · rw [hA]; decide
    · split
      · rw [hB]; decide
      · simp
  have bad := @h 5 horizontal L X horizontal_size hL (by omega) (by omega) (by omega) hcap
  change 26 * (L.card - 26) + 2 ≤ 0 at bad
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨0, {0}⟩, (fun _ => 0), (fun _ => 1), ?_⟩
  change (∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 0) u) ≠
    ∑ u ∈ ({0} : Finset (Ambient 0)), (fun _ : Ambient 0 => 1) u
  simp

def family : Registration arena (type_of% (@wrapped26_horizontal_loss)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@wrapped26_horizontal_loss, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@wrapped26_horizontal_loss) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Edit.wrapped26_horizontal_loss.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary.HorizontalLoss.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p loss => ∑ u ∈ p.2, loss u)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end HorizontalLoss

end

end Reg.D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentySixOrdinary
