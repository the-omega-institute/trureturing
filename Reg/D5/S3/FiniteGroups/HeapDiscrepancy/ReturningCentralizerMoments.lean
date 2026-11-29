import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
import Mathlib.Algebra.Group.ULift
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.ZMod.Basic

/-! Observe the actual number of partners or the multiplicity of a listed centralizer size. -/
open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped BigOperators

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
noncomputable section
universe u v
attribute [local instance] Classical.propDecidable

private abbrev Trivial := ULift.{u} PUnit.{1}

private theorem singleton_count (A : Type*) [Fintype A] [Subsingleton A] (a : A) :
    Fintype.card A = 1 := by
  let e : A ≃ Fin 1 := ⟨fun _ => 0, fun _ => a,
    fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  exact (Fintype.card_congr e).trans (Fintype.card_fin 1)

private theorem only_size (g : Trivial.{u}) : centralizerSize Trivial g = 1 := by
  unfold centralizerSize
  exact singleton_count _ (⟨g, Commute.refl g⟩ : Partners Trivial g)

private theorem one_bin : histogram Trivial.{u} 1 1 = 1 := by
  unfold histogram
  simp only [only_size, Finset.filter_true, Finset.card_univ]
  have all : ∀ inst : Fintype (Returning Trivial.{u} 1),
      @Fintype.card _ inst = 1 := fun inst =>
    @singleton_count _ inst inferInstance ⟨1, one_pow 1⟩
  exact all _

private theorem star_at_one (G : Type*) [Group G] [Fintype G] (s : ℕ) :
    starCount G 1 s = Fintype.card G ^ s := by
  classical
  have point (g : Returning G 1) : g.val = 1 := by simpa using g.property
  let e (g : Returning G 1) : Partners G g.val ≃ G :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x, by rw [point]; exact Commute.one_left x⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have sizes (g : Returning G 1) : Fintype.card (Partners G g.val) = Fintype.card G :=
    Fintype.card_congr (e g)
  have only : Fintype.card (Returning G 1) = 1 := by
    let f : Returning G 1 ≃ Fin 1 :=
      ⟨fun _ => 0, fun _ => ⟨1, one_pow 1⟩, fun g => Subtype.ext (point g).symm,
        fun _ => Subsingleton.elim _ _⟩
    exact (Fintype.card_congr f).trans (Fintype.card_fin 1)
  simp only [starCount, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin, sizes]
  rw [Finset.sum_const, Finset.card_univ, only, one_nsmul]

private abbrev Cyclic := ULift.{u} (Multiplicative (ZMod 2))

private theorem star_diff : starCount Cyclic.{u} 1 0 ≠ starCount Cyclic.{u} 1 1 := by
  simp [star_at_one, Cyclic, Fintype.card_ulift, Fintype.card_multiplicative, ZMod.card]

private abbrev StarParameters := Σ G : Type u, Σ _ : Group G, Σ _ : Fintype G, ℕ

private abbrev starSig : Signature := Reg.Support.UniverseSingleReadout.signature
  StarParameters.{u} (fun _ => ℕ) (fun _ => ℕ)

private def stars : Realization starSig.{u} := realize starSig
  (fun _ p s => @starCount p.1 p.2.1 p.2.2.1 p.2.2.2 s) (fun e => nomatch e)

private def noStars : Realization starSig.{u} := realize starSig
  (fun _ _ _ => 0) (fun e => nomatch e)

private theorem stars_depend : ObservationalDependence starSig.{u} stars := by
  intro _
  exact ⟨⟨Cyclic.{u}, inferInstance, inferInstance, 1⟩, 0, 1, star_diff⟩

private abbrev BinParameters :=
  Σ G : Type u, Σ _ : Group G, Σ _ : Fintype G, Σ _ : ℕ, Σ k : ℕ, Fin k → ℕ

private abbrev binSig : Signature := Reg.Support.UniverseSingleReadout.signature
  BinParameters.{u} (fun p => Fin p.2.2.2.2.1) (fun _ => ℕ)

private def bins : Realization binSig.{u} := realize binSig
  (fun _ p i => @histogram p.1 p.2.1 p.2.2.1 p.2.2.2.1 (p.2.2.2.2.2 i)) (fun e => nomatch e)

private def noBins : Realization binSig.{u} := realize binSig
  (fun _ _ _ => 0) (fun e => nomatch e)

private theorem bins_depend : ObservationalDependence binSig.{u} bins := by
  intro _
  refine ⟨⟨Trivial.{u}, inferInstance, inferInstance, 1, 2, Fin.val⟩, 0, 1, ?_⟩
  change histogram Trivial 1 0 ≠ histogram Trivial 1 1
  rw [one_bin]
  simp [histogram, only_size]

private def singleSize : Fin 1 → ℕ := fun _ => 1

private theorem uniqueSize : Function.Injective singleSize := fun _ _ _ => Subsingleton.elim _ _

private theorem coversOne (g : Returning Trivial.{u} 1) :
    ∃ i, singleSize i = centralizerSize Trivial g.val :=
  ⟨0, (only_size g.val).symm⟩

private theorem trivial_star (s : ℕ) : starCount Trivial.{u} 1 s = 1 := by
  rw [star_at_one]
  simp

namespace Grouping

private abbrev arena : Arena where
  signature := starSig.{u}
  Law R := ∀ (G : Type u) [gg : Group G] [fg : Fintype G] {n k : ℕ}
    (size : Fin k → ℕ) (_ : Function.Injective size)
    (_ : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val) (s : ℕ),
    R.readout () ⟨G, gg, fg, n⟩ s = ∑ i, histogram G n (size i) * size i ^ s

private theorem fails : ¬ arena.{u}.Law noStars := by
  intro h
  have bad := h Trivial.{u} singleSize uniqueSize coversOne 0
  change 0 = ∑ i, histogram Trivial 1 (singleSize i) * singleSize i ^ 0 at bad
  simp [singleSize, one_bin] at bad

def family : Registration arena.{u} (type_of% @starCount_eq_sum.{u}) where
  actual := stars
  bridge := Iff.rfl
  variation := ⟨@starCount_eq_sum.{u}, noStars, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := stars_depend

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@starCount_eq_sum.{u}) (Realization starSig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Grouping.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Grouping.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize starSig.{u} stars.readout stars.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Grouping

namespace Recovery

private abbrev arena : Arena where
  signature := binSig.{u}
  Law R := ∀ {G : Type u} [gg : Group G] [fg : Fintype G] {H : Type v}
    [Group H] [Fintype H] {n k t : ℕ} (size : Fin k → ℕ) (_ : Function.Injective size)
    (_ : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val)
    (_ : ∀ h : Returning H n, ∃ i, size i = centralizerSize H h.val)
    (_ : ∀ j : Fin k, starCount G n (t+j.val) = starCount H n (t+j.val)) (i : Fin k),
    R.readout () ⟨G, gg, fg, n, k, size⟩ i = histogram H n (size i)

private theorem fails : ¬ arena.{u,v}.Law noBins := by
  intro h
  have agree (j : Fin 1) : starCount Trivial.{u} 1 (0+j.val) =
      starCount Trivial.{v} 1 (0+j.val) := by rw [trivial_star, trivial_star]
  have bad := @h Trivial.{u} _ _ Trivial.{v} _ _ 1 1 0 singleSize uniqueSize
    coversOne coversOne agree (0 : Fin 1)
  change 0 = histogram Trivial.{v} 1 1 at bad
  simp [one_bin] at bad

def family : Registration arena.{u,v} (type_of% @histogram_eq_of_star_window.{u,v}) where
  actual := bins
  bridge := Iff.rfl
  variation := ⟨@histogram_eq_of_star_window.{u,v}, noBins, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := bins_depend

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@histogram_eq_of_star_window.{u,v}) (Realization binSig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Recovery.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Recovery.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize binSig.{u} bins.readout bins.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
    definition := none
    coordinates := #[0, 6, 7, 9]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Recovery

namespace Prediction

private abbrev arena : Arena where
  signature := starSig.{u}
  Law R := ∀ {G : Type u} [gg : Group G] [fg : Fintype G] {H : Type v}
    [Group H] [Fintype H] {n k t : ℕ} (size : Fin k → ℕ) (_ : Function.Injective size)
    (_ : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val)
    (_ : ∀ h : Returning H n, ∃ i, size i = centralizerSize H h.val)
    (_ : ∀ j : Fin k, starCount G n (t+j.val) = starCount H n (t+j.val)) (s : ℕ),
    R.readout () ⟨G, gg, fg, n⟩ s = starCount H n s

private theorem fails : ¬ arena.{u,v}.Law noStars := by
  intro h
  have agree (j : Fin 1) : starCount Trivial.{u} 1 (0+j.val) =
      starCount Trivial.{v} 1 (0+j.val) := by rw [trivial_star, trivial_star]
  have bad := @h Trivial.{u} _ _ Trivial.{v} _ _ 1 1 0 singleSize uniqueSize
    coversOne coversOne agree 0
  change 0 = starCount Trivial.{v} 1 0 at bad
  simp [trivial_star] at bad

def family : Registration arena.{u,v} (type_of% @starCount_eq_of_window.{u,v}) where
  actual := stars
  bridge := Iff.rfl
  variation := ⟨@starCount_eq_of_window.{u,v}, noStars, fails⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity _ _ _ fails
  dependence := stars_depend

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@starCount_eq_of_window.{u,v}) (Realization starSig.{u}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Prediction.unit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments.Prediction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨family.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize starSig.{u} stars.readout stars.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
    definition := none
    coordinates := #[0, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 14
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Prediction

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
