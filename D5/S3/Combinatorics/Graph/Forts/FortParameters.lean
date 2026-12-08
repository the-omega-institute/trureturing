/- GID: D5/S3/Combinatorics/Graph/Forts/FortParameters
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/FortParameters
   mirror-E: none(waiver:symbolic-proof-with-in-source-certificates)
   anchors: []
   utility: none
   digest: Fort transversals, packings, and fractional covers on finite simple graphs. -/

import D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
import D5.S3.Combinatorics.Graph.Forts.MojallalQuestion61Apex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite fort transversals, disjoint fort packings and fractional fort covers. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort finiteNeighbors)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree
open MojallalQuestion61 (FeasibleWeight fractionalZeroForcing)
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem mem_finiteNeighbors {v x : V} :
    x ∈ finiteNeighbors G v ↔ G.Adj v x := by
  simp [finiteNeighbors]

theorem univ_isFort [Nonempty V] : IsFort G Finset.univ := by
  exact ⟨Finset.univ_nonempty, by simp⟩

/-- The fort condition expressed as the exclusion of a unique fort neighbour. -/
theorem isFort_iff (F : Finset V) :
    IsFort G F ↔ F.Nonempty ∧ ∀ v ∉ F, ∀ x ∈ F, G.Adj v x →
      ∃ y ∈ F, G.Adj v y ∧ y ≠ x := by
  constructor
  · rintro ⟨hne, hfort⟩
    refine ⟨hne, ?_⟩
    intro v hv x hx hax
    classical
    by_contra h
    have heq : finiteNeighbors G v ∩ F = {x} := by
      ext y
      simp only [Finset.mem_inter, mem_finiteNeighbors, Finset.mem_singleton]
      constructor
      · rintro ⟨hay, hy⟩
        by_contra hne
        exact h ⟨y, hy, hay, hne⟩
      · rintro rfl
        exact ⟨hax, hx⟩
    exact hfort v hv (by simp [heq])
  · rintro ⟨hne, hfort⟩
    refine ⟨hne, ?_⟩
    intro v hv hc
    obtain ⟨x, heq⟩ := Finset.card_eq_one.mp hc
    have hx : x ∈ finiteNeighbors G v ∩ F := by simp [heq]
    obtain ⟨y, hy, hay, hyx⟩ :=
      hfort v hv x (Finset.mem_inter.mp hx).2
        ((mem_finiteNeighbors G).mp (Finset.mem_inter.mp hx).1)
    have hym := Finset.mem_inter.mpr ⟨(mem_finiteNeighbors G).mpr hay, hy⟩
    exact hyx (Finset.mem_singleton.mp (heq ▸ hym))

/-- Inclusion-minimality among the graph's nonempty forts. -/
def IsMinimalFort (F : Finset V) : Prop :=
  IsFort G F ∧ ∀ ⦃T⦄, T ⊆ F → IsFort G T → T = F

theorem exists_minimalFort_subset {F : Finset V} (hF : IsFort G F) :
    ∃ T ⊆ F, IsMinimalFort G T := by
  classical
  let sizes := {n : ℕ | ∃ T : Finset V, T ⊆ F ∧ IsFort G T ∧ T.card = n}
  have hne : sizes.Nonempty := ⟨F.card, F, Finset.Subset.refl F, hF, rfl⟩
  obtain ⟨T, hTF, hT, hcard⟩ := Nat.sInf_mem hne
  refine ⟨T, hTF, hT, ?_⟩
  intro U hUT hU
  apply Finset.eq_of_subset_of_card_le hUT
  rw [hcard]
  exact Nat.sInf_le (show U.card ∈ sizes from ⟨U, hUT.trans hTF, hU, rfl⟩)

/-- A vertex set meets every fort. -/
def IsFortTransversal (S : Finset V) : Prop :=
  ∀ ⦃F⦄, IsFort G F → (S ∩ F).Nonempty

/-- The forcing--transversal equivalence of Mojallal, arXiv:2612.08785v1, §2. -/
theorem isZeroForcing_iff_isFortTransversal (S : Finset V) :
    IsZeroForcing G (S : Set V) ↔ IsFortTransversal G S := by
  classical
  constructor
  · intro h F hF
    by_contra hempty
    have hd : Disjoint S F := Finset.disjoint_left.mpr fun x hx hf =>
      hempty ⟨x, Finset.mem_inter.mpr ⟨hx, hf⟩⟩
    obtain ⟨v, hv⟩ := hF.1
    exact D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree.IsFort.not_black_of_disjoint
      G S F hF hd hv (h v)
  · intro h v
    by_contra hv
    let W := Finset.univ.filter fun x => ¬ Black G (S : Set V) x
    have hw (x : V) : x ∈ W ↔ ¬ Black G (S : Set V) x := by simp [W]
    have hW : IsFort G W := by
      apply (isFort_iff G W).mpr
      refine ⟨⟨v, (hw v).mpr hv⟩, ?_⟩
      intro u hu x hx hux
      by_contra hsecond
      have hu' : Black G (S : Set V) u := by simpa only [hw, not_not] using hu
      apply (hw x).mp hx
      refine Black.force hu' hux fun y huy hyx => ?_
      by_contra hy
      exact hsecond ⟨y, (hw y).mpr hy, huy, hyx⟩
    obtain ⟨x, hx⟩ := h hW
    exact (hw x).mp (Finset.mem_inter.mp hx).2
      (Black.init (Finset.mem_inter.mp hx).1)

theorem zeroForcingNumber_le_transversal_card {S : Finset V} (hS : IsFortTransversal G S) :
    zeroForcingNumber G ≤ S.card := by
  change sInf {k : ℕ | ∃ T : Finset V, T.card = k ∧ IsZeroForcing G (T : Set V)} ≤ _
  exact csInf_le' ⟨S, rfl, (isZeroForcing_iff_isFortTransversal G S).mpr hS⟩

theorem exists_minimum_transversal :
    ∃ S : Finset V, IsFortTransversal G S ∧ S.card = zeroForcingNumber G := by
  let sizes := {k : ℕ | ∃ T : Finset V, T.card = k ∧ IsZeroForcing G (T : Set V)}
  have hne : sizes.Nonempty := ⟨Finset.univ.card, Finset.univ, rfl,
    fun v => Black.init (Finset.mem_univ v)⟩
  obtain ⟨S, hs, hf⟩ := Nat.sInf_mem hne
  exact ⟨S, (isZeroForcing_iff_isFortTransversal G S).mp hf, hs⟩

/-- A finite family of pairwise disjoint forts. -/
def IsFortPacking (P : Finset (Finset V)) : Prop :=
  (∀ F ∈ P, IsFort G F) ∧ (P : Set (Finset V)).Pairwise Disjoint

/-- The maximum number of pairwise disjoint forts. -/
noncomputable def fortPackingNumber : ℕ :=
  sSup {n : ℕ | ∃ P : Finset (Finset V), IsFortPacking G P ∧ P.card = n}

private theorem packingSizes_bdd :
    BddAbove {n : ℕ | ∃ P : Finset (Finset V), IsFortPacking G P ∧ P.card = n} := by
  refine ⟨Fintype.card (Finset V), ?_⟩
  rintro _ ⟨P, _, rfl⟩
  exact Finset.card_le_univ P

theorem packing_card_le_fortPackingNumber {P : Finset (Finset V)} (hP : IsFortPacking G P) :
    P.card ≤ fortPackingNumber G :=
  le_csSup (packingSizes_bdd G) ⟨P, hP, rfl⟩

theorem exists_maximum_packing :
    ∃ P : Finset (Finset V), IsFortPacking G P ∧ P.card = fortPackingNumber G := by
  apply Nat.sSup_mem _ (packingSizes_bdd G)
  exact ⟨0, ∅, by simp [IsFortPacking], rfl⟩

theorem fortPackingNumber_le {n : ℕ}
    (h : ∀ P : Finset (Finset V), IsFortPacking G P → P.card ≤ n) :
    fortPackingNumber G ≤ n := by
  obtain ⟨P, hP, heq⟩ := exists_maximum_packing G
  rw [← heq]
  exact h P hP

theorem isFractionalFortCover_indicator {S : Finset V} (hS : IsFortTransversal G S) :
    FeasibleWeight G (fun v => if v ∈ S then 1 else 0) := by
  constructor
  · intro v
    change 0 ≤ (if v ∈ S then (1 : ℝ) else 0)
    split <;> norm_num
  · intro F hF
    obtain ⟨x, hx⟩ := hS hF
    have hxS := (Finset.mem_inter.mp hx).1
    have hxF := (Finset.mem_inter.mp hx).2
    have hxle : ({x} : Finset V) ⊆ F := Finset.singleton_subset_iff.mpr hxF
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun v : V =>
      if v ∈ S then (1 : ℝ) else 0) hxle (by intro v _ _; split <;> norm_num)
    simpa [hxS] using hle

theorem fractionalZeroForcingNumber_le_cover_cost {w : V → ℝ}
    (hw : FeasibleWeight G w) : fractionalZeroForcing G ≤ ∑ v, w v := by
  change sInf {t : ℝ | ∃ u : V → ℝ, FeasibleWeight G u ∧ (∑ v, u v) = t} ≤ _
  refine csInf_le ?_ ?_
  · refine ⟨0, ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    exact Finset.sum_nonneg fun v _ => hu.1 v
  · exact ⟨w, hw, rfl⟩

theorem le_fractionalZeroForcingNumber {r : ℝ}
    (h : ∀ w : V → ℝ, FeasibleWeight G w → r ≤ ∑ v, w v) :
    r ≤ fractionalZeroForcing G := by
  apply le_csInf
  · have hT : IsFortTransversal G Finset.univ := by
      intro F hF
      simpa using hF.1
    exact ⟨_, _, isFractionalFortCover_indicator G hT, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact h w hw

theorem indicator_cost (S : Finset V) :
    (∑ v, if v ∈ S then (1 : ℝ) else 0) = S.card := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  simp

theorem fractionalZeroForcingNumber_le_zeroForcingNumber :
    fractionalZeroForcing G ≤ (zeroForcingNumber G : ℝ) := by
  obtain ⟨S, hS, hcard⟩ := exists_minimum_transversal G
  have h := fractionalZeroForcingNumber_le_cover_cost G
    (isFractionalFortCover_indicator G hS)
  simpa only [indicator_cost, hcard] using h

end D5.S3.Combinatorics.Graph.Forts
