import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9TightDistanceTwoCNF
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ChosenBankTransportMod3
import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCubeGirth
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q9MonochromaticProfiles
import Mathlib.Data.BitVec

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureUnsignedRows

open Finset
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Graph.HypercubeCritical (cubeBitVec)
open BalancedCriticalSpectrum (Q IsBalanced)
open BalancedCubeComponentBoundary (regular_directions exterior_even)
open BalancedCubeGirth (no_selected_square)
open Q9SharedContactCNF (Word Axis Variable pos neg)
open Q9TightDistanceTwoCNF (valuation valuation_occupied)
open Q9SharedContactNormalized (LocalRules)
open Q9IsotropicHuang (parity)
open Q9MonochromaticProfiles (Mask cubeMask)
open Q9MinimumDistanceOperator (minimumDisplacements)
open Q9ChosenBankTransport (transverse chosenSupport lift mem_chosenSupport_iff)
open Q9TransverseEdgeProfile (bank mem_bank)
open private mem_minimumDisplacements differingAxes from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9MinimumDistanceOperator

open private satisfies_positive_list from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9SharedContactCNF

private abbrev occ := Variable.occupied

local instance : Fintype Word :=
  Fintype.ofEquiv (Fin 512) (BitVec.equivFin (m := 9)).toEquiv.symm

open Classical in
theorem cubic_localRules {C : Finset (Q 9)}
    (hr : ((hypercube 9).induce (C : Set (Q 9))).IsRegularOfDegree 3)
    (hb : IsBalanced C) : LocalRules C where
  occupied_degree := fun _ hx => regular_directions C hr hx
  exterior_degree := exterior_even C hr hb
  no_square := fun _ _ _ hne hx hi hj => no_selected_square hb hne hx hi hj

def wordBank (w : Word) : Mask := Fin.ofNat 16 (w.toNat / 32)

private theorem wordBank_apply :
    ∀ w : Word, (cubeBitVec 9 w ∘ transverse) = cubeMask (wordBank w) := by
  decide +kernel

def chosenBankWords (p : Mask) : Finset Word :=
  univ.filter fun w => parity (cubeBitVec 9 w) = false ∧ wordBank w = p

theorem mem_chosenBankWords {w : Word} {p : Mask} :
    w ∈ chosenBankWords p ↔ parity (cubeBitVec 9 w) = false ∧ wordBank w = p := by
  simp [chosenBankWords]

open Classical in
theorem absentBankClause {S : Bool → Finset (Q 9)} (s : Bool) (w : Word)
    (hp : parity (cubeBitVec 9 w) = false)
    (hb : cubeMask (wordBank w) ∉ chosenSupport (S s) false) :
    (valuation S).satisfies [neg (occ s w)] := by
  intro hw
  have hmem := (valuation_occupied S s w).mp hw
  apply hb
  simp only [chosenSupport, mem_filter, mem_univ, true_and]
  exact ⟨cubeBitVec 9 w, mem_bank.mpr ⟨hmem, hp, wordBank_apply w⟩⟩

open Classical in
theorem presentBankClause {S : Bool → Finset (Q 9)} (s : Bool) (p : Mask)
    (hp : cubeMask p ∈ chosenSupport (S s) false) :
    (valuation S).satisfies ((chosenBankWords p).toList.map fun w => pos (occ s w)) := by
  simp only [chosenSupport, mem_filter, mem_univ, true_and] at hp
  obtain ⟨x, hx⟩ := hp
  obtain ⟨w, rfl⟩ := (cubeBitVec 9).surjective x
  obtain ⟨hw, hpar, hproj⟩ := mem_bank.mp hx
  have hword : wordBank w = p := cubeMask.injective ((wordBank_apply w).symm.trans hproj)
  have hin : w ∈ (chosenBankWords p).toList := by
    simpa only [Finset.mem_toList] using (mem_chosenBankWords.mpr ⟨hpar, hword⟩)
  rw [show ((chosenBankWords p).toList.map fun w => pos (occ s w)) =
    (((chosenBankWords p).toList.map (occ s)).map pos) by simp [List.map_map, Function.comp_def]]
  apply satisfies_positive_list
  intro hall
  exact hall (occ s w) (List.mem_map.mpr ⟨w, hin, rfl⟩)
    ((valuation_occupied S s w).mpr hw)

theorem closeClause {S : Bool → Finset (Q 9)}
    (hsep : ∀ x ∈ S false, ∀ y ∈ S true, 2 ≤ hammingDist x y) (u v : Word)
    (hd : hammingDist (cubeBitVec 9 u) (cubeBitVec 9 v) ≤ 1) :
    (valuation S).satisfies [neg (occ false u), neg (occ true v)] := by
  intro hu hv
  have hs := hsep _ ((valuation_occupied S false u).mp hu) _
    ((valuation_occupied S true v).mp hv)
  omega

theorem absentDisplacementClause {S : Bool → Finset (Q 9)} (u v : Word)
    (hpar : parity (cubeBitVec 9 u) = false)
    (hd : hammingDist (cubeBitVec 9 u) (cubeBitVec 9 v) = 2)
    (hbad : differingAxes (cubeBitVec 9 u) (cubeBitVec 9 v) ∉
      minimumDisplacements (S false) (S true) false 2) :
    (valuation S).satisfies [neg (occ false u), neg (occ true v)] := by
  intro hu hv
  apply hbad
  exact mem_minimumDisplacements.mpr
    ⟨_, (valuation_occupied S false u).mp hu,
      _, (valuation_occupied S true v).mp hv, hpar, hd, rfl⟩

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPureUnsignedRows
