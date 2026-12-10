/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number the variable choices densely and emit each conflict once. The resulting paired face instance accepts exactly satisfiable formulas and the graph has at most three vertices per literal occurrence. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueBijection
import D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseQuotaReduction
import Mathlib.Data.Finset.Sort

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTable
open Complexity.SAT KleinOctantSATClauseFreeVariables KleinOctantSATFirstTrueGraph
open KleinOctantSATClauseConflictGraph (positions)
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATPathIndependentQuota (size)
set_option autoImplicit false
variable (f : CNF)

def width := (names f).card * 2 + (positions f).length
def quota := (names f).card + f.length
def number : Vertex f ≃ Fin (width f) :=
  let varNumber := ((names f).orderIsoOfFin rfl).toEquiv.symm
  let choices := (Equiv.prodCongr varNumber finTwoEquiv.symm).trans finProdFinEquiv
  (Equiv.sumCongr choices (Equiv.refl _)).trans finSumFinEquiv

def edges :=
  let xs := List.finRange (width f)
  (xs.product xs).filter fun (i,j) => decide (i < j ∧ adjacent f ((number f).symm i) ((number f).symm j))

theorem edge_iff (i j : Fin (width f)) : (i,j) ∈ edges f ↔
    i < j ∧ adjacent f ((number f).symm i) ((number f).symm j) := by
  simp [edges]

def table : Table 2 := ⟨width f,(edges f).length,fun e => ![((edges f).get e).1,((edges f).get e).2]⟩

theorem graph_bounds : (table f).vertices ≤ 3 * (positions f).length ∧
    (table f).rows ≤ (width f)^2 ∧ quota f ≤ (Complexity.SAT.encode f).length := by
  have vars : (names f).card ≤ (positions f).length := by
    simpa only [names,Finset.card_univ,Fintype.card_fin] using
      (Finset.card_image_le (s := Finset.univ) (f := fun i : KleinOctantSATClauseConflictGraph.Occ f =>
        (KleinOctantSATClauseConflictGraph.lit f i).var))
  refine ⟨by change (names f).card * 2 + _ ≤ _; omega,?_,?_⟩
  · apply (List.length_filter_le ..).trans
    let xs := List.finRange (width f)
    change (xs.product xs).length ≤ _
    have len : (xs.product xs).length = xs.length * xs.length := List.length_product xs xs
    rw [len]
    simp [xs,sq]
  · unfold quota
    have := KleinOctantSATClauseQuotaReduction.counts f
    omega

private theorem no_loop (x : Vertex f) : ¬adjacent f x x := by cases x <;> simp [adjacent]

theorem independent_iff (s : Fin (width f) → Bool) :
    KleinOctantSATPathIndependentEncoding.Independent (KleinOctantSATPathGraphFiles.endpoints (table f)) s ↔
    KleinOctantSATFirstTrueBijection.Independent f (s ∘ number f) := by
  constructor
  · intro h x y hx hy bad
    have reject (u v : Vertex f) (hu : s (number f u) = true) (hv : s (number f v) = true)
        (lt : number f u < number f v) (adj : adjacent f u v) : False := by
      have mem := (edge_iff f (number f u) (number f v)).mpr ⟨lt,by simpa using adj⟩
      obtain ⟨e,he⟩ := List.mem_iff_get.mp mem
      apply h e
      change s ((edges f).get e).1 = true ∧ s ((edges f).get e).2 = true
      rw [he]
      exact ⟨hu,hv⟩
    rcases lt_trichotomy (number f x) (number f y) with lt | eq | gt
    · exact reject x y hx hy lt bad
    · obtain rfl := (number f).injective eq
      exact no_loop f x bad
    · exact reject y x hy hx gt (symmetric f x y bad)
  · intro h e selected
    let p := (edges f).get e
    change s p.1 = true ∧ s p.2 = true at selected
    apply h ((number f).symm p.1) ((number f).symm p.2) (by simpa using selected.1) (by simpa using selected.2)
    exact ((edge_iff f p.1 p.2).mp (List.get_mem _ e)).2

private theorem numbered_size (s : Fin (width f) → Bool) : size (s ∘ number f) = size s := by
  let e := (number f).subtypeEquiv (p := fun v => (s ∘ number f) v = true)
    (q := fun i => s i = true) (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype,size] using Fintype.card_congr e

abbrev FileSet := {s : Fin (width f) → Bool //
  KleinOctantSATPathIndependentEncoding.Independent (KleinOctantSATPathGraphFiles.endpoints (table f)) s ∧
    quota f ≤ size s}

def renumber : FileSet f ≃ KleinOctantSATFirstTrueBijection.QuotaSet f where
  toFun s := ⟨s.val ∘ number f,(independent_iff f _).mp s.property.1,by
    simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,numbered_size,quota] using s.property.2⟩
  invFun s := by
    let bits := s.val ∘ (number f).symm
    have cancel : bits ∘ number f = s.val := by funext x; simp [bits]
    refine ⟨bits,(independent_iff f bits).mpr (cancel ▸ s.property.1),?_⟩
    rw [←numbered_size,cancel]
    simpa only [Fintype.card_sum,Fintype.card_coe,Fintype.card_fin,quota] using s.property.2
  left_inv s := by apply Subtype.ext; funext i; simp
  right_inv s := by apply Subtype.ext; funext x; simp

def fileEquiv : KleinOctantSATFirstTrueBijection.Sat f ≃ FileSet f :=
  (KleinOctantSATFirstTrueBijection.equiv f).trans (renumber f).symm

theorem accepts_iff : KleinOctantSATIndependentQuotaWords.Accepts
    (KleinOctantSATQuotaWordVerifier.instanceWord (table f) (quota f)) ↔
    Nonempty (KleinOctantSATFirstTrueBijection.Sat f) := by
  rw [KleinOctantSATIndependentQuotaWords.Accepts,KleinOctantSATQuotaWordVerifier.reduction,
    (fileEquiv f).nonempty_congr]
  constructor
  · rintro ⟨s,h,q⟩
    exact ⟨⟨s,h,q⟩⟩
  · rintro ⟨s⟩
    exact ⟨s.val,s.property⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueTable
