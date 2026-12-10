/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictGraph
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATClauseConflictGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number literal occurrences separately, including repeated literals, and emit one edge per unordered same-clause or opposite-polarity conflict. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATIndependentQuotaWords
import D5.S3.Geometry.AngularReadouts.KleinOctantListCodec

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictGraph
open Complexity.SAT KleinOctantSATAxisTableWords
open KleinOctantSATPathIndependentEncoding (Independent)
set_option autoImplicit false
variable (f : CNF)

def positions := (List.finRange f.length).flatMap fun r => (f.get r).map fun l => (r,l)
abbrev Occ := Fin (positions f).length
def row (i : Occ f) := ((positions f).get i).1
def lit (i : Occ f) := ((positions f).get i).2

theorem literal_mem (i : Occ f) : lit f i ∈ f.get (row f i) := by
  obtain ⟨r,_,h⟩ := List.mem_flatMap.mp (List.get_mem (positions f) i)
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp h
  simpa only [row,lit,←eq] using hl

theorem occurs {r : Fin f.length} {l : Literal} (h : l∈f.get r) : ∃ i,row f i=r ∧ lit f i=l := by
  have mem : (r,l)∈positions f := List.mem_flatMap.mpr ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨l,h,rfl⟩⟩
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  exact ⟨i,congrArg Prod.fst eq,congrArg Prod.snd eq⟩

def conflict (i j : Occ f) := i≠j ∧ (row f i=row f j ∨
  ((lit f i).var=(lit f j).var ∧ (lit f i).positive≠(lit f j).positive))
instance (i j : Occ f) : Decidable (conflict f i j) := by unfold conflict; infer_instance

private theorem flip {i j : Occ f} (h : conflict f i j) : conflict f j i := by
  rcases h with ⟨ne,same|⟨v,s⟩⟩
  · exact ⟨ne.symm,Or.inl same.symm⟩
  · exact ⟨ne.symm,Or.inr ⟨v.symm,s.symm⟩⟩

def edges := ((List.finRange (positions f).length).product (List.finRange (positions f).length)).filter
  (fun p => decide (p.1<p.2 ∧ conflict f p.1 p.2))

theorem edge_iff (i j : Occ f) : (i,j)∈edges f ↔ i<j ∧ conflict f i j := by
  have both : (i,j)∈(List.finRange (positions f).length).product (List.finRange (positions f).length) :=
    List.mem_product.mpr ⟨List.mem_finRange _,List.mem_finRange _⟩
  simp [edges,both]

def table : Table 2 := ⟨(positions f).length,(edges f).length,fun i => ![((edges f).get i).1,((edges f).get i).2]⟩
theorem rows_bound : (table f).rows≤(positions f).length^2 := by
  let xs := List.finRange (positions f).length
  have eq : (xs.product xs).length=xs.length*xs.length := List.length_product xs xs
  apply (List.length_filter_le ..).trans
  change (xs.product xs).length≤_
  rw [eq]
  simp [xs,sq]

def Compatible (s : Occ f → Bool) := ∀ i j,s i=true → s j=true → ¬conflict f i j

theorem independent_iff (s : Occ f → Bool) :
    Independent (KleinOctantSATPathGraphFiles.endpoints (table f)) s ↔ Compatible f s := by
  constructor
  · intro h i j hi hj bad
    have reject (x y : Occ f) (hx : s x=true) (hy : s y=true) (lt : x<y) (c : conflict f x y) : False := by
      obtain ⟨e,he⟩ := List.mem_iff_get.mp ((edge_iff f x y).mpr ⟨lt,c⟩)
      apply h e
      change s ((edges f).get e).1=true ∧ s ((edges f).get e).2=true
      rw [he]
      exact ⟨hx,hy⟩
    rcases lt_or_gt_of_ne bad.1 with lt|gt
    · exact reject i j hi hj lt bad
    · exact reject j i hj hi gt (flip f bad)
  · intro h e selected
    let p := (edges f).get e
    exact h p.1 p.2 selected.1 selected.2 ((edge_iff f p.1 p.2).mp (List.get_mem _ e)).2

end D5.S3.Geometry.AngularReadouts.KleinOctantSATClauseConflictGraph
