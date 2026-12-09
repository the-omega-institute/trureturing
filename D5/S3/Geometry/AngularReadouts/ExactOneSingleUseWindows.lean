/- GID: D5/S3/Geometry/AngularReadouts/ExactOneSingleUseWindows
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ExactOneSingleUseWindows
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive exact-one satisfiability reduces parsimoniously on the same unit-slab board with exactly three extra equality windows per clause. All physical endpoints of the extra windows are pairwise distinct. -/
import D5.S3.Geometry.AngularReadouts.ExactOneOccurrenceChains
import D5.S3.Geometry.AngularReadouts.ExactOneSlabReduction
import D5.S3.Geometry.AngularReadouts.SlabRookPairedMarks

namespace D5.S3.Geometry.AngularReadouts.ExactOneSingleUseWindows
open ExactOneOccurrenceChains ExactOneRookBlocks ExactOneSlabReduction SlabRookSelectionLinks
open SlabRookPairedMarks SlabRookMaskedCoordinates SlabRookIncidences IntervalTape
open BlueprintRayAddress
set_option autoImplicit false

def cell {v m : ℕ} : Vertex v m → Cell (order v m)
  | .inl x => (pack v m (vr x 0),pack v m (vr x 0))
  | .inr (c,t) => (pack v m (cr c 0),pack v m (cr c t))

private theorem cell_inj (v m : ℕ) : Function.Injective (cell (v:=v) (m:=m)) := by
  intro p q eq
  have col := congrArg Prod.snd eq
  rcases p with x|⟨c,t⟩ <;> rcases q with y|⟨d,r⟩
  all_goals apply (pack v m).injective at col
  all_goals simp_all [vr,cr]

def chainLinks {v m : ℕ} (F : Formula v m) : List (Link (order v m)) :=
  (chains F).map fun l => (cell l.1,cell (.inr l.2))

def extra {v m : ℕ} (F : Formula v m) := (chainLinks F).map cross

theorem no_reuse {v m : ℕ} (F : Formula v m) : (ends (extra F)).Nodup := by
  have nd := endpoints F
  apply distinct_ends
  · simpa [chainLinks,Function.comp_def] using nd.1.map (cell_inj v m)
  · simpa [chainLinks,Function.comp_def] using nd.2.map ((cell_inj v m).comp Sum.inr_injective)

theorem resources {v m : ℕ} (F : Formula v m) :
    (extra F).length=3*m ∧ (ends (extra F)).length=6*m ∧
    ∀ w∈extra F, Fits (frames (order v m)) w ∧ w.color=0 := by
  have len : (extra F).length=3*m := by simp [extra,chainLinks,length_chains,Nat.mul_comm]
  refine ⟨len,?_,?_⟩
  · simp [ends,List.length_flatMap,len]; omega
  · intro w hw
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw
    exact ⟨fits_cross _,rfl⟩

theorem same_links {v m : ℕ} (F : Formula v m) (σ : Equiv.Perm (Fin (order v m))) :
    Agrees (chainLinks F) σ ↔ Agrees (links F) σ := by
  let P (z : Vertex v m) := (cell z).1=σ (cell z).2
  simpa only [P,Agrees,chainLinks,links,List.forall_mem_map,List.forall_mem_flatMap,
    List.mem_finRange,forall_const,literal,cell] using chain_iff F P

def Feasible {v m : ℕ} (F : Formula v m) := WithWindows (matrix v m) (extra F)

theorem same_points {v m : ℕ} (F : Formula v m) (p : Ray) : Feasible F p ↔ Instance F p := by
  simp only [Feasible,extra,withWindows_iff,cross_tests,same_links,Instance,linked_iff]

noncomputable def assignmentEquiv {v m : ℕ} (F : Formula v m) :
    {a // Satisfies F a} ≃ {p // Feasible F p} :=
  (reduction F).trans (Equiv.subtypeEquivRight (fun p => (same_points F p).symm))

theorem decision_iff {v m : ℕ} (F : Formula v m) : (∃ a, Satisfies F a) ↔ ∃ p, Feasible F p := by
  simpa only [nonempty_subtype] using (assignmentEquiv F).nonempty_congr

theorem check_iff {v m : ℕ} (F : Formula v m) :
    (∃ p, Feasible F p) ↔ ∃ f, check (matrix v m) (chainLinks F) f=true := by
  rw [←SlabRookSelectionLinks.check_iff]
  apply exists_congr
  intro p
  simp only [Feasible,extra,withWindows_iff,cross_tests,linked_iff]

end D5.S3.Geometry.AngularReadouts.ExactOneSingleUseWindows
