/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRowCounter
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueRowCounter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Count the edges directly while scanning each clause. A single scan of its distinct prefix literals detects a repeated sign and its complement, and also counts the visited records. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueColumnCount

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowCounter
open Complexity.SAT
open KleinOctantSATFirstTrueColumnCount (flip neighbors contribution)
open KleinOctantSATFirstTrueEdgeEnumeration (Focus focuses focus_at)
open KleinOctantSATFirstTrueTable (edges)
open KleinOctantSATClauseConflictGraph (Occ positions lit)
open KleinOctantSATFirstTrueSourceAddress (prior)
set_option autoImplicit false

structure Probe where
  size : ℕ
  same : Bool
  opposite : Bool
deriving Repr, DecidableEq

/-- One record visit per distinct prefix literal. Compare the variable once and inspect its sign on a match. -/
def probe (l : Literal) : Clause → Probe
  | [] => ⟨0,false,false⟩
  | x::xs =>
    let h := probe l xs
    if x.var=l.var then
      if x.positive=l.positive then ⟨h.size+1,true,h.opposite⟩ else ⟨h.size+1,h.same,true⟩
    else ⟨h.size+1,h.same,h.opposite⟩

theorem probe_spec (l : Literal) (xs : Clause) :
    probe l xs=⟨xs.length,decide (l∈xs),decide (flip l∈xs)⟩ := by
  induction xs with
  | nil => simp [probe]
  | cons x xs ih =>
    rcases x with ⟨v,b⟩
    rcases l with ⟨w,c⟩
    by_cases eq : v=w
    · subst v
      cases b <;> cases c <;> simp [probe,ih,KleinOctantSATFirstTrueColumnCount.flip]
    · have ne : w≠v := Ne.symm eq
      cases b <;> cases c <;> simp [probe,ih,KleinOctantSATFirstTrueColumnCount.flip,eq,ne]

/-- The accumulator records graph edges and the number of prefix records physically inspected by the list traversal. -/
def scan : Clause → Clause → ℕ → ℕ → ℕ → ℕ × ℕ
  | [],_,_,edges,visits => (edges,visits)
  | l::ls,seen,col,edges,visits =>
    let h := probe l seen
    let mixed := h.size+(if h.opposite then 0 else 1)
    scan ls (if h.same then seen else l::seen) (col+1) (edges+col+mixed) (visits+h.size)

private def terms (p c : Clause) := List.ofFn fun j : Fin c.length =>
  contribution (p++c.take j.val) (c.get j)
private theorem terms_cons (p : Clause) (l : Literal) (c : Clause) :
    terms p (l::c)=contribution p l :: terms (p++[l]) c := by
  simp [terms,List.ofFn_succ,Fin.succ, List.append_assoc]

/-- The formula for mixed neighbors counts the complement only when it has not appeared previously. -/
private theorem mixed_size (p seen : Clause) (l : Literal) (nd : seen.Nodup) (eq : seen.toFinset=p.toFinset) :
    seen.length+(if flip l∈seen then 0 else 1)=(neighbors p l).card := by
  unfold neighbors
  rw [←eq,←List.toFinset_card_of_nodup nd]
  by_cases h : flip l∈seen <;> simp [h]

theorem scan_correct (c p seen : Clause) (nd : seen.Nodup) (same : seen.toFinset=p.toFinset) (e visits : ℕ) :
    (scan c seen p.length e visits).1=e+(terms p c).sum := by
  induction c generalizing p seen e visits with
  | nil => simp [scan,terms]
  | cons l c ih =>
    have ns : (if l∈seen then seen else l::seen).Nodup := by split_ifs <;> simp_all
    have eq : (if l∈seen then seen else l::seen).toFinset=(p++[l]).toFinset := by
      ext x; split_ifs <;> simp_all [←same]
    have h := ih (p++[l]) (if l∈seen then seen else l::seen) ns eq
    rw [scan,probe_spec,terms_cons]
    simp only [decide_eq_true_eq,List.sum_cons,contribution]
    rw [←mixed_size p seen l nd same]
    simpa only [List.length_append,List.length_singleton,Nat.add_assoc] using
      h (e+p.length+(seen.length+(if flip l∈seen then 0 else 1))) (visits+seen.length)

theorem scan_visits (c seen : Clause) (col e visits : ℕ) :
    2*((scan c seen col e visits).2-visits) ≤ c.length*(2*seen.length+c.length-1) := by
  induction c generalizing seen col e visits with
  | nil => simp [scan]
  | cons l c ih =>
    let next := if l∈seen then seen else l::seen
    let add := seen.length+(if flip l∈seen then 0 else 1)
    have h := ih next (col+1) (e+col+add) (visits+seen.length)
    have sz : next.length ≤ seen.length+1 := by dsimp [next]; split_ifs <;> simp
    have cost := h.trans (Nat.mul_le_mul_left c.length (show 2*next.length+c.length-1 ≤ 2*(seen.length+1)+c.length-1 by omega))
    simp only [scan,probe_spec,decide_eq_true_eq,List.length_cons]
    change 2*((scan c next (col+1) (e+col+add) (visits+seen.length)).2-visits) ≤ _
    have split : 2*(seen.length+1)+c.length-1=2*seen.length+c.length+1 := by omega
    rw [split] at cost
    rw [show 2*seen.length+(c.length+1)-1=2*seen.length+c.length by omega]
    let t := (scan c next (col+1) (e+col+add) (visits+seen.length)).2
    have slack : t-visits ≤ (t-(visits+seen.length))+seen.length := by omega
    change 2*(t-(visits+seen.length)) ≤ _ at cost
    change 2*(t-visits) ≤ _
    nlinarith only [cost,Nat.mul_le_mul_left 2 slack]

def countRow (c : Clause) := scan c [] 0 0 0
theorem row_visits (c : Clause) : 2*(countRow c).2 ≤ c.length*(c.length-1) := by
  simpa [countRow] using scan_visits c [] 0 0 0

/-- Each repeated comparison is confined to one clause. A width bound can be supplied independently of the number of clauses. -/
theorem visits_of_width (f : CNF) (w : ℕ) (bounded : ∀ c∈f, c.length≤w) :
    2*(f.map (fun c => (countRow c).2)).sum ≤ f.flatten.length*(w-1) := by
  induction f with
  | nil => simp
  | cons c f ih =>
    have hc := (row_visits c).trans (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right (bounded c (by simp)) 1))
    have hf := ih (fun d hd => bounded d (List.mem_cons_of_mem _ hd))
    simpa only [List.map_cons,List.sum_cons,List.flatten_cons,List.length_append,Nat.mul_add,Nat.add_mul] using Nat.add_le_add hc hf

theorem visits_of_bits (f : CNF) : 2*(f.map (fun c => (countRow c).2)).sum ≤
    (Complexity.SAT.encode f).length*((Complexity.SAT.encode f).length-1) := by
  have count := KleinOctantSATClauseQuotaReduction.counts f
  rw [KleinOctantSATFirstTrueVertexNumbers.flatten_count] at count
  have total : f.flatten.length ≤ (Complexity.SAT.encode f).length := by omega
  have row (g : CNF) (c : Clause) (h : c∈g) : c.length≤g.flatten.length := by
    induction g with
    | nil => simp at h
    | cons a g ih =>
      rw [List.flatten_cons,List.length_append]
      rcases List.mem_cons.mp h with rfl | ht
      · omega
      · have := ih ht; omega
  exact (visits_of_width f _ (fun c h => (row f c h).trans total)).trans (Nat.mul_le_mul_right _ total)

private def value (x : Focus) := contribution x.2.1 x.2.2
private theorem row_terms (c : Clause) (r : ℕ) :
    (c.zipIdx.map (fun (l,j) => value (r,c.take j,l)))=terms [] c := by
  apply List.ext_getElem (by simp [terms])
  intro i _ _
  simp [terms,value]

private theorem focus_terms (f : CNF) (r : ℕ) : ((focuses r f).map value).sum=(f.map (fun c => (countRow c).1)).sum := by
  induction f generalizing r with
  | nil => rfl
  | cons c f ih =>
    have one := scan_correct c [] [] (by simp) rfl 0 0
    simp only [List.length_nil,Nat.zero_add] at one
    simp only [focuses,List.map_append,List.sum_append,List.map_map,List.map_cons,List.sum_cons,ih]
    change (c.zipIdx.map (fun (l,j) => value (r,c.take j,l))).sum+_=(scan c [] 0 0 0).1+_
    rw [row_terms,one]

theorem count_edges (f : CNF) : (edges f).length=(KleinOctantSATClauseFreeVariables.names f).card+
    (f.map (fun c => (countRow c).1)).sum := by
  rw [KleinOctantSATFirstTrueColumnCount.columns,←focus_terms f 0]
  congr 1
  rw [←Fin.sum_ofFn]
  apply congrArg List.sum
  have len (g : CNF) (r : ℕ) : (focuses r g).length=g.flatten.length := by
    induction g generalizing r with
    | nil => rfl
    | cons c g ih => simp [focuses,ih]
  apply List.ext_getElem (by simp [KleinOctantSATFirstTrueVertexNumbers.flatten_count,len])
  intro j hj _
  have bound : j<(positions f).length := by simpa only [List.length_ofFn] using hj
  have h := focus_at f (⟨j,bound⟩ : Occ f)
  rw [List.getElem?_eq_getElem (by rw [len,←KleinOctantSATFirstTrueVertexNumbers.flatten_count]; exact bound)] at h
  simp only [List.getElem_ofFn,List.getElem_map,Option.some.inj h,value]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueRowCounter
