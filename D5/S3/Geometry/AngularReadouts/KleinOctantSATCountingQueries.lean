/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATCountingQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATCountingQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At most q² nonadaptive marked-grid root queries recover the Boolean permanent for every q-by-q graph without a supplied matching. The forward accumulator after every deletion is the exact residual matching count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATRootOracle

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingQueries
set_option autoImplicit false

open KleinOctantSATOneEdgeCancellation KleinOctantSATRootOracle Finset
variable {q : ℕ}

/-- Each successive mask is determined by the input edges before any answer is read. -/
def queries (update : Mask q → Edge q → Mask q) (E : Mask q) : List (Edge q) → List (Query q)
  | [] => []
  | e::es => (E,e)::queries update (update E e) es

theorem query_length (update : Mask q → Edge q → Mask q) (E : Mask q) (es : List (Edge q)) :
    (queries update E es).length=es.length := by
  induction es generalizing E <;> simp_all [queries]

def dropFactor : Option ℚ → ℚ
  | none => 1
  | some t => t/(t-1)

/-- The counter is updated as each answer is read, keeping each intermediate equal to a
matching count of the corresponding partial graph. -/
def updateCount (initial : ℚ) (answers : List (Option ℚ)) :=
  answers.foldl (fun total a => total*dropFactor a) initial

theorem drop_step (E : Mask q) (e : Edge q) :
    ((matchings E).card:ℚ)*dropFactor (response (E,e))=(matchings (remove E e)).card := by
  rw [remove_eq,←counts E e]
  let b := (through E e).card
  let a := (around E e).card
  change ((b+a:ℕ):ℚ)*dropFactor (if b=0 then none else some (-(a:ℚ)/b))=a
  by_cases hb : b=0
  · simp [hb,dropFactor]
  · have pos : 0<(b:ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hb
    have nonneg : 0≤(a:ℚ) := Nat.cast_nonneg _
    have nz : -(a:ℚ)/(b:ℚ)-1≠0 := by
      have := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr nonneg) pos.le
      linarith
    simp only [hb,ite_false,dropFactor,Nat.cast_add]
    rw [←mul_div_assoc,div_eq_iff nz]
    field_simp [pos.ne']
    ring

theorem drop_prefix (E : Mask q) (es : List (Edge q)) :
    updateCount (matchings E).card ((queries remove E es).map response)=
      (matchings (es.foldl remove E)).card := by
  induction es generalizing E with
  | nil => rfl
  | cons e es ih =>
    simp only [queries,List.map_cons,List.foldl_cons,updateCount]
    rw [drop_step]
    exact ih _

def full (q : ℕ) : Mask q := fun _ _ => true
def missing (E : Mask q) : List (Edge q) :=
  ((List.finRange q) ×ˢ (List.finRange q)).filter fun e => !(E e.1 e.2)

private theorem remains (E : Mask q) (es : List (Edge q)) (i j : Fin q) :
    es.foldl remove E i j=true ↔ E i j=true ∧ (i,j)∉es := by
  induction es generalizing E with
  | nil => simp
  | cons e es ih => simp [ih,remove,and_assoc]

theorem final_mask (E : Mask q) : (missing E).foldl remove (full q)=E := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  simp [remains,full,missing,List.mem_product]

def requests (E : Mask q) := queries remove (full q) (missing E)

theorem request_bound (E : Mask q) : (requests E).length≤q*q := by
  rw [requests,query_length]
  simpa [missing,List.length_product] using List.length_filter_le
    (fun e : Edge q => !(E e.1 e.2)) ((List.finRange q) ×ˢ (List.finRange q))

def recover (q : ℕ) (answers : List (Option ℚ)) : ℚ := updateCount q.factorial answers

theorem recover_count (E : Mask q) : recover q ((requests E).map response)=(matchings E).card := by
  have initial : (matchings (full q)).card=q.factorial := by simp [matchings,full,Fintype.card_perm]
  rw [recover,←initial,requests,drop_prefix,final_mask]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingQueries
