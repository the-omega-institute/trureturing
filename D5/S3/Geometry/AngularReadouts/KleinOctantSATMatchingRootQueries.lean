/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMatchingRootQueries
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMatchingRootQueries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A supplied perfect matching gives a nonadaptive list of q queries, each with a unique rational root. Multiplying the q factors one minus the root recovers the original matching count. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATCountingQueries

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingRootQueries
set_option autoImplicit false

open KleinOctantSATOneEdgeCancellation KleinOctantSATRootOracle KleinOctantSATCountingQueries Finset
variable {q : ℕ}

private theorem kept {E : Mask q} {p : Perm q} (hp : p∈matchings E) (j : Fin q) :
    p∈matchings (force E (p j,j)) := by
  rw [force_eq]
  exact mem_filter.mpr ⟨hp,rfl⟩

private theorem pin_step {E : Mask q} {p : Perm q} (hp : p∈matchings E) (j : Fin q) :
    ∃ t : ℚ, response (E,(p j,j))=some t ∧
      ((matchings (force E (p j,j))).card:ℚ)*(1-t)=(matchings E).card := by
  let e : Edge q := (p j,j)
  have used : p∈through E e := mem_filter.mpr ⟨hp,rfl⟩
  have nz : (through E e).card≠0 := (card_pos.mpr ⟨p,used⟩).ne'
  refine ⟨-(↑(around E e).card:ℚ)/(through E e).card,?_,?_⟩
  · change response (E,e)=_
    simp [response,nz]
  rw [force_eq,←counts E (p j,j)]
  change ((through E e).card:ℚ)*(1-(-(around E e).card/(through E e).card))=_
  have h : ((through E e).card:ℚ)≠0 := Nat.cast_ne_zero.mpr nz
  change _=(((through E e).card+(around E e).card:ℕ):ℚ)
  push_cast
  field_simp
  ring

def pins (p : Perm q) (js : List (Fin q)) : List (Edge q) := js.map fun j => (p j,j)

theorem pin_queries_unique {E : Mask q} {p : Perm q} (hp : p∈matchings E) (js : List (Fin q)) :
    ∀ x ∈ queries force E (pins p js), ∃ t, response x=some t := by
  induction js generalizing E with
  | nil => simp [pins,queries]
  | cons j js ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · obtain ⟨t,ans,_⟩ := pin_step hp j
      exact ⟨t,ans⟩
    · exact ih (kept hp j) x tail

/-- Reading the exact roots backwards reconstructs the integer count at every suffix. -/
def undoPins (last : ℚ) (roots : List ℚ) := roots.foldr (fun t count => count*(1-t)) last

theorem pin_prefix {E : Mask q} {p : Perm q} (hp : p∈matchings E) (js : List (Fin q))
    (roots : List ℚ) (answers : (queries force E (pins p js)).map response=roots.map some) :
    undoPins (matchings ((pins p js).foldl force E)).card roots=(matchings E).card := by
  induction js generalizing E roots with
  | nil =>
    cases roots <;> simp_all [pins,queries,undoPins]
  | cons j js ih =>
    cases roots with
    | nil => simp [pins,queries] at answers
    | cons t ts =>
      change _::_=_::_ at answers
      obtain ⟨head,tail⟩ := List.cons.inj answers
      obtain ⟨z,ans,step⟩ := pin_step hp j
      have eq : t=z := Option.some.inj (head.symm.trans ans)
      subst t
      change undoPins (matchings ((pins p js).foldl force (force E (p j,j)))).card ts*(1-z)=_
      rw [ih (kept hp j) ts tail]
      exact step

private theorem pinned_iff (E : Mask q) (p r : Perm q) (js : List (Fin q)) :
    r∈matchings ((pins p js).foldl force E) ↔ r∈matchings E ∧ ∀ j∈js, r j=p j := by
  induction js generalizing E with
  | nil => simp [pins]
  | cons j js ih =>
    change r∈matchings ((pins p js).foldl force (force E (p j,j))) ↔ _
    rw [ih,force_eq]
    simp [through,and_assoc]

theorem pinned_one {E : Mask q} {p : Perm q} (hp : p∈matchings E) :
    matchings ((pins p (List.finRange q)).foldl force E)={p} := by
  ext r
  rw [pinned_iff,mem_singleton]
  constructor
  · exact fun h => Equiv.ext fun j => h.2 j (List.mem_finRange j)
  · rintro rfl
    exact ⟨hp,fun _ _ => rfl⟩

def requests (E : Mask q) (p : Perm q) := queries force E (pins p (List.finRange q))

theorem request_length (E : Mask q) (p : Perm q) : (requests E p).length=q := by
  simp [requests,query_length,pins]

theorem promised_count {E : Mask q} {p : Perm q} (hp : p∈matchings E)
    (roots : List ℚ) (ans : (requests E p).map response=roots.map some) :
    undoPins 1 roots=(matchings E).card := by
  simpa [pinned_one hp] using pin_prefix hp (List.finRange q) roots ans


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMatchingRootQueries
