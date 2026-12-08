/- GID: D5/S3/Geometry/AngularReadouts/TernaryBoxPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TernaryBoxPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ternary window witnesses obstruct the saturated six by six permanent in large boxes and give a finite incidence test for every smaller box. -/
import D5.S3.Geometry.AngularReadouts.TernaryWindowWitness

namespace D5.S3.Geometry.AngularReadouts.TernaryBoxPermanent
open BlueprintRayAddress ProjectiveRayTerminal PrimitiveGateReduction IntervalSlotReader IntervalTape
open FreeSlotPolynomial SlotCompletion BoundedSlotPermanent SaturatedSlotMultiplicity SlotBoxIncidence
open TernaryWindowWitness SaturatedWindowObstruction RunCoefficientWitness MvPolynomial
set_option autoImplicit false
variable {v : ℕ}
attribute [local irreducible] kept records gatesFor

def rare : Name := ⟨(1,1),by decide⟩

private def splitWord (a : Fin 6 → Gate) : WordIndex 5 := (a 0,fun i => a i.succ)
private theorem split_gates (a : Fin 6 → Gate) : gatesOf (splitWord a)=List.ofFn a := by
  rw [List.ofFn_succ]; rfl

/-- Every repeating certificate that passes the windows must lie outside the box. -/
theorem certificate_outside (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) (x : Fin 6 → Fin 3) (pass : tests (List.ofFn (gatesFor x)) ws) :
    cap<cost c (List.ofFn (gatesFor x)) := by
  obtain ⟨_,_,clean⟩ := matching_records cap c ws row e q eq
  let b := splitWord (gatesFor x)
  have wrong := (bounds x c).1
  by_contra! fit
  apply wrong
  rw [← split_gates]
  apply clean b
  with_reducible apply (kept_iff (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=b)).mpr
  change tests (gatesOf (splitWord (gatesFor x))) ws ∧ _
  simp only [b,split_gates]
  constructor
  · exact pass
  · let r := address c (List.ofFn (gatesFor x))
    change r.1≤cap ∧ r.2.1≤cap ∧ r.2.2≤cap
    change max r.1 (max r.2.1 r.2.2)≤cap at fit
    simpa only [max_le_iff] using fit

/-- Every accepted six-frame record must be cheaper to admit than its
    repeated-slot witness, for any permanent projection at capacity. -/
theorem before_repeat (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) (a : WordIndex 5) (ha : a∈kept cap 5 c ws) :
    cap<cost c (List.ofFn (gatesFor (shadow (gatesOf a)))) := by
  apply certificate_outside cap c ws row e q eq
  let orig : Fin 6 → Gate := Fin.cons (α:=fun _ => Gate) a.1 a.2
  have origGs : List.ofFn orig=gatesOf a := by simp [orig,gatesOf,List.ofFn_succ]
  have pass := (kept_iff (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=a)).mp (by with_reducible exact ha)
  rw [← origGs]
  exact covers orig ws (origGs ▸ pass.1)

/-- Such a projection at any positive frame depth would need cap below 309. -/
theorem cap_bound (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) : N+1=6 ∧ cap<309 := by
  have fixed := necessary_depth cap N c ws row e q eq
  obtain rfl : N=5 := by omega
  obtain ⟨_,pick,_⟩ := matching_records cap c ws row e q eq
  obtain ⟨a,ha,_⟩ := pick (Equiv.refl _)
  exact ⟨rfl,(before_repeat cap c ws row e q eq a (by with_reducible exact ha)).trans_le (bounds _ c).2⟩

/-- The upper endpoint is exclusive. Zero denotes a rejected read or one
    that cannot realize a matching through the designated diagonal slot. -/
def wordLimit (c : Fin 3) (w : Word) : ℕ :=
  match unpack c w with
  | none => 0
  | some gs =>
    if rare∈labels gs ∧ (labels gs).Nodup then cost c (List.ofFn (gatesFor (shadow gs))) else 0

def limit (c : Fin 3) (p : Ray) : ℕ := ((primitiveRead 18 p).map (wordLimit c)).getD 0

def pool (cap : ℕ) (c : Fin 3) :=
  (Finset.Iic ((cap,cap,cap) : Ray)).filter (fun p => cap<limit c p)

theorem required (cap : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap 18 c ws row)=
      Statement.perm ℚ 6) : 120≤(pool cap c).card := by
  obtain ⟨_,_,clean⟩ := matching_records cap c ws row e q eq
  apply required_pool cap c ws row e q eq rare
  intro a ha contains
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_Iic.mpr (kept_iff (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=a) |>.mp (by with_reducible exact ha)).2,?_⟩
  let w := IntervalBlueprintSlots.word (SortedRayRecords.blocksFor c (gatesOf a))
  have read : primitiveRead 18 (address c (gatesOf a))=some w := (primitive_iff ..).mpr
    ⟨by simp [w,SortedRayRecords.size,gatesOf],rfl⟩
  simpa [limit,wordLimit,read,w,unpack,SortedRayRecords.parse_word,SortedRayRecords.gates_blocksFor,contains,clean a (by with_reducible exact ha)]
    using before_repeat cap c ws row e q eq a (by with_reducible exact ha)

/-- A compact certificate can supply an upper bound for the number of live
    rays at every small cap. This proposition retains all three offsets. -/
theorem impossible_of_counts (counts : ∀ (b : Fin 309) (k : Fin 3), (pool b.val k).card<120)
    (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)≠
      Statement.perm ℚ 6 := by
  intro eq
  obtain ⟨depth,small⟩ := cap_bound cap N c ws row e q eq
  obtain rfl : N=5 := by omega
  exact (counts ⟨cap,small⟩ c).not_ge (required cap c ws row e q eq)

end D5.S3.Geometry.AngularReadouts.TernaryBoxPermanent
