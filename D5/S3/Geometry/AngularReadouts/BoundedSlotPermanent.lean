/- GID: D5/S3/Geometry/AngularReadouts/BoundedSlotPermanent
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoundedSlotPermanent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native single-table box polynomial sums exactly the window records whose primitive coordinates fit; at full coverage no monomial projection gives the six by six permanent. -/
import D5.S3.Geometry.AngularReadouts.SaturatedWindowObstruction
import D5.S3.Geometry.AngularReadouts.PrimitiveGateReduction

namespace D5.S3.Geometry.AngularReadouts.BoundedSlotPermanent
open BlueprintRayAddress BinaryDepthReader BinaryDepthWindows ProjectiveRayTerminal PrimitiveGateReduction
open IntervalTape IntervalSlotReader PackedSlotQueries PackedRayFrames RunCoefficientWitness MvPolynomial
open SharedSlotPermanentBarrier SlotPaletteProjection SaturatedSlotMultiplicity SaturatedWindowObstruction
set_option autoImplicit false
variable {v N : ℕ}

private noncomputable def product (row : Slot → Entry v) (gs : List Gate) : MvPolynomial (Fin v) ℚ :=
  (gs.map fun g => monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ)).prod

private theorem expand_product (row : Slot → Entry v) (rs : List GateRun) :
    runProduct (asRows (rs.map (fun r => (row,r))))=product row (expand rs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨g,n⟩ := r
    change (monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ))^n *
      runProduct (asRows (rs.map (fun r => (row,r))))=product row (List.replicate n g++expand rs)
    rw [ih]
    simp [product]

open scoped Classical in
private theorem replay (depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v) (p : Ray) :
    BoxCoefficientTickets.weight (BoxCoefficientTickets.rows depth c ws row p) =
    ((primitiveRead depth p).map (value (fun gs => if SlotCompletion.tests gs ws then product row gs else 0) c)).getD 0 := by
  rw [← primitive_exact]
  cases h : primitiveAt depth p with
  | none => simp [BoxCoefficientTickets.rows,BoxCoefficientTickets.weight,h]
  | some o =>
    have decoded := gates_exact c o
    cases hr : gateRuns c o with
    | none =>
      simp only [hr,Option.map_none] at decoded
      simp [BoxCoefficientTickets.rows,BoxCoefficientTickets.weight,h,hr,value,unpack,← decoded]
    | some rs =>
      simp only [hr,Option.map_some] at decoded
      simp only [BoxCoefficientTickets.rows,h,BoxCoefficientTickets.weight,
        Option.map_some,value,unpack,← decoded,Option.getD_some]
      by_cases pass : SlotCompletion.tests (expand rs) ws
      · have yes := (tests_exact rs ws).mpr pass
        simp [hr,List.all_eq_true,pass,expand_product]
        rw [ite_eq_left yes]; rfl
      · have no := (tests_exact rs ws).not.mpr pass
        simp [hr,List.all_eq_true,no,pass]

def gatesOf (a : WordIndex N) := a.1::List.ofFn a.2
noncomputable def kept (cap N : ℕ) (c : Fin 3) (ws : List Window) :=
  (records N ws).filter (fun a => address c (gatesOf a)≤((cap,cap,cap) : Ray))

def oneTable (a : WordIndex N) := schedule (0 : Fin 1) (fun _ => 0) a

theorem oneTable_gates (a : WordIndex N) : oneTable a=(gatesOf a).map (fun g => (0,g,1)) := by
  simp [oneTable,schedule,gatesOf,List.map_ofFn,Function.comp_def]

private theorem single_product (a : WordIndex N) (row : Slot → Entry v) :
    runProduct (asRows (input (fun _ => row) (oneTable a)))=product row (gatesOf a) := by
  have inputs : input (fun _ => row) (oneTable a)=(gatesOf a).map (fun g => (row,g,1)) := by
    simp [input,oneTable,schedule,gatesOf,List.map_ofFn,Function.comp_def]
  rw [inputs]
  have expanded (gs : List Gate) : expand (gs.map (fun g => (g,1)))=gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih => change g::expand (gs.map _) = g::gs; rw [ih]
  simpa only [List.map_map,Function.comp_def,expanded] using expand_product row ((gatesOf a).map (fun g => (g,1)))

/-- The equality retains the coordinate cut for every cap, including zero. -/
theorem box_records (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v) :
    BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row =
      RayWitnessDegree.witnessSum (kept cap N c ws) (fun a => asRows (input (fun _ => row) (oneTable a))) := by
  classical
  simp only [BoxCoefficientTickets.polynomial,replay,sum_tapes_bounded]
  rw [← (Fin.consEquiv (fun _ : Fin (N+1) => Gate)).sum_comp]
  simp only [RayWitnessDegree.witnessSum,kept,records,Fin.consEquiv_apply,
    List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,single_product]
  rw [Finset.sum_filter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  let gs := gatesOf a
  change (if address c gs≤((cap,cap,cap) : Ray) then
    (if SlotCompletion.tests gs ws then product row gs else 0) else 0)=
    (if SlotCompletion.tests gs ws then (if address c gs≤((cap,cap,cap) : Ray) then product row gs else 0) else 0)
  by_cases fit : address c gs≤((cap,cap,cap) : Ray) <;>
    by_cases pass : SlotCompletion.tests gs ws <;> simp [fit,pass]

theorem full (cap N : ℕ) (c : Fin 3) (ws : List Window) (large : 3*2^(3*(N+1))≤cap) :
    kept cap N c ws=records N ws := by
  apply Finset.filter_true_of_mem
  intro a _
  have h := address_bound c (gatesOf a)
  simp only [gatesOf,List.length_cons,List.length_ofFn] at h
  exact h.trans ⟨large,large,large⟩

theorem impossible_full (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) (large : 3*2^(3*(N+1))≤cap) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)≠
      Statement.perm ℚ 6 := by
  rw [box_records,full _ _ _ _ large]
  exact impossible (fun _ : Fin 1 => row) e q ws 0 (fun _ => 0) (by decide) (by decide)

private theorem histogram_size (f : Fin 1 × FreeSlotPolynomial.Name → Cell 6)
    (gs : List Gate) : (∑ u, hist f (gs.map (fun g => (0,g,1))) u)=gs.length := by
  induction gs with
  | nil => simp [hist]
  | cons g gs ih =>
    simp only [List.map_cons,hist,one_smul,Finsupp.add_apply,Finset.sum_add_distrib,ih]
    simp [Finsupp.single_apply,Nat.add_comm]

/-- At equality of the 36 slots and the 36 matrix cells each recorded frame
    must project to one cell. The permanent therefore fixes the number of frames. -/
theorem necessary_depth (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) : N+1=6 := by
  classical
  rw [box_records] at eq
  obtain ⟨f,normal,_⟩ := saturated (fun _ : Fin 1 => row) e q (kept cap N c ws) oneTable
    (by decide) (by decide) eq
  have normalized := normal (Equiv.refl _)
  have pos : 0<count (kept cap N c ws) oneTable f (matching (Equiv.refl _)) := by
    by_contra! zero
    simp [Nat.eq_zero_of_le_zero zero] at normalized
  obtain ⟨a,mem⟩ := Finset.card_pos.mp pos
  have matchId := (Finset.mem_filter.mp mem).2
  rw [oneTable_gates] at matchId
  have length := histogram_size f (gatesOf a)
  rw [matchId,Fintype.sum_prod_type] at length
  have one (i : Fin 6) : (∑ j : Fin 6, matching (Equiv.refl _) (i,j))=1 := by
    rw [Finset.sum_eq_single i]
    · simp [entry]
    · intro j _ ne; simp [entry,ne]
    · simp
  have total : (∑ i : Fin 6, ∑ j : Fin 6, matching (Equiv.refl _) (i,j))=6 := by simp [one]
  rw [total] at length
  simpa only [gatesOf,List.length_cons,List.length_ofFn] using length.symm

/-- Outside this finite range the 36-slot native family cannot project to
    the generic six by six permanent, regardless of the chosen windows. -/
theorem necessary_range (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) : N+1=6 ∧ cap<786432 := by
  have fixed := necessary_depth cap N c ws row e q eq
  refine ⟨fixed,?_⟩
  by_contra! big
  exact impossible_full cap N c ws row e q (by rwa [fixed]) eq

end D5.S3.Geometry.AngularReadouts.BoundedSlotPermanent
