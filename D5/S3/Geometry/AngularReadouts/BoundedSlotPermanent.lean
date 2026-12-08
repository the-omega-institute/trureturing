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

open scoped Classical in
/-- Expand an arbitrary native coordinate cube at a whole frame depth.
    Each retained ordered word contributes the product of its table entries. -/
theorem frame_sum (B T : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v) :
    BoxCoefficientTickets.polynomial B (3*T) c ws row =
      ∑ a : Fin T → Gate, if address c (List.ofFn a)≤((B,B,B) : Ray) ∧
        SlotCompletion.tests (List.ofFn a) ws then
        ∏ i, monomial (index (row (slot (a i))).2) ((row (slot (a i))).1 : ℚ) else 0 := by
  classical
  simp only [BoxCoefficientTickets.polynomial,replay,sum_tapes_bounded]
  apply Finset.sum_congr rfl
  intro a _
  by_cases box : address c (List.ofFn a)≤((B,B,B) : Ray) <;>
    by_cases pass : SlotCompletion.tests (List.ofFn a) ws <;>
    simp [box,pass,product,List.map_ofFn,Function.comp_def,List.prod_ofFn]

/-- A single complete frame with no windows counts each ordered gate once. -/
theorem one_frame (c : Fin 3) (row : Slot → Entry v) :
    BoxCoefficientTickets.polynomial 24 3 c [] row =
      ∑ g : Gate, monomial (index (row (slot g)).2) ((row (slot g)).1 : ℚ) := by
  classical
  let wt := fun gs => if SlotCompletion.tests gs [] then product row gs else 0
  have bridge (n : ℕ) : BoxCoefficientTickets.polynomial (3*2^(3*n)) (3*n) c [] row =
      ∑ a : Fin n → Gate, wt (List.ofFn a) := by
    unfold BoxCoefficientTickets.polynomial
    simp only [replay]
    exact sum_tapes n c wt
  refine (bridge 1).trans ?_
  apply Fintype.sum_equiv (Equiv.funUnique (Fin 1) Gate)
  intro f
  simp [wt,product,List.ofFn_succ,SlotCompletion.tests,Equiv.funUnique_apply]

/-- At depth zero, or at a depth that cannot be parsed into whole frames,
    every coordinate contributes a constant. A nonconstant permanent image
    therefore requires a positive multiple of three even for arbitrary substitutions. -/
theorem parsed_frames {d : ℕ} (cell : Fin d) (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → MvPolynomial (Cell d) ℚ)
    (eq : aeval f (BoxCoefficientTickets.polynomial cap depth c ws row)=Statement.perm ℚ d) :
    ∃ N : ℕ, depth=3*(N+1) := by
  classical
  by_contra none
  have constant (p : Ray) : BoxCoefficientTickets.weight (BoxCoefficientTickets.rows depth c ws row p)=0 ∨
      BoxCoefficientTickets.weight (BoxCoefficientTickets.rows depth c ws row p)=1 := by
    rw [replay]
    cases hr : primitiveRead depth p with
    | none => exact Or.inl rfl
    | some w =>
      have len := ((primitive_iff ..).mp hr).1
      simp only [Option.map_some,Option.getD_some,value,unpack]
      cases hp : SortedRayRecords.parse w with
      | none => exact Or.inl rfl
      | some ks =>
        rw [SortedRayRecords.parse_inverse w ks hp,SortedRayRecords.word_size] at len
        cases ks with
        | nil =>
          by_cases good : SlotCompletion.tests [] ws
          · right; simp [IntervalBlueprintSlots.gates,good,product]
          · left; simp [IntervalBlueprintSlots.gates,good]
        | cons k ks => exact (none ⟨ks.length,len.symm⟩).elim
  let π : Equiv.Perm (Fin d) := 1
  have nz : (0 : Cell d →₀ ℕ)≠matching π := by
    intro bad
    have at0 := congrArg (fun e : Cell d →₀ ℕ => e (cell,cell)) bad
    simp [entry,π] at at0
  have coeff := matching_coeff π
  rw [←eq,BoxCoefficientTickets.polynomial,map_sum,coeff_sum] at coeff
  have vanishes (p : Ray) :
      (aeval f (BoxCoefficientTickets.weight (BoxCoefficientTickets.rows depth c ws row p))).coeff (matching π)=0 := by
    rcases constant p with z|one
    · simp [z]
    · simp [one,coeff_one,nz]
  simp only [vanishes,Finset.sum_const_zero,zero_ne_one] at coeff

theorem positive_frames (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (f : Fin v → MvPolynomial (Cell 6) ℚ)
    (eq : aeval f (BoxCoefficientTickets.polynomial cap depth c ws row)=Statement.perm ℚ 6) :
    ∃ N : ℕ, depth=3*(N+1) :=
  parsed_frames (0 : Fin 6) cap depth c ws row f eq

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
