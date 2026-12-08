/- GID: D5/S3/Geometry/AngularReadouts/BoxCoefficientTickets
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BoxCoefficientTickets
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A native primitive-ray box coefficient for nonnegative monomial slot weights counts fixed-width coordinate and ticket fields, with no extra ticket needed for zero-one row coefficients. -/
import D5.S3.Geometry.AngularReadouts.RunCoefficientWitness
import D5.S3.Geometry.AngularReadouts.BinaryDepthWindows

namespace D5.S3.Geometry.AngularReadouts.BoxCoefficientTickets
open BlueprintRayAddress IntervalTape IntervalSlotReader IntervalRayColoring PackedSlotQueries
open BinaryDepthReader BinaryDepthWindows RunCoefficientWitness MvPolynomial PackedRayFrames
set_option autoImplicit false
variable {v : ℕ}

abbrev Code (b : ℕ) := Fin (2^b) × Fin (2^b) × Fin (2^b)
def decode {b : ℕ} (x : Code b) : Ray := (x.1.val,x.2.1.val,x.2.2.val)

theorem injective (b : ℕ) : Function.Injective (decode (b:=b)) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simpa [decode,Fin.ext_iff] using h

/-- Reject nonprimitive coordinates, failed reads, unframed depths and failed windows. -/
def rows (depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v) (p : Ray) :
    Option (Input v) := do
  let o ← primitiveAt depth p
  let rs ← gateRuns c o
  if ws.all (fun w => decide (windowValue rs w=obs w.color)) then
    some (rs.map (fun r => (row,r)))
  else none

private theorem unit_content (depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (p : Ray) (hr : (rows depth c ws row p).isSome=true) : ProjectiveRayTerminal.content p=1 := by
  by_contra h
  simp [rows,primitiveAt,h] at hr

/-- Positive rescalings cannot give two distinct accepting coordinate fields. -/
theorem unique_direction (b depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (x y : Code b) (hx : (rows depth c ws row (decode x)).isSome=true)
    (hy : (rows depth c ws row (decode y)).isSome=true)
    (dir : ProjectiveRayTerminal.sameDirection (decode x) (decode y)) : x=y := by
  obtain ⟨a,k,ha,hk,eq⟩ := dir
  have same := congrArg ProjectiveRayTerminal.primitive eq
  rw [ProjectiveRayTerminal.primitive_scale _ ha,ProjectiveRayTerminal.primitive_scale _ hk] at same
  apply injective b
  have ux := unit_content depth c ws row _ hx
  have uy := unit_content depth c ws row _ hy
  simpa only [ProjectiveRayTerminal.primitive,ux,uy,Nat.div_one] using same

private noncomputable def weight (xs : Option (Input v)) : MvPolynomial (Fin v) ℚ :=
  (xs.map (fun a => runProduct (asRows a))).getD 0

noncomputable def polynomial (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v) :=
  ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), weight (rows depth c ws row p)

def check (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (t : ℕ) (e : Fin v → ℕ) (z : Code cap.size × Fin (2^t)) : Bool :=
  let p := decode z.1
  decide (p≤((cap,cap,cap) : Ray)) &&
    ((rows depth c ws row p).any (fun a => accept t e a z.2))

private theorem boxSum (cap : ℕ) (f : Ray → ℚ) :
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), f p =
      ∑ x : Code cap.size, if decode x≤((cap,cap,cap) : Ray) then f (decode x) else 0 := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun x _ => decode x)
  · intro x hx; exact Finset.mem_Iic.mpr (Finset.mem_filter.mp hx).2
  · intro x _ y _ h; exact injective _ h
  · intro p hp
    obtain ⟨hx,hy,hz⟩ := Finset.mem_Iic.mp hp
    let x : Code cap.size := (⟨p.1,hx.trans_lt (Nat.lt_size_self cap)⟩,
      ⟨p.2.1,hy.trans_lt (Nat.lt_size_self cap)⟩,⟨p.2.2,hz.trans_lt (Nat.lt_size_self cap)⟩)
    exact ⟨x,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Finset.mem_Iic.mp hp⟩,rfl⟩
  · intros; rfl

/-- Exactly three cap.size-bit coordinates and a t-bit ticket. A matching
    monomial can contribute up to and including 2^t copies. -/
theorem coefficient (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (t : ℕ) (e : Fin v → ℕ)
    (bound : ∀ p ≤ ((cap,cap,cap) : Ray), ∀ a, rows depth c ws row p=some a →
      (∀ j, exponent a j=e j) → multiplicity a≤2^t) :
    (polynomial cap depth c ws row).coeff (index e) =
      ((Finset.univ.filter (fun z => check cap depth c ws row t e z=true)).card : ℚ) := by
  rw [polynomial,coeff_sum,boxSum,← Finset.sum_boole]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : decode x≤((cap,cap,cap) : Ray)
  · rw [ite_eq_left h]
    cases hr : rows depth c ws row (decode x) with
    | none => simp [weight,check,h,hr]
    | some a =>
      simpa [weight,check,h,hr,Finset.sum_boole] using local_count t e a (bound _ h a hr)
  · simp [check,h]

private theorem unit_bound (rs : List GateRun) (row : Slot → Entry v) (small : ∀ s, (row s).1≤1) :
    multiplicity (rs.map (fun r => (row,r)))≤1 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨g,n⟩ := r
    have le := Nat.pow_le_pow_left (small (slot g)) n
    simpa only [List.map_cons,RunCoefficientWitness.multiplicity,one_pow,one_mul] using Nat.mul_le_mul le ih

theorem zero_one (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (small : ∀ s, (row s).1≤1) (e : Fin v → ℕ) :
    (polynomial cap depth c ws row).coeff (index e) =
      ((Finset.univ.filter (fun z => check cap depth c ws row 0 e z=true)).card : ℚ) := by
  apply coefficient
  intro p _ a hr _
  cases ho : primitiveAt depth p with
  | none => simp [rows,ho] at hr
  | some o =>
    cases hg : gateRuns c o with
    | none => simp [rows,ho,hg] at hr
    | some rs =>
      simp [rows,ho,hg] at hr
      exact hr.2 ▸ unit_bound rs row small

end D5.S3.Geometry.AngularReadouts.BoxCoefficientTickets
