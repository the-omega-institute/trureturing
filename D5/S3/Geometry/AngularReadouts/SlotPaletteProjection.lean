/- GID: D5/S3/Geometry/AngularReadouts/SlotPaletteProjection
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SlotPaletteProjection
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational monomial projection to the n by n permanent needs at least n squared slot exponent generators for n at least four, independently of the source degree or coordinate cap. -/
import D5.S3.Geometry.AngularReadouts.PermutationGeneratorCount

namespace D5.S3.Geometry.AngularReadouts.SlotPaletteProjection
open SharedSlotPermanentBarrier SharedSlotBoxSupport BoxCoefficientTickets
open FreeSlotPolynomial MvPolynomial IntervalTape IntervalSlotReader RunCoefficientWitness
set_option autoImplicit false
variable {v n t : ℕ} {I τ : Type} [Fintype I]

/-- Each source monomial exponent is the sum of the exponent vectors on its used entries. -/
def generated (p : MvPolynomial (Fin v) ℚ) (a : I → Fin v → ℕ) :=
  ∀ m ∈ p.support, ∃ h : I → ℕ, ∀ j, m j=∑ s, h s*a s j

noncomputable def projected (a : I → Fin v → ℕ) (e : Fin v → τ →₀ ℕ) (s : I) :=
  ∑ j, a s j • e j

theorem projection_generates (p : MvPolynomial (Fin v) ℚ) (a : I → Fin v → ℕ) (ha : generated p a)
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun i => monomial (e i) (q i)) p=Statement.perm ℚ n) :
    PermutationGeneratorCount.Generates (projected a e) := by
  classical
  intro π
  have hm : matching π ∈ (aeval (fun i => monomial (e i) (q i)) p).support := by
    rw [eq,permanent_support]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  obtain ⟨m,mem,expEq⟩ := Finset.mem_image.mp (projected_support p e q hm)
  obtain ⟨h,hj⟩ := ha m mem
  refine ⟨h,fun u => ?_⟩
  rw [← expEq]
  simp only [dest,projected,Finsupp.finsetSum_apply,Finsupp.smul_apply,nsmul_eq_mul,Nat.cast_id,hj,Finset.sum_mul,
    Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

theorem projection_lower (p : MvPolynomial (Fin v) ℚ) (a : I → Fin v → ℕ) (ha : generated p a)
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : 4≤n)
    (eq : aeval (fun i => monomial (e i) (q i)) p=Statement.perm ℚ n) :
    n*n≤Fintype.card I := by
  exact PermutationGeneratorCount.lower _ large (projection_generates p a ha e q eq)

/-- At most 36 entries per table, even if a table can be reused arbitrarily many times. -/
theorem label_bound {T : Type} [Fintype T] (p : MvPolynomial (T × Name) ℚ)
    (e : T × Name → (Fin n × Fin n) →₀ ℕ) (q : T × Name → ℚ) (large : 4≤n)
    (eq : aeval (fun s => monomial (e s) (q s)) p=Statement.perm ℚ n) :
    n*n≤36*Fintype.card T := by
  classical
  let u := Fintype.equivFin (T × Name)
  let p' := rename u p
  have uses : generated p' (fun a j => if a=j then 1 else 0) := by
    intro m _
    exact ⟨fun a => m a,fun j => by simp⟩
  have same : aeval (fun j => monomial (e (u.symm j)) (q (u.symm j))) p'=Statement.perm ℚ n := by
    rw [show p'=rename u p by rfl,aeval_rename]
    simpa only [Function.comp_def,Equiv.symm_apply_apply] using eq
  have h := projection_lower p' _ uses _ _ large same
  simpa only [Fintype.card_fin,Fintype.card_prod,names,Nat.mul_comm (Fintype.card T)] using h

/-- Source exponents built from these tables obey the same bound even
    when the source uses a separate set of variables. -/
theorem tables (p : MvPolynomial (Fin v) ℚ) (rows : Fin t → Slot → Entry v)
    (uses : generated p (fun s : Fin t × Name => (rows s.1 (readName s.2)).2))
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : 4≤n)
    (eq : aeval (fun i => monomial (e i) (q i)) p=Statement.perm ℚ n) : n*n≤36*t := by
  simpa only [Fintype.card_prod,Fintype.card_fin,names,Nat.mul_comm t] using
    projection_lower p _ uses e q large eq

/-- A scheduled run uses table r.1 at the gate and repetition count in r.2. -/
abbrev Scheduled (t : ℕ) := List (Fin t × PackedRayFrames.GateRun)

def input (tables : Fin t → Slot → Entry v) (rs : Scheduled t) : Input v :=
  rs.map fun r => (tables r.1,r.2)

private theorem counts (tables : Fin t → Slot → Entry v) (rs : Scheduled t) :
    ∃ h : Fin t × Name → ℕ, ∀ j, exponent (input tables rs) j =
      ∑ s, h s*(tables s.1 (readName s.2)).2 j := by
  classical
  induction rs with
  | nil => exact ⟨fun _ => 0,by simp [input,exponent]⟩
  | cons r rs ih =>
    obtain ⟨k,g,n⟩ := r
    obtain ⟨h,eq⟩ := ih
    let pos := (k,name (slot g))
    refine ⟨fun s => (if pos=s then n else 0)+h s,fun j => ?_⟩
    change n*(tables k (slot g)).2 j+exponent (input tables rs) j=_
    rw [eq]
    simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,pos,native]

theorem scheduled_generated {κ : Type} (tables' : Fin t → Slot → Entry v)
    (s : Finset κ) (runs : κ → Scheduled t) :
    generated (RayWitnessDegree.witnessSum s (fun i => asRows (input tables' (runs i))))
      (fun u : Fin t × Name => (tables' u.1 (readName u.2)).2) := by
  intro m hm
  have h := mem_support_iff.mp hm
  rw [RayWitnessDegree.witnessSum,coeff_sum] at h
  obtain ⟨i,_,nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [monomial_exact,coeff_monomial] at nonzero
  split at nonzero
  · rename_i same
    subst m
    exact counts tables' (runs i)
  · contradiction

/-- A finite sum of actual gate runs can reuse any of its t tables in any order.
    Restrict the finite index set to the candidates accepted by the verifier. -/
theorem scheduled_tables {κ : Type} (tables' : Fin t → Slot → Entry v)
    (s : Finset κ) (runs : κ → Scheduled t)
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : 4≤n)
    (eq : aeval (fun i => monomial (e i) (q i))
      (RayWitnessDegree.witnessSum s (fun i => asRows (input tables' (runs i))))=Statement.perm ℚ n) :
    n*n≤36*t := by
  exact tables _ tables' (scheduled_generated tables' s runs) e q large eq

theorem shared_box (cap depth : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → (Fin n × Fin n) →₀ ℕ) (q : Fin v → ℚ) (large : 7≤n) :
    aeval (fun i => monomial (e i) (q i)) (polynomial cap depth c ws row)≠Statement.perm ℚ n := by
  intro eq
  have h := projection_lower (polynomial cap depth c ws row)
    (fun s : Name => (row (readName s)).2) (generators cap depth c ws row) e q (by omega) eq
  rw [names] at h
  have := Nat.mul_le_mul large large
  omega

end D5.S3.Geometry.AngularReadouts.SlotPaletteProjection
