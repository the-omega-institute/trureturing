/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Invariant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Simultaneous vertex permutations give two density sectors, a normalized beat and eight ordered address classes. -/

import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Two-orbit densities invariant under a simultaneous vertex permutation
-/

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant

abbrev Slot := Fin 2 × Fin 4
abbrev Sector := Matrix (Fin 2) (Fin 2) ℝ

def PermutationInvariant (frame : Matrix Slot Slot ℝ) : Prop :=
  ∀ (p : Equiv.Perm (Fin 4)) (a b : Fin 2) (i j : Fin 4),
    frame (a,p i) (b,p j) = frame (a,i) (b,j)

private theorem transport_distinct_vertices {i j k l : Fin 4} (source : i ≠ j) (target : k ≠ l) :
    ∃ p : Equiv.Perm (Fin 4), p i = k ∧ p j = l := by
  have pair_injective {a b : Fin 4} (different : a ≠ b) :
      Function.Injective (![a,b] : Fin 2 → Fin 4) := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  obtain ⟨p, moves⟩ := Equiv.Perm.exists_extending_pair
    (![i,j] : Fin 2 → Fin 4) ![k,l] (pair_injective source) (pair_injective target)
  exact ⟨p, moves 0, moves 1⟩

def constantSector (frame : Matrix Slot Slot ℝ) : Sector :=
  fun a b => frame (a,0) (b,0)+3*frame (a,0) (b,1)

def orthogonalSector (frame : Matrix Slot Slot ℝ) : Sector :=
  fun a b => frame (a,0) (b,0)-frame (a,0) (b,1)

noncomputable def combineSectors (u v : Sector) : Matrix Slot Slot ℝ :=
  fun i j => (u i.1 j.1-v i.1 j.1)/4 + if i.2=j.2 then v i.1 j.1 else 0

/-- Simultaneous vertex-permutation invariance gives exactly the constant and
sum-zero sectors of the two four-slot label orbits. -/
theorem sectors_recover (frame : Matrix Slot Slot ℝ) (symmetry : PermutationInvariant frame) :
    combineSectors (constantSector frame) (orthogonalSector frame)=frame := by
  ext i j
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  by_cases h : i=j
  · subst j
    let p := Equiv.swap i 0
    have eq := symmetry p a b i i
    have i0 : p i=0 := Equiv.swap_apply_left i 0
    rw [i0] at eq
    simp only [combineSectors, constantSector, orthogonalSector, ite_true]
    rw [← eq]
    ring
  · obtain ⟨p,hi,hj⟩ := transport_distinct_vertices h (by decide : (0 : Fin 4) ≠ 1)
    have eq := symmetry p a b i j
    rw [hi,hj] at eq
    simp only [combineSectors, constantSector, orthogonalSector, ite_eq_right h, add_zero]
    rw [← eq]
    ring

theorem combined_invariant (u v : Sector) : PermutationInvariant (combineSectors u v) := by
  intro p a b i j
  simp [combineSectors]

theorem combined_sector_identifiers (u v : Sector) :
    constantSector (combineSectors u v)=u ∧ orthogonalSector (combineSectors u v)=v := by
  constructor
  · ext a b
    norm_num [constantSector,orthogonalSector,combineSectors]
    ring
  · ext a b
    norm_num [constantSector,orthogonalSector,combineSectors]

open Matrix
open scoped Kronecker

noncomputable def constantProjector : Matrix (Fin 4) (Fin 4) ℝ := fun _ _ => 1/4

noncomputable def orthogonalProjector : Matrix (Fin 4) (Fin 4) ℝ := 1-constantProjector

private theorem constant_squared : constantProjector * constantProjector = constantProjector := by
  ext i j
  norm_num [Matrix.mul_apply, constantProjector, Finset.sum_const]

private theorem orthogonal_squared : orthogonalProjector * orthogonalProjector = orthogonalProjector := by
  simp [orthogonalProjector, sub_mul, mul_sub, constant_squared]

private theorem constant_orthogonal : constantProjector * orthogonalProjector = 0 := by
  simp [orthogonalProjector, mul_sub, constant_squared]

private theorem orthogonal_constant : orthogonalProjector * constantProjector = 0 := by
  simp [orthogonalProjector, sub_mul, constant_squared]

theorem combine_kronecker (u v : Sector) :
    combineSectors u v = u ⊗ₖ constantProjector + v ⊗ₖ orthogonalProjector := by
  ext i j
  rcases i with ⟨a,i⟩
  rcases j with ⟨b,j⟩
  by_cases h : i=j <;>
    simp [combineSectors, constantProjector, orthogonalProjector, h] <;> ring

/-- Products of simultaneous invariant matrices multiply the two sector
matrices separately, with no cross terms. -/
theorem combine_mul (u v u' v' : Sector) :
    combineSectors u v * combineSectors u' v' = combineSectors (u*u') (v*v') := by
  simp only [combine_kronecker, add_mul, mul_add, ← Matrix.mul_kronecker_mul,
    constant_squared, orthogonal_squared, constant_orthogonal, orthogonal_constant,
    Matrix.kronecker_zero, add_zero, zero_add]

/-- The constant sector has multiplicity one and the orthogonal sector three. -/
theorem combine_trace (u v : Sector) : (combineSectors u v).trace = u.trace+3*v.trace := by
  rw [combine_kronecker, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker]
  have c : constantProjector.trace=1 := by
    norm_num [Matrix.trace, Matrix.diag, constantProjector, Finset.sum_const]
  have o : orthogonalProjector.trace=3 := by
    rw [orthogonalProjector, Matrix.trace_sub, c]
    norm_num [Matrix.trace_one]
  rw [c,o]
  ring

noncomputable def occupation (u v : Sector) (a : Fin 2) : ℝ := (u a a+3*v a a)/4

private noncomputable def walsh : Matrix (Fin 4) (Fin 4) ℝ :=
  (1/2 : ℝ) • !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private noncomputable def constantAxis : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal ![1, 0, 0, 0]

private theorem walsh_symmetric : walshᴴ = walsh := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [walsh]

private theorem walsh_squared : walsh * walsh = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

private theorem walsh_constant : walsh * constantProjector * walsh = constantAxis := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [walsh, constantProjector, constantAxis, Matrix.diagonal,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four]

private theorem walsh_orthogonal : walsh * orthogonalProjector * walsh = 1-constantAxis := by
  rw [orthogonalProjector, mul_sub, sub_mul, mul_one, walsh_squared, walsh_constant]

private noncomputable def sectorChange : Matrix Slot Slot ℝ :=
  (1 : Sector) ⊗ₖ walsh

private theorem sectorChange_symmetric : sectorChangeᴴ = sectorChange := by
  unfold sectorChange
  rw [conjTranspose_kronecker, conjTranspose_one, walsh_symmetric]

private theorem sectorChange_squared : sectorChange * sectorChange = 1 := by
  simp [sectorChange, ← mul_kronecker_mul, walsh_squared]

private theorem sectorChange_combined (u v : Sector) :
    sectorChange * combineSectors u v * sectorChange =
      u ⊗ₖ constantAxis + v ⊗ₖ (1-constantAxis) := by
  rw [combine_kronecker]
  simp only [sectorChange, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one,
    walsh_constant, walsh_orthogonal]

/-- A simultaneous invariant frame is positive semidefinite exactly when
its constant and sum-zero sectors are positive semidefinite. -/
theorem combined_posSemidef (u v : Sector) :
    (combineSectors u v).PosSemidef ↔ u.PosSemidef ∧ v.PosSemidef := by
  constructor
  · intro positive
    have diagonal := positive.conjTranspose_mul_mul_same sectorChange
    rw [sectorChange_symmetric, sectorChange_combined] at diagonal
    constructor
    · convert diagonal.submatrix (fun a : Fin 2 => (a, (0 : Fin 4))) using 1
      ext a b
      norm_num [constantAxis, Matrix.submatrix, Matrix.one_apply]
    · convert diagonal.submatrix (fun a : Fin 2 => (a, (1 : Fin 4))) using 1
      ext a b
      norm_num [constantAxis, Matrix.submatrix, Matrix.one_apply]
  · rintro ⟨positiveU, positiveV⟩
    let embed (i : Fin 4) : Matrix (Fin 2) Slot ℝ :=
      fun a j => if a=j.1 ∧ i=j.2 then 1 else 0
    let blocks (i : Fin 4) : Sector := if i=0 then u else v
    have parts (i : Fin 4) : (blocks i).PosSemidef := by
      by_cases h : i=0 <;> simp [blocks,h,positiveU,positiveV]
    have diagonal := Matrix.posSemidef_sum Finset.univ
      (fun i _ => (parts i).conjTranspose_mul_mul_same (embed i))
    have blocks_eq : (∑ i, (embed i)ᴴ * blocks i * embed i) =
        u ⊗ₖ constantAxis + v ⊗ₖ (1-constantAxis) := by
      ext ⟨a,i⟩ ⟨b,j⟩
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
        Fin.sum_univ_two]
      fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        norm_num [embed, blocks, constantAxis, Fin.sum_univ_four, Matrix.one_apply, Matrix.diagonal]
    rw [blocks_eq] at diagonal
    rw [← sectorChange_combined] at diagonal
    have result := diagonal.conjTranspose_mul_mul_same sectorChange
    rwa [sectorChange_symmetric, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      sectorChange_squared, one_mul, Matrix.mul_assoc, sectorChange_squared, mul_one] at result

abbrev Frame := Matrix Slot Slot ℝ

/-- Keep the computational diagonal and multiply all other entries by the retention. -/
noncomputable def retainMatrix {ι : Type*} [DecidableEq ι]
    (c : ℝ) (frame : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  c • frame + (1-c) • diagonal frame.diag

/-- Square the retained matrix and use the trace as the totalized normalization. -/
noncomputable def nextMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (frame : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  let retained := retainMatrix c frame
  let square := retained * retained
  square.trace⁻¹ • square

noncomputable def retain (c : ℝ) (frame : Frame) : Frame :=
  retainMatrix c frame

noncomputable def retainSector (c : ℝ) (d : Fin 2 → ℝ) (block : Sector) : Sector :=
  c • block + (1-c) • diagonal d

noncomputable def normalization (c : ℝ) (frame : Frame) : ℝ :=
  (retain c frame * retain c frame).trace

noncomputable def nextFrame (c : ℝ) (frame : Frame) : Frame :=
  nextMatrix c frame

private theorem nextFrame_eq (c : ℝ) (frame : Frame) :
    nextFrame c frame = (normalization c frame)⁻¹ • (retain c frame * retain c frame) := rfl

noncomputable def addressProbability (c : ℝ) (frame : Frame) (i j : Slot) : ℝ :=
  (retain c frame i j)^2 / normalization c frame

private theorem retain_diagonal (c : ℝ) (frame : Frame) :
    (retain c frame).diag = frame.diag := by
  funext i
  simp [retain, retainMatrix, Matrix.diag]
  ring

private theorem retain_hermitian (c : ℝ) {frame : Frame} (symmetric : frame.IsHermitian) :
    (retain c frame).IsHermitian := by
  change (retain c frame)ᴴ = retain c frame
  rw [retain, retainMatrix, conjTranspose_add, conjTranspose_smul, conjTranspose_smul, symmetric.eq,
    diagonal_conjTranspose]
  simp

/-- Retention preserves trace exactly because it fixes each diagonal entry. -/
theorem retain_trace (c : ℝ) (frame : Frame) : (retain c frame).trace = frame.trace := by
  rw [Matrix.trace, retain_diagonal, ← Matrix.trace]

/-- The square normalization of a real symmetric frame is positive exactly when retention is nonzero. -/
theorem normalization_positive (c : ℝ) {frame : Frame} (symmetric : frame.IsHermitian) :
    0 < normalization c frame ↔ retain c frame ≠ 0 := by
  let retained := retain c frame
  have selfAdjoint : retainedᴴ = retained := (retain_hermitian c symmetric).eq
  constructor
  · intro positive zero
    simp [normalization, zero] at positive
  · intro nonzero
    change 0 < (retained * retained).trace
    have nonneg := (Matrix.posSemidef_conjTranspose_mul_self retained).trace_nonneg
    have neq : (retainedᴴ * retained).trace ≠ 0 :=
      fun h => nonzero (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h)
    rw [selfAdjoint] at nonneg neq
    exact lt_of_le_of_ne nonneg (Ne.symm neq)

/-- The entrywise rule for retention in any finite frame. -/
theorem retainMatrix_apply {ι : Type*} [DecidableEq ι] (c : ℝ)
    (frame : Matrix ι ι ℝ) (i j : ι) :
    retainMatrix c frame i j = if i = j then frame i i else c * frame i j := by
  by_cases h : i=j
  · subst j
    simp [retainMatrix, Matrix.diag]
    ring
  · simp [retainMatrix, Matrix.diagonal, h]

/-- Retention leaves each diagonal entry fixed and multiplies every other entry by c. -/
theorem retain_entries (c : ℝ) (i j : Slot) (frame : Frame) :
    retain c frame i j = if i=j then frame i i else c*frame i j :=
  retainMatrix_apply c frame i j

private theorem retain_combine (c : ℝ) (u v : Sector) :
    retain c (combineSectors u v) = combineSectors
      (retainSector c (occupation u v) u) (retainSector c (occupation u v) v) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  rw [retain_entries]
  by_cases hab : a=b <;> by_cases hij : i=j <;>
    simp [retainSector, combineSectors, occupation, Matrix.diagonal, hab, hij] <;> ring

private theorem combine_smul (c : ℝ) (u v : Sector) :
    c • combineSectors u v = combineSectors (c • u) (c • v) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : i=j <;> simp [combineSectors,h] <;> ring

/-- Dephase, square and normalize within the constant and orthogonal sectors. -/
theorem normalized_sector_recurrence (c : ℝ) (u v : Sector) :
    let u₁ := retainSector c (occupation u v) u
    let v₁ := retainSector c (occupation u v) v
    let z := (u₁*u₁).trace+3*(v₁*v₁).trace
    normalization c (combineSectors u v) = z ∧
      nextFrame c (combineSectors u v) = combineSectors (z⁻¹ • (u₁*u₁)) (z⁻¹ • (v₁*v₁)) := by
  dsimp only
  simp only [nextFrame_eq,normalization,retain_combine,combine_mul,combine_trace,combine_smul,
    and_self]

/-- The four ordered orbit pairs each have one probability for matching labels
and one for distinct labels. These formulas are probabilities of individual slots. -/
theorem ordered_address_probabilities (c : ℝ) (u v : Sector) (a b : Fin 2) (i j : Fin 4) :
    let u₁ := retainSector c (occupation u v) u
    let v₁ := retainSector c (occupation u v) v
    let z := (u₁*u₁).trace+3*(v₁*v₁).trace
    addressProbability c (combineSectors u v) (a,i) (b,j) =
      (if i=j then ((u₁ a b+3*v₁ a b)/4)^2 else ((u₁ a b-v₁ a b)/4)^2)/z := by
  dsimp only
  rw [addressProbability, (normalized_sector_recurrence c u v).1, retain_combine]
  by_cases h : i=j
  · simp [combineSectors,h]
    ring
  · simp [combineSectors,h]

/-- The normalized beat has unit trace and preserves positivity and invariance whenever the retained frame is nonzero. -/
theorem normalized_beat_density (c : ℝ) (frame : Frame) (symmetry : PermutationInvariant frame)
    (symmetric : frame.IsHermitian) :
    (PermutationInvariant (nextFrame c frame) ∧ (nextFrame c frame).PosSemidef ∧
      (nextFrame c frame).trace = 1) ↔ retain c frame ≠ 0 := by
  constructor
  · rintro ⟨_,_,trace⟩ zero
    simp [nextFrame_eq, normalization, zero] at trace
  · intro nonzero
    have z := (normalization_positive c symmetric).2 nonzero
    have square := Matrix.posSemidef_conjTranspose_mul_self (retain c frame)
    rw [(retain_hermitian c symmetric).eq] at square
    refine ⟨?_, square.smul (inv_nonneg.mpr z.le), ?_⟩
    · rw [← sectors_recover frame symmetry, (normalized_sector_recurrence c _ _).2]
      exact combined_invariant _ _
    · rw [nextFrame_eq, Matrix.trace_smul, smul_eq_mul]
      exact inv_mul_cancel₀ z.ne'

/-- For a real symmetric frame, ordered address probabilities have total one exactly for nonzero retention. -/
theorem address_probabilities_sum (c : ℝ) (frame : Frame) (symmetric : frame.IsHermitian) :
    (∑ i, ∑ j, addressProbability c frame i j) = 1 ↔ retain c frame ≠ 0 := by
  constructor
  · intro total zero
    simp [addressProbability, zero] at total
  · intro nonzero
    have z := (normalization_positive c symmetric).2 nonzero
    have h (i j : Slot) : retain c frame j i = retain c frame i j := by
      simpa using congr_fun (congr_fun (retain_hermitian c symmetric).eq i) j
    have sq : normalization c frame = ∑ i, ∑ j, (retain c frame i j)^2 := by
      simp only [normalization,Matrix.trace,Matrix.diag,Matrix.mul_apply,pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [h i j]
    simp_rw [addressProbability, ← Finset.sum_div]
    rw [← sq, div_self z.ne']

def symmetricMatrix {𝕂 : Type*} (e : 𝕂 × 𝕂 × 𝕂) : Matrix (Fin 2) (Fin 2) 𝕂 :=
  !![e.1,e.2.2; e.2.2,e.2.1]

abbrev Address := Slot × Slot
abbrev AddressClass := Fin 2 × Fin 2 × Bool

def classifyAddress (p : Address) : AddressClass :=
  (p.1.1,p.2.1,decide (p.1.2=p.2.2))

def relabel (p : Equiv.Perm (Fin 4)) (a : Slot) : Slot := (a.1,p a.2)

private theorem permute_pair {i j k l : Fin 4} (same : (i=j) ↔ (k=l)) :
    ∃ p : Equiv.Perm (Fin 4), p i=k ∧ p j=l := by
  by_cases equal : i=j
  · have equal' := same.1 equal
    subst j
    subst l
    exact ⟨Equiv.swap i k, Equiv.swap_apply_left i k,Equiv.swap_apply_left i k⟩
  · have different : k≠l := fun eq => equal (same.2 eq)
    exact transport_distinct_vertices equal different

/-- Ordered addresses share an orbit exactly when their ordered sheet labels
and their vertex match status agree. -/
theorem ordered_address_orbits (input output : Address) :
    classifyAddress input=classifyAddress output ↔
      ∃ p : Equiv.Perm (Fin 4), relabel p input.1=output.1 ∧ relabel p input.2=output.2 := by
  rcases input with ⟨⟨a,i⟩,⟨b,j⟩⟩
  rcases output with ⟨⟨a',k⟩,⟨b',l⟩⟩
  simp only [classifyAddress,Prod.mk.injEq,decide_eq_decide,relabel]
  constructor
  · rintro ⟨rfl,rfl,same⟩
    obtain ⟨σ,σi,σj⟩ := permute_pair same
    exact ⟨σ,⟨rfl,σi⟩,⟨rfl,σj⟩⟩
  · rintro ⟨σ,⟨rfl,σi⟩,⟨rfl,σj⟩⟩
    exact ⟨rfl,rfl,by rw [← σi,← σj]; exact σ.injective.eq_iff.symm⟩

theorem all_eight_address_classes :
    Function.Surjective classifyAddress ∧ Fintype.card AddressClass=8 := by
  refine ⟨?_,by decide⟩
  rintro ⟨a,b,matchFlag⟩
  cases matchFlag
  · exact ⟨((a,0),(b,1)),rfl⟩
  · exact ⟨((a,0),(b,0)),rfl⟩

private noncomputable def blocksAt (x : Fin 5 → ℝ) : Sector × Sector :=
  (symmetricMatrix (x 0,1-(x 0+3*(x 2+x 3)),x 1), symmetricMatrix (x 2,x 3,x 4))

private noncomputable def coordinates (frame : Frame) : Fin 5 → ℝ :=
  let u := constantSector frame
  let v := orthogonalSector frame
  ![u 0 0,u 0 1,v 0 0,v 1 1,v 0 1]

private theorem blocksAt_symmetric (x : Fin 5 → ℝ) :
    (blocksAt x).1.IsHermitian ∧ (blocksAt x).2.IsHermitian := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [blocksAt,symmetricMatrix]

private theorem combine_symmetric {u v : Sector} (uHerm : u.IsHermitian) (vHerm : v.IsHermitian) :
    (combineSectors u v).IsHermitian := by
  ext ⟨a,i⟩ ⟨b,j⟩
  have hu : u b a=u a b := by simpa using congr_fun (congr_fun uHerm.eq a) b
  have hv : v b a=v a b := by simpa using congr_fun (congr_fun vHerm.eq a) b
  simp [combineSectors, hu, hv, eq_comm]

private theorem reconstruct_coordinates (frame : Frame) (symmetric : frame.IsHermitian)
    (invariant : PermutationInvariant frame) (trace : frame.trace=1) :
    combineSectors (blocksAt (coordinates frame)).1 (blocksAt (coordinates frame)).2=frame := by
  let u := constantSector frame
  let v := orthogonalSector frame
  have sym (a b : Slot) : frame a b=frame b a := by
    simpa using congr_fun (congr_fun symmetric.eq b) a
  have uHerm : u.IsHermitian := by
    ext a b
    change u b a=u a b
    unfold u constantSector
    rw [sym (b,0) (a,0), sym (b,0) (a,1)]
    simpa using congrArg (fun x => frame (a,0) (b,0)+3*x)
      (invariant (Equiv.swap 0 1) a b 1 0).symm
  have vHerm : v.IsHermitian := by
    ext a b
    change v b a=v a b
    unfold v orthogonalSector
    rw [sym (b,0) (a,0), sym (b,0) (a,1)]
    simpa using congrArg (fun x => frame (a,0) (b,0)-x)
      (invariant (Equiv.swap 0 1) a b 1 0).symm
  have ut : u 0 0+u 1 1+3*(v 0 0+v 1 1)=1 := by
    rw [← sectors_recover frame invariant, combine_trace] at trace
    simpa [u,v,Matrix.trace,Matrix.diag,Fin.sum_univ_two] using trace
  have u10 : u 1 0=u 0 1 := by simpa using congr_fun (congr_fun uHerm.eq 0) 1
  have v10 : v 1 0=v 0 1 := by simpa using congr_fun (congr_fun vHerm.eq 0) 1
  have h : 1-(u 0 0+3*(v 0 0+v 1 1))=u 1 1 := by linarith
  have sameU : (blocksAt (coordinates frame)).1=u := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blocksAt,coordinates,symmetricMatrix,← h, ← u10,u,v]
  have sameV : (blocksAt (coordinates frame)).2=v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [blocksAt,coordinates,symmetricMatrix,← v10,v]
  rw [sameU,sameV]
  exact sectors_recover frame invariant

/-- The trace-one real symmetric invariant matrices have five independent
affine coordinates. Positivity cuts out the density matrices in this space. -/
noncomputable def traceOneCoordinates :
    (Fin 5 → ℝ) ≃ {frame : Frame // PermutationInvariant frame ∧ frame.IsHermitian ∧ frame.trace=1} where
  toFun x := ⟨combineSectors (blocksAt x).1 (blocksAt x).2, combined_invariant _ _,
    combine_symmetric (blocksAt_symmetric x).1 (blocksAt_symmetric x).2, by
      rw [combine_trace]
      simp [blocksAt,symmetricMatrix,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
      ring⟩
  invFun frame := coordinates frame.1
  left_inv x := by
    have blocks := combined_sector_identifiers (blocksAt x).1 (blocksAt x).2
    change coordinates (combineSectors (blocksAt x).1 (blocksAt x).2)=x
    unfold coordinates
    rw [blocks.1,blocks.2]
    funext i
    fin_cases i <;> simp [blocksAt,symmetricMatrix]
  right_inv frame :=
    Subtype.ext (reconstruct_coordinates frame.1 frame.2.2.1 frame.2.1 frame.2.2.2)

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant
