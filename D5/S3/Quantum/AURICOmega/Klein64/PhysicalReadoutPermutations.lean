/- GID: D5/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64/PhysicalReadoutPermutations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact permutations of ordered cells in a physical squared-modulus readout. -/

import D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations

section Combinatorics
variable {ι : Type*}

/-- A label permutation controls both endpoints, with a free choice of
orientation on each unordered non-diagonal edge. -/
def Compatible (π : Equiv.Perm (ι × ι)) (σ : Equiv.Perm ι) : Prop :=
  ∀ i j, π (i,j) = (σ i,σ j) ∨ π (i,j) = (σ j,σ i)

private theorem fixed_diagonal (π : Equiv.Perm (ι × ι)) (σ : Equiv.Perm ι)
    (compatible : Compatible π σ) (i : ι) : π (i,i) = (σ i,σ i) :=
  (compatible i i).elim id id

private theorem label_cube (π : Equiv.Perm (ι × ι)) (σ : Equiv.Perm ι)
    (compatible : Compatible π σ) (cube : π ^ 3 = 1) : σ ^ 3 = 1 := by
  ext i
  have h := DFunLike.congr_fun (f := (π^3 : Equiv.Perm (ι×ι))) (g := 1) cube (i,i)
  have ha : π (π (π (i,i))) = (i,i) := by
    simpa [pow_succ, Equiv.Perm.mul_apply] using h
  simp only [fixed_diagonal π σ compatible] at ha
  simpa [pow_succ, Equiv.Perm.mul_apply] using congrArg Prod.fst ha

/-- Under an order-dividing-three address action, an ordered cell is
fixed exactly when both its basis labels are fixed. -/
private theorem fixed_cell_iff (π : Equiv.Perm (ι × ι)) (σ : Equiv.Perm ι)
    (compatible : Compatible π σ) (cube : π ^ 3 = 1) (i j : ι) :
    π (i,j) = (i,j) ↔ σ i = i ∧ σ j = j := by
  have π3 (k : ι × ι) : π (π (π k)) = k := by
    have h := DFunLike.congr_fun (f := (π^3 : Equiv.Perm (ι×ι))) (g := 1) cube k
    simpa [pow_succ, Equiv.Perm.mul_apply] using h
  have σ3 (k : ι) : σ (σ (σ k)) = k := by
    have h := DFunLike.congr_fun (label_cube π σ compatible cube) k
    simpa [pow_succ, Equiv.Perm.mul_apply] using h
  constructor
  · intro fixed
    rcases compatible i j with normal | reversed
    · rw [fixed] at normal
      exact ⟨(congrArg Prod.fst normal).symm,(congrArg Prod.snd normal).symm⟩
    · rw [fixed] at reversed
      have hi : σ i = j := (congrArg Prod.snd reversed).symm
      have hj : σ j = i := (congrArg Prod.fst reversed).symm
      have ij := σ3 i
      rw [hi,hj,hi] at ij
      exact ⟨hi.trans ij, hj.trans ij.symm⟩
  · rintro ⟨hi,hj⟩
    rcases compatible i j with normal | reversed
    · simpa only [hi,hj] using normal
    have flip : π (i,j) = (j,i) := by simpa only [hi,hj] using reversed
    have back : π (j,i) = (i,j) := by
      rcases compatible j i with normal | reversed
      · have same : π (j,i) = (j,i) := by simpa only [hi,hj] using normal
        exact same.trans (π.injective (flip.trans same.symm)).symm
      · simpa only [hi,hj] using reversed
    have h := π3 (i,j)
    rw [flip,back,flip] at h
    exact flip.trans h

/-- Consequently the number of fixed ordered cells is the square of the
number of fixed labels. -/
theorem fixed_cell_count [Fintype ι] [DecidableEq ι]
    (π : Equiv.Perm (ι × ι)) (σ : Equiv.Perm ι)
    (compatible : Compatible π σ) (cube : π ^ 3 = 1) :
    Fintype.card {c : ι × ι // π c = c} = (Fintype.card {i : ι // σ i = i})^2 := by
  let fixedPairs : {c : ι × ι // π c = c} ≃ ({i : ι // σ i = i} × {i : ι // σ i = i}) :=
    { toFun := fun c => (⟨c.1.1,((fixed_cell_iff π σ compatible cube _ _).mp c.2).1⟩,
        ⟨c.1.2,((fixed_cell_iff π σ compatible cube _ _).mp c.2).2⟩)
      invFun := fun c => ⟨(c.1.1,c.2.1),(fixed_cell_iff π σ compatible cube _ _).mpr ⟨c.1.2,c.2.2⟩⟩
      left_inv := fun c => by rcases c with ⟨⟨i,j⟩,h⟩; rfl
      right_inv := fun c => by rcases c with ⟨⟨i,hi⟩,j,hj⟩; rfl }
  rw [Fintype.card_congr fixedPairs, Fintype.card_prod, pow_two]

/-- On eight basis labels, an order-dividing-three compatible cell
permutation fixes four, twenty-five, or sixty-four ordered slots. -/
private theorem eight_labels_fixed_slot_count
    (π : Equiv.Perm (Fin 8 × Fin 8)) (σ : Equiv.Perm (Fin 8))
    (compatible : Compatible π σ) (cube : π ^ 3 = 1) :
    let f := Fintype.card {c : Fin 8 × Fin 8 // π c = c}
    f = 4 ∨ f = 25 ∨ f = 64 := by
  dsimp
  rw [fixed_cell_count π σ compatible cube]
  have sigmaCube := label_cube π σ compatible cube
  have divides : 3 ∣ σ.cycleType.sum := Multiset.dvd_sum fun n hn => by
    have h := (Equiv.Perm.dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one sigmaCube)
    have eq := (Nat.dvd_prime Nat.prime_three).mp h
    have lower := Equiv.Perm.two_le_of_mem_cycleType hn
    obtain rfl := eq.resolve_left (by omega)
    exact dvd_refl 3
  have limit : σ.cycleType.sum ≤ 8 := by simpa using σ.sum_cycleType_le
  have fixed : Fintype.card {i : Fin 8 // σ i = i} = 8-σ.cycleType.sum := by
    change Fintype.card (Function.fixedPoints σ) = 8-σ.cycleType.sum
    simpa only [Fintype.card_fin] using σ.card_fixedPoints
  obtain ⟨n,sum⟩ := divides
  have cases : n=0 ∨ n=1 ∨ n=2 := by omega
  rw [fixed,sum]
  rcases cases with rfl | rfl | rfl <;> norm_num


end Combinatorics

open _root_.Matrix
open scoped ComplexOrder Norms.Frobenius ComplexConjugate
open D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout.Optimum
  (Density physicalReadout norm_diagonal_sum tracePair)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem density_purity_pos (Y : Matrix ι ι ℂ) (density : Density Y) :
    0 < (Y*Y).trace.re := by
  have nonzero : Y ≠ 0 := by intro h; simpa [h] using density.2
  change 0 < tracePair Y Y
  rw [norm_diagonal_sum Y density.1.isHermitian]
  exact sq_pos_of_pos (norm_pos_iff.mpr nonzero)

/-- The square trace of a density is strictly positive. -/
theorem density_purity_positive (Y : Matrix ι ι ℂ) (density : Density Y) :
    0 < (Y*Y).trace.re := density_purity_pos Y density

private theorem mass_ne_zero (Y : Matrix ι ι ℂ) (density : Density Y) (i j : ι) :
    physicalReadout Y i j ≠ 0 ↔ Y i j ≠ 0 := by
  unfold physicalReadout
  rw [div_ne_zero_iff, pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0), norm_ne_zero_iff]
  simp [ne_of_gt (density_purity_pos Y density)]

private theorem column_zero (Y : Matrix ι ι ℂ) (pos : Y.PosSemidef) (i : ι)
    (zero : Y i i = 0) (j : ι) : Y j i = 0 := by
  let v : ι → ℂ := Pi.single i 1
  have hv : star v = v := by
    ext k
    by_cases h : k=i <;> simp [v, h]
  have quad : star v ⬝ᵥ Y *ᵥ v = 0 := by
    rw [hv]
    simpa only [v, mulVec_single_one, single_dotProduct, one_mul, col_apply] using zero
  have h := congrFun (pos.dotProduct_mulVec_zero_iff.mp quad) j
  simpa only [v,mulVec_single_one,col_apply,Pi.zero_apply] using h

omit [DecidableEq ι] in
private theorem symmetric_mass (Y : Matrix ι ι ℂ) (pos : Y.PosSemidef) (i j : ι) :
    physicalReadout Y i j = physicalReadout Y j i := by
  unfold physicalReadout
  have h := pos.isHermitian.apply i j
  change star (Y j i) = Y i j at h
  rw [← h]
  simp

/-- Hermitian symmetry makes the normalized readout invariant under reversing a cell. -/
theorem readout_eq_reversed (Y : Matrix ι ι ℂ) (pos : Y.PosSemidef) (i j : ι) :
    physicalReadout Y i j = physicalReadout Y j i := symmetric_mass Y pos i j

private theorem nonzero_mass_endpoints (Y : Matrix ι ι ℂ) (density : Density Y) (i j : ι)
    (positive : physicalReadout Y i j ≠ 0) :
    physicalReadout Y i i ≠ 0 ∧ physicalReadout Y j j ≠ 0 := by
  constructor
  · intro zero
    have diag : Y i i = 0 := by
      by_contra ne
      exact (mass_ne_zero Y density i i).mpr ne zero
    have cross := column_zero Y density.1 i diag j
    have impossible : physicalReadout Y j i ≠ 0 := by rwa [← symmetric_mass Y density.1 i j]
    exact (mass_ne_zero Y density j i).mp impossible cross
  · intro zero
    have diag : Y j j = 0 := by
      by_contra ne
      exact (mass_ne_zero Y density j j).mpr ne zero
    exact (mass_ne_zero Y density i j).mp positive (column_zero Y density.1 j diag i)

/-- The uniform pure probe on a nonempty label set has constant entries
on its Cartesian square. -/
theorem uniform_probe_entries (S : Finset ι) (nonempty : S.Nonempty) :
    ∃ Y : Matrix ι ι ℂ, Density Y ∧
      ∀ i j, Y i j = if i ∈ S ∧ j ∈ S then ((1/(S.card:ℝ):ℝ):ℂ) else 0 := by
  let v (i : ι) : ℂ := if i ∈ S then 1 else 0
  let Y := (1/(S.card:ℝ)) • vecMulVec v (star v)
  have cardPos : 0 < (S.card:ℝ) := by exact_mod_cast nonempty.card_pos
  have hY : Y.PosSemidef := (posSemidef_vecMulVec_self_star v).smul (by positivity)
  have params (i j : ι) : Y i j = if i ∈ S ∧ j ∈ S then ((1/(S.card:ℝ):ℝ):ℂ) else 0 := by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
      simp [Y,v,vecMulVec_apply,hi,hj]
  have trace : Y.trace = 1 := by
    unfold Matrix.trace
    simp only [diag_apply,params,and_self]
    rw [← Finset.sum_filter]
    have nonzeroCard : (S.card : ℂ) ≠ 0 := by exact_mod_cast nonempty.card_pos.ne'
    simp [mul_inv_cancel₀ nonzeroCard]
  exact ⟨Y,⟨hY,trace⟩,params⟩

/-- Every nonempty label set gives a positive trace-one rank-one probe,
with exactly its Cartesian square as the support of the physical readout. -/
private theorem probe (S : Finset ι) (nonempty : S.Nonempty) :
    ∃ Y : Matrix ι ι ℂ, Density Y ∧
      ∀ i j, physicalReadout Y i j ≠ 0 ↔ i ∈ S ∧ j ∈ S := by
  obtain ⟨Y, density, params⟩ := uniform_probe_entries S nonempty
  refine ⟨Y, density, fun i j => ?_⟩
  rw [mass_ne_zero Y density,params]
  by_cases incl : i ∈ S ∧ j ∈ S <;> simp [incl,nonempty.ne_empty]


/-- The device can produce a physical output with the prescribed reading
on every input density. -/
def Realizable (π : Equiv.Perm (ι × ι)) : Prop :=
  ∀ Y : Matrix ι ι ℂ, Density Y → ∃ Z : Matrix ι ι ℂ, Density Z ∧
    ∀ a b, physicalReadout Z (π (a,b)).1 (π (a,b)).2 = physicalReadout Y a b

private theorem image_probe (π : Equiv.Perm (ι × ι)) (h : Realizable π)
    (S : Finset ι) (nonempty : S.Nonempty) :
    ∃ Z : Matrix ι ι ℂ, Density Z ∧ ∀ c : ι × ι,
      physicalReadout Z c.1 c.2 ≠ 0 ↔ (π.symm c).1 ∈ S ∧ (π.symm c).2 ∈ S := by
  obtain ⟨Y,ρ,reading⟩ := probe S nonempty
  obtain ⟨Z,σ,permutation⟩ := h Y ρ
  refine ⟨Z,σ,fun c => ?_⟩
  have hc := permutation (π.symm c).1 (π.symm c).2
  simp only [Prod.mk.eta, Equiv.apply_symm_apply] at hc
  rw [hc]
  exact reading _ _

private theorem image_diagonal (π : Equiv.Perm (ι × ι)) (h : Realizable π) (i : ι) :
    ∃ j, π (i,i) = (j,j) := by
  obtain ⟨Z,density,readings⟩ := image_probe π h {i} (Finset.singleton_nonempty i)
  let a := (π (i,i)).1
  let b := (π (i,i)).2
  have nz : physicalReadout Z a b ≠ 0 := by
    apply (readings (π (i,i))).mpr
    simp
  have nza := (nonzero_mass_endpoints Z density a b nz).1
  have mem := (readings (a,a)).mp nza
  have pre : π.symm (a,a) = (i,i) :=
    Prod.ext (Finset.mem_singleton.mp mem.1) (Finset.mem_singleton.mp mem.2)
  exact ⟨a, (π.symm_apply_eq.mp pre).symm⟩

/-- Exactly the basis permutations with independent edge orientation
choices are realizable by producing a density for every input. -/
theorem realizable_iff (π : Equiv.Perm (ι × ι)) :
    Realizable π ↔ ∃ σ : Equiv.Perm ι, Compatible π σ := by
  constructor
  · intro h
    choose f df using image_diagonal π h
    have inj : Function.Injective f := by
      intro i j equal
      have pair : (f i,f i) = (f j,f j) := by rw [equal]
      rw [← df i,← df j] at pair
      exact congrArg Prod.fst (π.injective pair)
    let σ : Equiv.Perm ι := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
    have diag (i : ι) : π (i,i) = (σ i,σ i) := df i
    refine ⟨σ,fun i j => ?_⟩
    by_cases ij : i=j
    · subst j
      exact Or.inl (diag i)
    obtain ⟨Z,density,readings⟩ := image_probe π h {i,j} (by simp)
    let a := (π (i,j)).1
    let b := (π (i,j)).2
    have energy : physicalReadout Z a b ≠ 0 := by
      apply (readings (π (i,j))).mpr
      simp
    have distinct : a ≠ b := by
      intro equal
      have eq : π (i,j) = (a,a) := Prod.ext rfl equal.symm
      have eq' : π (i,j) = π (σ.symm a,σ.symm a) := by
        rw [diag,Equiv.apply_symm_apply,eq]
      have same := π.injective eq'
      exact ij ((congrArg Prod.fst same).trans (congrArg Prod.snd same).symm)
    have endpoint (k : ι) (nz : physicalReadout Z k k ≠ 0) : k=σ i ∨ k=σ j := by
      have square : π.symm (k,k) = (σ.symm k,σ.symm k) := by
        apply π.injective
        rw [Equiv.apply_symm_apply,diag,Equiv.apply_symm_apply]
      have sup := (readings (k,k)).mp nz
      rw [square] at sup
      have classify : σ.symm k=i ∨ σ.symm k=j := by simpa using sup.1
      exact classify.imp (fun eq => σ.symm_apply_eq.mp eq) (fun eq => σ.symm_apply_eq.mp eq)
    obtain ⟨ha,hb⟩ := nonzero_mass_endpoints Z density a b energy
    rcases endpoint a ha with h₁ | h₁ <;> rcases endpoint b hb with h₂ | h₂
    · exact (distinct (h₁.trans h₂.symm)).elim
    · exact Or.inl (Prod.ext h₁ h₂)
    · exact Or.inr (Prod.ext h₁ h₂)
    · exact (distinct (h₁.trans h₂.symm)).elim
  · rintro ⟨σ,placement⟩ Y density
    let Z := Y.submatrix σ.symm σ.symm
    have traceEq (M : Matrix ι ι ℂ) : (M.submatrix σ.symm σ.symm).trace = M.trace :=
      σ.symm.sum_comp (fun i => M i i)
    refine ⟨Z,⟨density.1.submatrix _,(traceEq Y).trans density.2⟩,fun a b => ?_⟩
    rcases placement a b with placed | placed
    · rw [placed]
      simp [physicalReadout,Z,traceEq]
    · rw [placed, symmetric_mass Z (density.1.submatrix _) (σ b) (σ a)]
      simp [physicalReadout,Z,traceEq]

/-- On eight basis labels, a realizable ordered-cell permutation whose
cube is the identity has four, twenty-five, or sixty-four fixed slots. -/
theorem realizable_order_three_fixed_slots
    (π : Equiv.Perm (Fin 8 × Fin 8)) (realizable : Realizable π) (cube : π ^ 3 = 1) :
    let f := Fintype.card {c : Fin 8 × Fin 8 // π c = c}
    f = 4 ∨ f = 25 ∨ f = 64 := by
  obtain ⟨σ,hσ⟩ := (realizable_iff π).mp realizable
  exact eight_labels_fixed_slot_count π σ hσ cube

end D5.S3.Quantum.AURICOmega.Klein64.PhysicalReadoutPermutations
