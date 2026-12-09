/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitFiniteDisk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The full parity-dependent readout disk for a rebit control with a finite spectator. -/

import D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
import D5.S3.Quantum.Foundation.RectangularSkewPurity
import D5.S3.Quantum.Foundation.FlatRealCompositionGram

set_option autoImplicit false

open Matrix
open scoped BigOperators
open D5.S3.Quantum.Foundation.FlatRealCompositionGram (productVector)
open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (nextMatrix)
open D5.S3.Quantum.Foundation.RectangularSkewPurity (Flat2 UnitFlat2 normalized_flat2_purity_sharp)

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitOutputDisk
  (Frame SectorRadiusClassification actual_cross_energy_endpoints)

private def sector {ι : Type*} (A : Frame ι) (b : Fin 2) : Matrix ι ι ℝ :=
  A.submatrix (fun i => (b, i)) (fun i => (b, i))

section
variable {m n : Type*} [Fintype m] [Fintype n]
local notation "Pair" => (m × n)
local notation "Control" => (Frame Pair)
local notation "State" => (Matrix Pair Pair ℝ)

/-- Unit-normalized full real product statistics on two finite factors. -/
def UnitFlat (B : State) : Prop :=
  ∀ (u : m → ℝ) (v : n → ℝ), let w := productVector u v
    w ⬝ᵥ (B *ᵥ w) = (u ⬝ᵥ u) * (v ⬝ᵥ v)

/-- The same unit-normalized statistics with a further real two-level site. -/
def FlatControl (A : Control) : Prop :=
  ∀ (q : Fin 2 → ℝ) (u : m → ℝ) (v : n → ℝ),
    let w := productVector q (productVector u v)
    w ⬝ᵥ (A *ᵥ w) = (q ⬝ᵥ q) * ((u ⬝ᵥ u) * (v ⬝ᵥ v))

private theorem quadratic_by_sectors {ι : Type*} [Fintype ι]
    (A : Frame ι) (w : Fin 2 × ι → ℝ) :
    w ⬝ᵥ (A *ᵥ w) = ∑ i, ∑ j,
      (fun a => w (i, a)) ⬝ᵥ
        ((A.submatrix (fun a => (i, a)) (fun b => (j, b))) *ᵥ fun b => w (j, b)) := by
  simp only [dotProduct, mulVec, Matrix.submatrix_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]

private theorem conditional_flat (A : Control) (hA : FlatControl A) (b : Fin 2) :
    UnitFlat (sector A b) := by
  intro u v
  have h := hA (Pi.single b 1) u v
  dsimp only at h
  rw [quadratic_by_sectors, Fin.sum_univ_two] at h
  fin_cases b <;>
    simpa [Fin.sum_univ_two, productVector, sector, dotProduct, mulVec, Pi.single_apply]
      using h

variable [DecidableEq m] [DecidableEq n]

private theorem flat_diagonal (A : Control) (hA : FlatControl A) (i : Fin 2 × Pair) :
    A i i = 1 := by
  obtain ⟨b, a, c⟩ := i
  let u : m → ℝ := Pi.single a (1 : ℝ)
  let v : n → ℝ := Pi.single c (1 : ℝ)
  have hp : productVector u v = Pi.single (a, c) 1 := by
    ext ⟨a', c'⟩
    by_cases h₁ : a = a' <;> by_cases h₂ : c = c' <;>
      simp [u, v, productVector, Prod.mk.injEq, h₁, h₂]
  have h := conditional_flat A hA b u v
  rw [hp] at h
  simpa [u, v, sector, Matrix.mulVec_single_one, Matrix.col_apply] using h

private theorem productVector_norm {a b : Type*} [Fintype a] [Fintype b]
    (q : a → ℝ) (w : b → ℝ) :
    productVector q w ⬝ᵥ productVector q w = (q ⬝ᵥ q) * (w ⬝ᵥ w) := by
  simp only [dotProduct, productVector, Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

private theorem one_product_flat : UnitFlat (1 : State) := by
  intro u v
  simpa only [Matrix.one_mulVec] using productVector_norm u v

private def controlEndpoint (B : State) : Control := fun i j =>
    if i.1 = j.1 then (if i.1 = 0 then B else 1) i.2 j.2 else 0

private theorem endpoint_quadratic (B : State) (w : Fin 2 × Pair → ℝ) :
    w ⬝ᵥ (controlEndpoint B *ᵥ w) =
      (fun a => w (0,a)) ⬝ᵥ (B *ᵥ fun a => w (0,a)) +
      (fun a => w (1,a)) ⬝ᵥ (fun a => w (1,a)) := by
  rw [quadratic_by_sectors]
  have hB : (Matrix.of fun i j => B i j) = B := rfl
  have h0 : (Matrix.of fun _ _ : Pair => (0 : ℝ)) = 0 := rfl
  have h1 : (Matrix.of fun i j => (1 : State) i j) = (1 : State) := rfl
  simp only [Fin.sum_univ_two, controlEndpoint, Matrix.submatrix, Fin.reduceEq, ite_true, ite_false,
    hB, h0, h1, Matrix.zero_mulVec, Matrix.one_mulVec, dotProduct_zero, add_zero, zero_add]

private theorem endpoint_pos (B : State) (hB : B.PosSemidef) :
    (controlEndpoint B).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.IsHermitian.ext fun i j => ?_, fun x => ?_⟩
  · obtain ⟨b, x⟩ := i
    obtain ⟨c, y⟩ := j
    have hxy : B x y = B y x := by simpa using hB.isHermitian.apply y x
    fin_cases b <;> fin_cases c <;>
      simp [controlEndpoint, Matrix.one_apply, eq_comm, hxy]
  · rw [star_trivial, endpoint_quadratic]
    refine add_nonneg ?_ ?_
    · simpa only [star_trivial] using hB.dotProduct_mulVec_nonneg (fun a => x (0,a))
    · exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

private theorem endpoint_flat (B : State) (hB : UnitFlat B) : FlatControl (controlEndpoint B) := by
  intro q u v
  dsimp only
  rw [endpoint_quadratic]
  let w := productVector u v
  change (q 0 • w) ⬝ᵥ (B *ᵥ (q 0 • w)) + (q 1 • w) ⬝ᵥ (q 1 • w) = _
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h₁ := one_product_flat u v
  dsimp only at h₁
  rw [Matrix.one_mulVec] at h₁
  change w ⬝ᵥ w = _ at h₁
  have h₀ := hB u v
  change w ⬝ᵥ (B *ᵥ w) = _ at h₀
  rw [h₀, h₁]
  simp only [dotProduct, Fin.sum_univ_two]
  ring


end

variable {ι : Type*} [Fintype ι]

private abbrev index (ι : Type*) : Fin 2 × ι ≃ ι ⊕ ι :=
  (Equiv.prodCongr finTwoEquiv (Equiv.refl ι)).trans (Equiv.boolProdEquivSum ι)

private theorem reindex_quadratic {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) (w : α → ℝ) :
    w ⬝ᵥ (M.submatrix e e *ᵥ w) =
      (w ∘ e.symm) ⬝ᵥ (M *ᵥ (w ∘ e.symm)) := by
  rw [Matrix.submatrix_mulVec_equiv]
  exact (comp_equiv_symm_dotProduct w (M *ᵥ (w ∘ e.symm)) e).symm

omit [Fintype ι] in
private theorem reindex_product (q : Fin 2 → ℝ) (v : ι → ℝ) :
    productVector q v ∘ (index ι).symm = Sum.elim (q 0 • v) (q 1 • v) := by
  funext x
  cases x <;> rfl

private theorem reindex_flat_iff (C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    UnitFlat (C.submatrix (index ι) (index ι)) ↔ Flat2 C := by
  have hnorm (q : Fin 2 → ℝ) : q ⬝ᵥ q = q 0 ^ 2 + q 1 ^ 2 := by
    simp [dotProduct, Fin.sum_univ_two, pow_two]
  constructor
  · intro h a b v
    let q : Fin 2 → ℝ := ![a,b]
    have hv := h q v
    dsimp only at hv
    rw [reindex_quadratic, reindex_product, hnorm] at hv
    exact hv
  · intro h q v
    dsimp only
    rw [reindex_quadratic, reindex_product, hnorm]
    exact h (q 0) (q 1) v

private theorem reindex_purity {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (M : Matrix β β ℝ) :
    (M.submatrix e e * M.submatrix e e).trace = (M * M).trace := by
  rw [Matrix.submatrix_mul_equiv M M e e e]
  exact e.sum_comp fun j => (M*M) j j

private theorem normalized_square_scaling [Nonempty ι]
    (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    Flat2 ((2 * (Fintype.card ι : ℝ)) • B) ↔ UnitFlat2 B := by
  have hd : (2 * (Fintype.card ι : ℝ)) ≠ 0 := by positivity
  unfold Flat2 UnitFlat2
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  constructor <;> intro h a b v
  · exact (eq_inv_mul_iff_mul_eq₀ hd).mpr (h a b v)
  · rw [h a b v, ← mul_assoc, mul_inv_cancel₀ hd, one_mul]

private theorem trace_scale (d : ℝ) (B : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    ((d • B) * (d • B)).trace = d^2 * (B*B).trace := by
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, pow_two]

private theorem raw_flat_sharp [DecidableEq ι] [Nonempty ι] :
    IsGreatest
      {z : ℝ | ∃ C : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ,
        C.PosSemidef ∧ Flat2 C ∧ (C*C).trace = z}
      (2 * (Fintype.card ι : ℝ) + 2 * ((Fintype.card ι : ℝ) - (Fintype.card ι % 2 : ℕ))) := by
  let n : ℝ := Fintype.card ι
  let d : ℝ := 2 * n
  let m : ℝ := (Fintype.card ι % 2 : ℕ)
  have hn : 0 < n := by positivity
  have hd : 0 < d := by positivity
  have hform : d^2 * (n⁻¹ - m/(2*n^2)) = 2*n+2*(n-m) := by
    dsimp only [d]
    field_simp
    ring
  change IsGreatest _ (2*n+2*(n-m))
  rw [← hform]
  constructor
  · obtain ⟨B, hb, hf, ht⟩ := (normalized_flat2_purity_sharp (ι := ι)).1
    refine ⟨d • B, hb.smul hd.le, (normalized_square_scaling B).mpr hf, ?_⟩
    rw [trace_scale, ht]
  · rintro z ⟨C,hp,hf,rfl⟩
    let B := d⁻¹ • C
    have hB : d • B = C := by
      dsimp only [B]
      rw [smul_smul, mul_inv_cancel₀ hd.ne', one_smul]
    have h := (normalized_flat2_purity_sharp (ι := ι)).2
      ⟨B, hp.smul (inv_nonneg.mpr hd.le), (normalized_square_scaling B).mp (hB.symm ▸ hf), rfl⟩
    rw [← hB, trace_scale]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg d)

private theorem sharp_product [DecidableEq ι] [Nonempty ι] :
    IsGreatest {u : ℝ | ∃ B : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ,
      B.PosSemidef ∧ UnitFlat B ∧ (B*B).trace = u}
      (2*(Fintype.card ι : ℝ)+2*((Fintype.card ι : ℝ)-(Fintype.card ι % 2 : ℕ))) := by
  constructor
  · obtain ⟨C,hp,hf,hu⟩ := (raw_flat_sharp (ι := ι)).1
    refine ⟨C.submatrix (index ι) (index ι), hp.submatrix _,
      (reindex_flat_iff C).mpr hf, ?_⟩
    rw [reindex_purity, hu]
  · rintro u ⟨B,hp,hf,rfl⟩
    let C := B.submatrix (index ι).symm (index ι).symm
    have hc : C.submatrix (index ι) (index ι) = B := by
      ext i j
      change B ((index ι).symm (index ι i)) ((index ι).symm (index ι j)) = B i j
      simp only [Equiv.symm_apply_apply]
    have hf' : Flat2 C := (reindex_flat_iff C).mp (hc ▸ hf)
    refine (raw_flat_sharp (ι := ι)).2 ⟨C,hp.submatrix _,hf',?_⟩
    exact reindex_purity (index ι).symm B

section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Nonempty m] [Nonempty n]

private abbrev Pair := m × n
private abbrev Control := Frame (m × n)
private abbrev State := Matrix (m × n) (m × n) ℝ

private noncomputable def verticalReadout (c : ℝ) (A : Control (m := m) (n := n)) : ℝ :=
  (∑ i, nextMatrix c A (0,i) (0,i)) - ∑ i, nextMatrix c A (1,i) (1,i)

omit [Nonempty m] [Nonempty n] in
private theorem sectorTrace_ge_card
    (A : Control (m := m) (n := n)) (hA : A.PosSemidef) (hflat : FlatControl A)
    (b : Fin 2) : (Fintype.card (m × n) : ℝ) ≤ (sector A b * sector A b).trace := by
  let B := sector A b
  have hB : B.PosSemidef := hA.submatrix _
  have hs (i j : m × n) : B i j = B j i := by
    simpa only [star_trivial] using hB.isHermitian.apply j i
  have hd : ∀ i : m × n, B i i = 1 := fun i => flat_diagonal A hflat (b,i)
  calc
    (Fintype.card (m × n) : ℝ) = ∑ i : m × n, B i i ^ 2 := by simp [hd]
    _ ≤ ∑ i : m × n, ∑ j : m × n, B i j ^ 2 := by
      exact Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg (B i j)) (Finset.mem_univ i)
    _ = (B * B).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => by rw [hs j i, pow_two]

private theorem control_bound_of_sector_cap {U : ℝ} (c : ℝ)
    (A : Control (m := m) (n := n)) (hA : A.PosSemidef) (hflat : FlatControl A)
    (hcap : ∀ b : Fin 2, (sector A b * sector A b).trace ≤ U) :
    let N : ℝ := Fintype.card (m × n)
    |verticalReadout c A| ≤ c ^ 2 * (U-N) / (2*N + c ^ 2*(U-N)) := by
  let N : ℝ := Fintype.card (m × n)
  let K := U - N
  let p := (sector A 0 * sector A 0).trace - N
  let q := (sector A 1 * sector A 1).trace - N
  let cross := ∑ i : m × n, ∑ j : m × n, A (0,i) (1,j) ^ 2
  let T := N+N + c ^ 2*(2*cross)
  have hN : 0 < N := by dsimp [N]; positivity
  have hp : 0 ≤ p := sub_nonneg.mpr (sectorTrace_ge_card A hA hflat 0)
  have hq : 0 ≤ q := sub_nonneg.mpr (sectorTrace_ge_card A hA hflat 1)
  have hpK : p ≤ K := sub_le_sub_right (hcap 0) N
  have hqK : q ≤ K := sub_le_sub_right (hcap 1) N
  have hK : 0 ≤ K := hp.trans hpK
  have hcross : 0 ≤ cross := by dsimp [cross]; positivity
  have hdiag (b : Fin 2) : (∑ i : m × n, A (b,i) (b,i) ^ 2) = N := by
    simp [flat_diagonal A hflat, N]
  have hsymm : A.IsSymm := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial]
      using congrFun (congrFun hA.isHermitian.eq i) j
  have hclass : SectorRadiusClassification c N N p q cross K (verticalReadout c A) := by
    simpa only [hdiag, p, q, cross, K, sector, verticalReadout] using
      (actual_cross_energy_endpoints c hsymm U).2.2.2.2.2
  unfold SectorRadiusClassification at hclass
  dsimp only at hclass
  obtain ⟨_, _, _, _, _, _, _, hbalanced⟩ := hclass hK
  have hT : 0 < T := by dsimp only [T]; positivity
  have htotal : 0 < T + c ^ 2 * (p+q) := by positivity
  have hden : 0 < 2*N + c ^ 2*K := by positivity
  have hs : |p-q| ≤ K := abs_le.mpr ⟨by linarith only [hp,hqK], by linarith only [hq,hpK]⟩
  have hs' : |p-q| ≤ p+q := abs_le.mpr ⟨by linarith only [hp], by linarith only [hq]⟩
  have hgap : 0 ≤ T * (K - |p-q|) + c ^ 2 * K * (p+q - |p-q|) :=
    add_nonneg (mul_nonneg hT.le (sub_nonneg.mpr hs))
      (mul_nonneg (mul_nonneg (sq_nonneg c) hK) (sub_nonneg.mpr hs'))
  exact (((hbalanced rfl).2.1 htotal).2 hden).1.mpr (mul_nonneg (sq_nonneg c)
    (add_nonneg hgap (by positivity)))


private def mixedSector (B : State (m := m) (n := n)) (t : ℝ) :
    State (m := m) (n := n) := (1-t) • (1 : State) + t • B

omit [Fintype m] [Fintype n] [Nonempty m] [Nonempty n] in
private theorem mixedSector_pos (B : State (m := m) (n := n)) (hB : B.PosSemidef)
    (t : ℝ) (ht : 0 ≤ t) (h₁ : t ≤ 1) : (mixedSector B t).PosSemidef := by
  exact (((Matrix.PosSemidef.one : (1 : State (m := m) (n := n)).PosSemidef).smul
    (sub_nonneg.mpr h₁)).add (hB.smul ht))

omit [Nonempty m] [Nonempty n] in
private theorem mixedSector_flat (B : State (m := m) (n := n)) (hB : UnitFlat B)
    (t : ℝ) : UnitFlat (mixedSector B t) := by
  intro u v
  dsimp only [mixedSector]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul, productVector_norm]
  have h := hB u v
  dsimp only at h
  rw [h]
  ring

omit [Nonempty m] [Nonempty n] in
private theorem trace_of_unit_flat (B : State (m := m) (n := n)) (hB : UnitFlat B) :
    B.trace = (Fintype.card (m × n) : ℝ) := by
  have h (i : m × n) : B i i = 1 :=
    flat_diagonal (controlEndpoint B) (endpoint_flat B hB) (0,i)
  simp [Matrix.trace, Matrix.diag_apply, h]

omit [Nonempty m] [Nonempty n] in
private theorem mixedSector_trace_sq (B : State (m := m) (n := n)) (hB : UnitFlat B)
    (t : ℝ) :
    let N : ℝ := Fintype.card (m × n)
    (mixedSector B t * mixedSector B t).trace = N + t ^ 2 * ((B * B).trace - N) := by
  dsimp only [mixedSector]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
    trace_of_unit_flat B hB]
  ring

omit [Nonempty m] [Nonempty n] in
private theorem vertical_readout_mixed_endpoint
    (B : State (m := m) (n := n)) (hB : B.PosSemidef) (hflat : UnitFlat B)
    (c t : ℝ) (ht : 0 ≤ t) (h₁ : t ≤ 1) :
    let N : ℝ := Fintype.card (m × n)
    verticalReadout c (controlEndpoint (mixedSector B t)) =
      (c^2 * t^2 * ((B * B).trace - N)) /
        (2*N + c^2 * t^2 * ((B * B).trace - N)) := by
  let N : ℝ := Fintype.card (m × n)
  let K := (B * B).trace - N
  let M := mixedSector B t
  let A := controlEndpoint M
  have hA : A.PosSemidef := endpoint_pos M (mixedSector_pos B hB t ht h₁)
  have hflatA : FlatControl A := endpoint_flat M (mixedSector_flat B hflat t)
  have hdiag (b : Fin 2) : (∑ i : m × n, A (b,i) (b,i) ^ 2) = N := by
    simp [flat_diagonal A hflatA, N]
  have hsymm : A.IsSymm := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.conjTranspose_apply, star_trivial]
      using congrFun (congrFun hA.isHermitian.eq i) j
  have hS0 : sector A 0 = M := rfl
  have hS1 : sector A 1 = 1 := rfl
  have hcross (i j : m × n) : A (0,i) (1,j) = 0 := rfl
  have hraw := (actual_cross_energy_endpoints c hsymm ((B*B).trace)).1
  change verticalReadout c A = _ at hraw
  simp only [hdiag, hcross, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero,
    mul_zero, add_zero] at hraw
  change verticalReadout c A = (N - N + c^2 *
    (((sector A 0)*(sector A 0)).trace-N - (((sector A 1)*(sector A 1)).trace-N))) /
    (N+N + c^2 * ((((sector A 0)*(sector A 0)).trace-N) + (((sector A 1)*(sector A 1)).trace-N))) at hraw
  have hm : (M * M).trace = N + t^2*K := mixedSector_trace_sq B hflat t
  rw [hraw, hS0, hS1, hm, Matrix.one_mul, Matrix.trace_one]
  change (N - N + c^2 * ((N + t^2*K - N) - (N - N))) /
    (N+N+c^2*((N + t^2*K - N) + (N - N))) = c^2*t^2*K/(2*N+c^2*t^2*K)
  congr 1 <;> ring


end

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry
  (contract xComponent zComponent localLift localLift_transpose rotation rotation_orthogonal
   contract_nextFrame_local_conj rotate_x rotate_z interpolated_ratio)

open D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Invariant (retainMatrix retainMatrix_apply)

section

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
  [Nonempty m] [Nonempty n]

omit [Nonempty m] [Nonempty n] in
private theorem localLift_product (O : Matrix (Fin 2) (Fin 2) ℝ)
    (q : Fin 2 → ℝ) (w : m × n → ℝ) :
    localLift (ι := m × n) O *ᵥ productVector q w = productVector (O *ᵥ q) w := by
  ext ⟨i, j⟩
  simp only [localLift, mulVec, dotProduct, productVector, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    zero_mul, ite_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm

private theorem quadratic_conj {ι : Type*} [Fintype ι]
    (A L : Matrix ι ι ℝ) (w : ι → ℝ) :
    w ⬝ᵥ ((L * A * Lᵀ) *ᵥ w) = (Lᵀ *ᵥ w) ⬝ᵥ (A *ᵥ (Lᵀ *ᵥ w)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose]

omit [Nonempty m] [Nonempty n] in
private theorem flat_local_conj (A : Frame (m × n)) (hA : FlatControl A)
    (O : Matrix (Fin 2) (Fin 2) ℝ) (hO : O * Oᵀ = 1) :
    FlatControl (localLift O * A * (localLift O)ᵀ) := by
  intro q u v
  dsimp only
  rw [quadratic_conj, localLift_transpose, localLift_product, hA]
  have hq : (Oᵀ *ᵥ q) ⬝ᵥ (Oᵀ *ᵥ q) = q ⬝ᵥ q := by
    calc
      _ = q ⬝ᵥ (O *ᵥ (Oᵀ *ᵥ q)) := by
        calc
          _ = (q ᵥ* O) ⬝ᵥ (Oᵀ *ᵥ q) :=
            congrArg (fun w => w ⬝ᵥ (Oᵀ *ᵥ q)) (Matrix.mulVec_transpose O q)
          _ = _ := (Matrix.dotProduct_mulVec q O (Oᵀ *ᵥ q)).symm
      _ = _ := by rw [Matrix.mulVec_mulVec, hO, Matrix.one_mulVec]
  rw [hq]

omit [Nonempty m] [Nonempty n] in
private theorem endpoint_mixed_output_zero_x (B : Matrix (m × n) (m × n) ℝ) (c : ℝ) :
    xComponent (contract (nextMatrix c (controlEndpoint B))) = 0 := by
  let A := controlEndpoint B
  have hretain (i j : Fin 2 × (m × n)) (hij : i.1 ≠ j.1) : retainMatrix c A i j = 0 := by
    have hne : i ≠ j := fun h => hij (congrArg Prod.fst h)
    simp [retainMatrix_apply, A, controlEndpoint, hij, hne]
  have hnext (i j : Fin 2 × (m × n)) (hij : i.1 ≠ j.1) : nextMatrix c A i j = 0 := by
    simp only [nextMatrix, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
    suffices h0 : ∑ k, retainMatrix c A i k * retainMatrix c A k j = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases e : i.1 = k.1
    · rw [hretain k j (e ▸ hij), mul_zero]
    · rw [hretain i k e, zero_mul]
  change xComponent (contract (nextMatrix c A)) = 0
  simp [xComponent, contract, hnext]

private theorem disk_of_sharp_sector_purity {U : ℝ}
    (sharp : IsGreatest {q : ℝ | ∃ B : Matrix (m × n) (m × n) ℝ,
      B.PosSemidef ∧ UnitFlat B ∧ (B * B).trace = q} U)
    (c x z : ℝ) :
    let N : ℝ := Fintype.card (m × n)
    (∃ A : Frame (m × n), A.PosSemidef ∧ FlatControl A ∧
      xComponent (contract (nextMatrix c A)) = x ∧ zComponent (contract (nextMatrix c A)) = z) ↔
    x^2+z^2 ≤ (c^2*(U-N)/(2*N+c^2*(U-N)))^2 := by
  let N : ℝ := Fintype.card (m × n)
  have hN : 0 < N := by dsimp [N]; positivity
  have hcap : 0 ≤ U-N := sub_nonneg.mpr (sharp.2 ⟨1, Matrix.PosSemidef.one, one_product_flat,
    by simp [N, Matrix.trace_one]⟩)
  let S : Set (Frame (m × n)) := {A | A.PosSemidef ∧ FlatControl A}
  let X (A : Frame (m × n)) := xComponent (contract (nextMatrix c A))
  let Z (A : Frame (m × n)) := zComponent (contract (nextMatrix c A))
  let R := c^2*(U-N)/(2*N+c^2*(U-N))
  let rot (s t : ℝ) (A : Frame (m × n)) :=
    localLift (rotation s t) * A * (localLift (rotation s t))ᵀ
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  suffices (∃ A ∈ S, X A = x ∧ Z A = z) ↔ x^2+z^2 ≤ R^2 by
    simpa only [S, X, Z, Set.mem_ofPred_eq, and_assoc] using this
  refine D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.ControlGeometry.reaches_iff_disk
    S X Z rot hR ?_ ?_ ?_ x z
  · intro s t A hst hA
    have ho := rotation_orthogonal s t hst
    have hf : FlatControl (rot s t A) := flat_local_conj A hA.2 _ ho
    have hp : (rot s t A).PosSemidef := by
      simpa only [rot, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hA.1.mul_mul_conjTranspose_same (localLift (rotation s t))
    have hcov := contract_nextFrame_local_conj c (rotation s t) ho
      (flat_diagonal A hA.2) (flat_diagonal _ hf)
    refine ⟨⟨hp,hf⟩, ?_, ?_⟩
    · simpa only [rot, X, Z, hcov] using rotate_x (contract (nextMatrix c A)) s t
    · simpa only [rot, X, Z, hcov] using rotate_z (contract (nextMatrix c A)) s t
  · intro A hA
    change |verticalReadout c A| ≤ R
    exact control_bound_of_sector_cap c A hA.1 hA.2 fun b =>
      sharp.2 ⟨_, hA.1.submatrix _, conditional_flat A hA.2 b, rfl⟩
  · intro r hr
    obtain ⟨t, ht, htr⟩ := interpolated_ratio c (2*N) (U-N) (by positivity) hcap r hr
    obtain ⟨B, hB, hfB, hBU⟩ := sharp.1
    let M := mixedSector B t
    let A := controlEndpoint M
    refine ⟨A, ⟨endpoint_pos _ (mixedSector_pos B hB t ht.1 ht.2),
      endpoint_flat _ (mixedSector_flat B hfB t)⟩, endpoint_mixed_output_zero_x M c, ?_⟩
    change verticalReadout c A = r
    have hg := vertical_readout_mixed_endpoint B hB hfB c t ht.1 ht.2
    dsimp only at hg
    rw [hg, hBU]
    simpa only [mul_pow, mul_assoc] using htr

end

/-- The full readout disk for a two-level product sector and an arbitrary finite spectator. -/
theorem reaches_iff_parity_disk {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c x z : ℝ) :
    let n : ℝ := Fintype.card ι
    let η := n - (Fintype.card ι % 2 : ℕ)
    let readout := fun A : Frame (Fin 2 × ι) =>
      let reduced := contract (nextMatrix c A)
      (xComponent reduced, zComponent reduced)
    (∃ A : Frame (Fin 2 × ι), A.PosSemidef ∧ FlatControl A ∧
      (readout A).1 = x ∧ (readout A).2 = z) ↔
    x^2+z^2 ≤ (c^2*η/(2*n+c^2*η))^2 := by
  dsimp only
  have h := disk_of_sharp_sector_purity (sharp_product (ι := ι)) c x z
  let n : ℝ := Fintype.card ι
  let η : ℝ := n - (Fintype.card ι % 2 : ℕ)
  have hcard : (Fintype.card (Fin 2 × ι) : ℝ) = 2*n := by simp [n, Fintype.card_prod]
  have hr : c^2*(2*n+2*η-2*n)/(2*(2*n)+c^2*(2*n+2*η-2*n)) =
      c^2*η/(2*n+c^2*η) := by
    rw [show 2*n+2*η-2*n = 2*η by ring]
    calc
      _ = (2*(c^2*η))/(2*(2*n+c^2*η)) := by ring_nf
      _ = _ := mul_div_mul_left _ _ (by norm_num)
  dsimp only at h
  rw [hcard] at h
  change _ ↔ x^2+z^2 ≤ (c^2*η/(2*n+c^2*η))^2
  change (∃ A : Frame (Fin 2 × ι), A.PosSemidef ∧ FlatControl A ∧
      xComponent (contract (nextMatrix c A)) = x ∧ zComponent (contract (nextMatrix c A)) = z) ↔
    x^2+z^2 ≤ (c^2*(2*n+2*η-2*n)/(2*(2*n)+c^2*(2*n+2*η-2*n)))^2 at h
  rw [hr] at h
  exact h


end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.RebitFiniteDisk
