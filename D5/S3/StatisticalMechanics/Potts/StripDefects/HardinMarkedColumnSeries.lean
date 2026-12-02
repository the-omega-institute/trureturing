/- GID: D5/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/StripDefects/HardinMarkedColumnSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: One-defect column counts have a marked resolvent and a squared determinant bound. -/

/-
admission_basis: escape-witness
escape_witness: labelled_transfer and marked_walks identify the count with the off-diagonal
block of the residual-budget resolvent. The upper-right block crosses from budget one to
budget zero exactly once, and the zero power contributes no such crossing.
Column: proof_shape=bind-only; consumers=collision, hit
collision: proof_shape=bind-only; consumers=hit, edge_cost
hit: proof_shape=bind-only; consumers=labelled_transfer, result
count: proof_shape=bind-only; consumers=scale_count, counts
counts: proof_shape=bind-only; consumers=result
result: proof_shape=content; consumers=Hardin's crossed-column coefficient identity
-/

import D5.S3.StatisticalMechanics.Potts.StripDefects.DefectTransfer
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
import D5.S1.Recurrence.FiniteTransferSeries
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! The marked gap series for three colours and free longitudinal boundaries. -/

open PowerSeries (C X coeff constantCoeff)
open scoped BigOperators

namespace D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries

open DefectTransfer (Row bondDefects defects literalCount)
open D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233177Canonical
  (Canonical canonical_pattern_card)

abbrev Column (r : ℕ) := Row 3 (r + 2)

/-- Equal-colour bonds across the gap, including both orientations of the slanted bonds. -/
def collision {r : ℕ} (p t : Column r) : ℕ :=
  (∑ i, if p i = t i then 1 else 0) +
  ∑ i : Fin (r + 1), ((if p i.castSucc = t i.succ then 1 else 0) +
    (if p i.succ = t i.castSucc then 1 else 0))

/-- The transfer for gaps with exactly j defects. -/
def hit (r j : ℕ) : Matrix (Column r) (Column r) ℚ :=
  fun p t => if collision p t = j then 1 else 0

private def straight (r : ℕ) : Fin (r + 2) ↪ Fin (r + 2) × Fin (r + 2) :=
  ⟨fun i => (i, i), fun _ _ h => congrArg Prod.fst h⟩

private def down (r : ℕ) : Fin (r + 1) ↪ Fin (r + 2) × Fin (r + 2) :=
  ⟨fun i => (i.castSucc, i.succ), fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.fst h)⟩

private def up (r : ℕ) : Fin (r + 1) ↪ Fin (r + 2) × Fin (r + 2) :=
  ⟨fun i => (i.succ, i.castSucc), fun _ _ h => Fin.castSucc_injective _ (congrArg Prod.snd h)⟩

private def between (r : ℕ) : Finset (Fin (r + 2) × Fin (r + 2)) :=
  ((Finset.univ.map (straight r)) ∪ (Finset.univ.map (down r))) ∪
    (Finset.univ.map (up r))

private theorem edge_cost {r : ℕ} (p t : Column r) :
    bondDefects (between r) p t = collision p t := by
  have down_disjoint : Disjoint (Finset.univ.map (straight r)) (Finset.univ.map (down r)) := by
    rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨j, _, h⟩ := Finset.mem_map.mp h₂
    have h₁ := congrArg (fun e => e.1.val) h
    have h₂ := congrArg (fun e => e.2.val) h
    change j.val = i.val at h₁
    change j.val + 1 = i.val at h₂
    omega
  have up_disjoint : Disjoint (Finset.univ.map (straight r) ∪ Finset.univ.map (down r))
      (Finset.univ.map (up r)) := by
    rw [Finset.disjoint_left]
    rintro _ h₁ h₂
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h₂
    rcases Finset.mem_union.mp h₁ with h | h
    · obtain ⟨j, _, h⟩ := Finset.mem_map.mp h
      have h₁ := congrArg (fun e => e.1.val) h
      have h₂ := congrArg (fun e => e.2.val) h
      change j.val = i.val + 1 at h₁
      change j.val = i.val at h₂
      omega
    · obtain ⟨j, _, h⟩ := Finset.mem_map.mp h
      have h₁ := congrArg (fun e => e.1.val) h
      have h₂ := congrArg (fun e => e.2.val) h
      change j.val = i.val + 1 at h₁
      change j.val + 1 = i.val at h₂
      omega
  rw [bondDefects, Finset.card_filter, between, Finset.sum_union up_disjoint,
    Finset.sum_union down_disjoint]
  simp only [Finset.sum_map, collision, Finset.sum_add_distrib, add_assoc]
  rfl

private abbrev cellOrder (r k : ℕ) : LinearOrder (Fin (r + 2) × Fin k) :=
  LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective

private def oneDefect {r k : ℕ} (A : Fin (r + 2) × Fin k → Fin 3) : Prop :=
  defects ∅ (between r) (List.ofFn fun j i => A (i, j)) = 1

/-- Canonical colourings of an (r+2)-by-k array in row-major order. -/
def count (r k : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin (r + 2) × Fin k → Fin 3 =>
    @Canonical _ (cellOrder r k).toLT 3 A) := fun _ => by
      unfold Canonical
      infer_instance
  (Finset.univ.filter fun A : Fin (r + 2) × Fin k → Fin 3 =>
    defects ∅ (between r) (List.ofFn fun j i => A (i, j)) = 1 ∧
      @Canonical _ (cellOrder r k).toLT 3 A).card

private theorem scale_count (r n : ℕ) :
    literalCount (q := 3) ∅ (between r) 1 (n + 1) = 6 * count r (n + 1) := by
  classical
  have hinv : ∀ e : Equiv.Perm (Fin 3), ∀ A : Fin (r + 2) × Fin (n + 1) → Fin 3,
      oneDefect (e ∘ A) ↔ oneDefect A := by
    intro e A
    unfold oneDefect
    rw [show (List.ofFn fun j i => (e ∘ A) (i, j)) =
      (List.ofFn fun j i => A (i, j)).map (fun col => e ∘ col) by rw [List.map_ofFn]; rfl,
      DefectTransfer.relabel_defects]
  have huse : ∀ A : Fin (r + 2) × Fin (n + 1) → Fin 3,
      oneDefect A → ∃ i j, A i ≠ A j := by
    intro A ha
    by_contra! hc
    let a := A (0, 0)
    have hA : A = fun _ => a := funext fun i => hc i (0, 0)
    rw [oneDefect, hA, List.ofFn_const, DefectTransfer.constant_defects] at ha
    have hcard : (between r).card = (r + 2) + ((r + 1) + (r + 1)) := by
      simpa [bondDefects, collision, two_mul, mul_two] using
        (edge_cost (r := r) (fun _ => a) (fun _ => a))
    simp only [Finset.card_empty, add_zero, zero_add, hcard] at ha
    cases n with
    | zero => simp at ha
    | succ n =>
      have hle := Nat.le_mul_of_pos_left ((r + 2) + ((r + 1) + (r + 1))) (Nat.succ_pos n)
      exact (by omega : ¬ ((r + 2) + ((r + 1) + (r + 1)) ≤ 1)) (hle.trans_eq ha)
  have h := @canonical_pattern_card _ inferInstance (cellOrder r (n + 1)) oneDefect hinv huse
  let e := (Equiv.prodComm (Fin (n + 1)) (Fin (r + 2))).arrowCongr (Equiv.refl (Fin 3))
  have hswap : literalCount (q := 3) ∅ (between r) 1 (n + 1) =
      Nat.card {A : Fin (r + 2) × Fin (n + 1) → Fin 3 // oneDefect A} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, literalCount]
    apply Finset.card_bijective e e.bijective
    intro A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  rw [hswap, h]
  simp only [count, oneDefect, Nat.card_eq_fintype_card, Fintype.card_subtype]
  apply congrArg (fun n : ℕ => 6 * n)
  congr 1
  ext A
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private def transfer (r : ℕ) : Matrix (Column r ⊕ Column r) (Column r ⊕ Column r) ℤ :=
  Matrix.fromBlocks (fun p t => if collision p t = 0 then 1 else 0)
    (fun p t => if collision p t = 1 then 1 else 0) 0
    (fun p t => if collision p t = 0 then 1 else 0)

private def initial {α R : Type*} [Zero R] [One R] : α ⊕ α → R :=
  Sum.elim (fun _ => 1) (fun _ => 0)

private def terminal {α R : Type*} [Zero R] [One R] : α ⊕ α → R :=
  Sum.elim (fun _ => 0) (fun _ => 1)

private theorem labelled_transfer (r n : ℕ) :
    (literalCount (q := 3) ∅ (between r) 1 (n + 1) : ℤ) =
      dotProduct initial (((transfer r) ^ n).mulVec terminal) := by
  let cl : Column r → ℕ → Column r ⊕ Column r := fun p d =>
    if d = 0 then Sum.inr p else Sum.inl p
  apply DefectTransfer.lumped_count ∅ (between r) id collision
    (fun _ d => d ≤ 1) cl (transfer r) initial terminal 1 (edge_cost (r := r))
  · intro p d hd
    by_cases h : d = 0 <;> simp [cl, terminal, h]
  · intro p d hd t ht
    exact (Nat.sub_le _ _).trans hd
  · intro p d hd s
    have he (t : Column r) : bondDefects ∅ t t = 0 := by simp [bondDefects]
    simp only [he, add_zero, id_eq]
    rcases s with s | s
    all_goals
      interval_cases d
      all_goals
        rw [Finset.sum_eq_single s]
        · by_cases h₀ : collision p s = 0 <;> by_cases h₁ : collision p s = 1 <;>
            simp_all [cl, transfer, Matrix.fromBlocks,
              show ∀ c : ℕ, c ≤ 1 ↔ c = 0 ∨ c = 1 by omega]
        · intro t _ ht
          simp only [cl]
          split <;> simp_all
        · simp
  · intro p hp
    simp [bondDefects]
  · intro s
    rcases s with s | s
    · simp [bondDefects, cl, initial]
    · simp [bondDefects, cl, initial]

/-- Coefficient n counts n+1 columns. -/
noncomputable def counts (r : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (count r (n + 1) : ℚ)

open D5.S1.Recurrence.FiniteTransferSeries (walks walks_resolvent)

universe u

private theorem marked_walks {ι : Type u} [Fintype ι] [DecidableEq ι] (M N : Matrix ι ι ℚ) :
    let S := (1 - (X : PowerSeries ℚ) • M.map C)⁻¹
    walks (Matrix.fromBlocks M N 0 M) initial terminal =
      X * (X * dotProduct (fun _ => 1) ((S * N.map C * S).mulVec (fun _ => 1))) := by
  dsimp only
  let T := Matrix.fromBlocks M N 0 M
  let B := 1 - (X : PowerSeries ℚ) • M.map C
  let S := B⁻¹
  let K := (X : PowerSeries ℚ) • N.map C
  let P := 1 - (X : PowerSeries ℚ) • T.map C
  have hP : P = Matrix.fromBlocks B (-K) 0 B := by
    ext (i | i) (j | j) <;> simp [P, T, B, K, Matrix.one_apply, Matrix.smul_apply]
  have unit_pencil {σ : Type u} [Fintype σ] [DecidableEq σ] (A : Matrix σ σ ℚ) :
      IsUnit (1 - (X : PowerSeries ℚ) • A.map C).det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    have h : constantCoeff.mapMatrix (1 - (X : PowerSeries ℚ) • A.map C) = 1 := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.one_apply, h, Matrix.smul_apply, smul_eq_mul]
    rw [h, Matrix.det_one]
    exact isUnit_one
  have hBS : B * S = 1 := Matrix.mul_nonsing_inv B (show IsUnit B.det from unit_pencil M)
  have hInv : P⁻¹ = Matrix.fromBlocks S (S * K * S) 0 S := by
    symm
    calc
      _ = P⁻¹ * (P * Matrix.fromBlocks S (S * K * S) 0 S) :=
        (Matrix.nonsing_inv_mul_cancel_left P _ (show IsUnit P.det from unit_pencil T)).symm
      _ = P⁻¹ := by
        have hblock : P * Matrix.fromBlocks S (S * K * S) 0 S = 1 := by
          rw [hP, Matrix.fromBlocks_multiply]
          simp [mul_assoc, ← mul_assoc B S, hBS, Matrix.fromBlocks_one]
        rw [hblock, mul_one]
  change walks T initial terminal = X * (X * dotProduct _ ((S * N.map C * S).mulVec _))
  rw [(walks_resolvent T initial terminal).2.1]
  change X * dotProduct (C ∘ initial) (P⁻¹.mulVec (C ∘ terminal)) = _
  rw [hInv, Matrix.fromBlocks_mulVec]
  have h₀ : (C ∘ (terminal : ι ⊕ ι → ℚ)) ∘ Sum.inl = 0 := by
    funext i
    simp [terminal]
  have h₁ : (C ∘ (terminal : ι ⊕ ι → ℚ)) ∘ Sum.inr = fun _ => 1 := by
    funext i
    simp [terminal]
  simp [h₀, h₁, dotProduct, Fintype.sum_sum_type, initial, K,
    Matrix.smul_mulVec, smul_eq_mul, Finset.mul_sum]

private theorem counts_walks (r : ℕ) :
    X * counts r =
      walks (Matrix.fromBlocks (hit r 0) (hit r 1) 0 (hit r 0)) initial terminal *
        C (1 / 6 : ℚ) := by
  let T := Matrix.fromBlocks (hit r 0) (hit r 1) 0 (hit r 0)
  have hT : (Int.castRingHom ℚ).mapMatrix (transfer r) = T := by
    ext (i | i) (j | j)
    all_goals
      simp [T, hit, transfer, Matrix.fromBlocks, apply_ite]
  have hi : (Int.castRingHom ℚ) ∘ (initial : Column r ⊕ Column r → ℤ) = initial := by
    funext i
    cases i <;> simp [initial]
  have ht : (Int.castRingHom ℚ) ∘ (terminal : Column r ⊕ Column r → ℤ) = terminal := by
    funext i
    cases i <;> simp [terminal]
  ext (n | n)
  · simp [walks, PowerSeries.coeff_mul_C, PowerSeries.coeff_zero_X_mul]
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul_C]
    simp only [counts, walks, PowerSeries.coeff_mk]
    have h := congrArg (Int.castRingHom ℚ) (labelled_transfer r n)
    rw [scale_count] at h
    rw [RingHom.map_dotProduct, hi] at h
    have hm : (Int.castRingHom ℚ) ∘ ((transfer r ^ n).mulVec terminal) =
        (T ^ n).mulVec terminal := by
      funext i
      change (Int.castRingHom ℚ) (((transfer r) ^ n).mulVec terminal i) = _
      rw [RingHom.map_mulVec]
      change ((Int.castRingHom ℚ).mapMatrix (transfer r ^ n)).mulVec _ i = _
      rw [map_pow, hT, ht]
    rw [hm] at h
    change ((↑(6 * count r (n + 1)) : ℤ) : ℚ) = _ at h
    push_cast at h
    change (count r (n + 1) : ℚ) = dotProduct initial ((T ^ n).mulVec terminal) * (1 / 6)
    linarith

open scoped Polynomial

private theorem marked_denominator {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M N : Matrix ι ι ℚ) (u v : ι → ℚ) :
    let A : Matrix ι ι ℚ[X] := 1 - (Polynomial.X : ℚ[X]) • M.map Polynomial.C
    let B : Matrix ι ι (PowerSeries ℚ) := 1 - (X : PowerSeries ℚ) • M.map C
    let f := (X : PowerSeries ℚ) *
      dotProduct (C ∘ u) ((B⁻¹ * N.map C * B⁻¹).mulVec (C ∘ v)) * C (1/6 : ℚ)
    ∃ p : ℚ[X], A.det.coeff 0 = 1 ∧
      (A.det : PowerSeries ℚ)^2 * f = (p : PowerSeries ℚ) ∧
      (algebraMap ℚ[X] (RatFunc ℚ) p /
          algebraMap ℚ[X] (RatFunc ℚ) (A.det ^ 2)).denom ∣ A.det ^ 2 := by
  dsimp only
  let A : Matrix ι ι ℚ[X] := 1 - (Polynomial.X : ℚ[X]) • M.map Polynomial.C
  let B : Matrix ι ι (PowerSeries ℚ) := 1 - (X : PowerSeries ℚ) • M.map C
  let φ : ℚ[X] →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  have hab : φ.mapMatrix A = B := by
    dsimp only [A, B]
    rw [map_sub, map_one]
    congr 1
    apply Matrix.ext
    intro i j
    change φ (Polynomial.X * Polynomial.C (M i j)) = X * C (M i j)
    rw [map_mul]
    exact congrArg₂ (· * ·) Polynomial.coe_X (Polynomial.coe_C _)
  have hdet : φ A.det = B.det := by rw [φ.map_det, hab]
  have hconst : constantCoeff B.det = 1 := by
    rw [RingHom.map_det]
    change (constantCoeff.mapMatrix B).det = 1
    have hb : constantCoeff.mapMatrix B = 1 := by
      dsimp only [B]
      rw [map_sub, map_one, sub_eq_self]
      ext i j
      change constantCoeff (X * C (M i j)) = 0
      simp
    rw [hb, Matrix.det_one]
  have hconstA : A.det.coeff 0 = 1 := by
    simpa only [φ, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.constantCoeff_coe]
      using (congrArg constantCoeff hdet).trans hconst
  have hunit : IsUnit B.det := PowerSeries.isUnit_iff_constantCoeff.mpr (hconst ▸ isUnit_one)
  have hadj : B.det • B⁻¹ = φ.mapMatrix A.adjugate := by
    rw [φ.map_adjugate, hab]
    calc
      B.det • B⁻¹ = (B.det • (1 : Matrix ι ι (PowerSeries ℚ))) * B⁻¹ := by
        rw [Matrix.smul_mul, one_mul]
      _ = B.adjugate := by rw [← Matrix.adjugate_mul, mul_assoc,
        Matrix.mul_nonsing_inv B hunit, mul_one]
  let K := A.adjugate * N.map Polynomial.C * A.adjugate
  let p := Polynomial.X * dotProduct (Polynomial.C ∘ u)
    (K.mulVec (Polynomial.C ∘ v)) * Polynomial.C (1/6 : ℚ)
  have hK : φ.mapMatrix K = (B.det^2) • (B⁻¹ * N.map C * B⁻¹) := by
    have hN : φ.mapMatrix (N.map Polynomial.C) = N.map C := by
      apply Matrix.ext
      intro i j
      exact Polynomial.coe_C (N i j)
    dsimp only [K]
    rw [map_mul, map_mul, hN, ← hadj, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, pow_two]
  have hvec (w : ι → ℚ) : φ ∘ Polynomial.C ∘ w = C ∘ w := by
    funext i
    exact Polynomial.coe_C (w i)
  have hmulVec : φ ∘ K.mulVec (Polynomial.C ∘ v) =
      (φ.mapMatrix K).mulVec (C ∘ v) := by
    funext i
    change φ (K.mulVec (Polynomial.C ∘ v) i) = (K.map φ).mulVec (C ∘ v) i
    simpa only [← hvec v] using
      φ.map_mulVec K (Polynomial.C ∘ v) i
  refine ⟨p, hconstA, ?_, ?_⟩
  · change (φ A.det)^2 * (X * dotProduct (C ∘ u)
      ((B⁻¹ * N.map C * B⁻¹).mulVec (C ∘ v)) * C (1/6 : ℚ)) = φ p
    dsimp only [p]
    rw [hdet, map_mul, map_mul, φ.map_dotProduct, hvec u, hmulVec, hK,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx : φ Polynomial.X = X := Polynomial.coe_X
    have hsix : φ (Polynomial.C (1 / 6 : ℚ)) = C (1 / 6 : ℚ) := Polynomial.coe_C _
    rw [hx, hsix]
    ac_rfl
  · have hd : A.det ≠ 0 := by
      intro h
      rw [h, Polynomial.coeff_zero] at hconstA
      exact zero_ne_one hconstA
    exact (RatFunc.denom_dvd (pow_ne_zero 2 hd)).mpr ⟨p, rfl⟩

/-- The canonical one-defect count is the marked resolvent. Its exact rational
representative has reduced denominator dividing the square of the zero-defect determinant. -/
theorem result (r : ℕ) :
    let F := counts r
    let A := 1 - (Polynomial.X : ℚ[X]) • (hit r 0).map Polynomial.C
    let S := (1 - (X : PowerSeries ℚ) • (hit r 0).map C)⁻¹
    F = X * dotProduct (fun _ => 1)
        ((S * (hit r 1).map C * S).mulVec (fun _ => 1)) * C (1 / 6 : ℚ) ∧
      ∃ p : ℚ[X], A.det.coeff 0 = 1 ∧
        (A.det : PowerSeries ℚ)^2 * F = (p : PowerSeries ℚ) ∧
        (algebraMap ℚ[X] (RatFunc ℚ) p /
          algebraMap ℚ[X] (RatFunc ℚ) (A.det ^ 2)).denom ∣ A.det ^ 2 := by
  dsimp only
  have h := counts_walks r
  rw [marked_walks, mul_assoc] at h
  have hseries := mul_left_cancel₀ (PowerSeries.X_ne_zero (R := ℚ)) h
  refine ⟨hseries, ?_⟩
  rw [hseries]
  have hone : C ∘ (fun _ : Column r => (1 : ℚ)) = (fun _ => (1 : PowerSeries ℚ)) := by
    funext i
    exact map_one C
  simpa only [hone] using marked_denominator (hit r 0) (hit r 1) (fun _ => 1) (fun _ => 1)

end D5.S3.StatisticalMechanics.Potts.StripDefects.HardinMarkedColumnSeries
