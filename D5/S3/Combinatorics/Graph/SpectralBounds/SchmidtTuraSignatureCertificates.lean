/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraSignatureCertificates
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.problem82_three_levels; instance=D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraProblem82.level3_check
   digest: Exact congruence and complement certificates for threshold signatures. -/
import D5.S3.Combinatorics.Graph.SpectralBounds.SchmidtTuraProblem82Bridge
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace ThresholdDistance.SignatureCertificate

open Matrix QuadraticMap QuadraticForm
open scoped Matrix

/-- Integral basis columns, a scaled inverse, and the diagonal weights. -/
structure IntegralWitness where
  basis : Array (Array ℤ)
  inverse : Array (Array ℤ)
  weights : Array ℤ
  multiple : ℤ

private def asMatrix {n : ℕ} (entries : Array (Array ℤ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (entries[i.val]?.getD #[])[j.val]?.getD 0

def IntegralWitness.diagonal {n : ℕ} (c : IntegralWitness) (i : Fin n) : ℤ :=
  c.weights[i.val]?.getD 0

private def matrixProduct {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (List.ofFn fun k => A i k * B k j).sum

private theorem matrixProduct_eq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    matrixProduct A B = A * B := by
  ext i j
  exact List.sum_ofFn

private def matrixEq {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j => decide (A i j = B i j)

private theorem matrixEq_sound {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : matrixEq A B = true) : A = B := by
  ext i j
  exact of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j))

/-- Verify the scaled inverse identities and the congruence to a diagonal form. -/
def IntegralWitness.check {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : IntegralWitness) : Bool :=
  let P := asMatrix c.basis
  let Q := asMatrix c.inverse
  let D := Matrix.diagonal fun _ : Fin n => c.multiple
  decide (c.multiple ≠ 0) && matrixEq (matrixProduct P Q) D &&
    matrixEq (matrixProduct Q P) D &&
    matrixEq (matrixProduct Pᵀ (matrixProduct A P)) (Matrix.diagonal c.diagonal)

/-- An invertible real congruence induces a quadratic-form equivalence. -/
theorem equivalent_of_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B P Q : Matrix ι ι ℝ} (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (h : Pᵀ * A * P = B) : Equivalent A.toQuadraticForm' B.toQuadraticForm' := by
  let e := Matrix.toLin'OfInv hQP hPQ
  have he : ∀ x, e x = P *ᵥ x := fun _ => rfl
  refine ⟨(⟨e, ?_⟩ : IsometryEquiv B.toQuadraticForm' A.toQuadraticForm').symm⟩
  intro x
  change A.toQuadraticForm' (e x) = B.toQuadraticForm' x
  rw [quadratic_apply, quadratic_apply, he, ← h]
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]

private theorem diagonal_apply {n : ℕ} (w : Fin n → ℝ) (x : Fin n → ℝ) :
    (Matrix.diagonal w).toQuadraticForm' x = weightedSumSquares ℝ w x := by
  rw [quadratic_apply]
  simp only [weightedSumSquares_apply, smul_eq_mul, dotProduct, mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Successful integer checks certify a real sum-of-squares decomposition. -/
theorem IntegralWitness.sound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℤ} {c : IntegralWitness}
    (h : c.check A = true) :
    Equivalent (A.map (Int.castRingHom ℝ)).toQuadraticForm'
      (weightedSumSquares ℝ fun i : Fin n => (c.diagonal i : ℝ)) := by
  simp only [IntegralWitness.check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hm, hPQ⟩, hQP⟩, hD⟩ := h
  let P : Matrix (Fin n) (Fin n) ℝ := (asMatrix c.basis).map (Int.castRingHom ℝ)
  let Q : Matrix (Fin n) (Fin n) ℝ := (asMatrix c.inverse).map (Int.castRingHom ℝ)
  let k : ℝ := c.multiple
  have hk : k ≠ 0 := Int.cast_ne_zero.mpr hm
  have cast_identity (X Y : Matrix (Fin n) (Fin n) ℤ)
      (h : X * Y = Matrix.diagonal (fun _ => c.multiple)) :
      X.map (Int.castRingHom ℝ) * Y.map (Int.castRingHom ℝ) =
        k • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [← Matrix.map_mul, h, Matrix.diagonal_map (map_zero _)]
    ext i j
    by_cases hij : i = j
    · subst j
      simp [k]
    · simp [hij]
  have hpq : P * Q = k • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    cast_identity _ _ (by simpa only [matrixProduct_eq] using matrixEq_sound hPQ)
  have hqp : Q * P = k • (1 : Matrix (Fin n) (Fin n) ℝ) :=
    cast_identity _ _ (by simpa only [matrixProduct_eq] using matrixEq_sound hQP)
  have hpq' : P * (k⁻¹ • Q) = 1 := by
    rw [Matrix.mul_smul, hpq, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hqp' : (k⁻¹ • Q) * P = 1 := by
    rw [Matrix.smul_mul, hqp, smul_smul, inv_mul_cancel₀ hk, one_smul]
  have hD : (asMatrix c.basis)ᵀ * A * asMatrix c.basis = Matrix.diagonal c.diagonal := by
    simpa only [matrixProduct_eq, Matrix.mul_assoc] using matrixEq_sound hD
  have hD' := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M.map (Int.castRingHom ℝ)) hD
  simp only [Matrix.map_mul, Matrix.transpose_map, Matrix.diagonal_map (map_zero _)] at hD'
  have e := equivalent_of_congruence hpq' hqp' hD'
  have hform : (Matrix.diagonal fun i : Fin n => (c.diagonal i : ℝ)).toQuadraticForm' =
      weightedSumSquares ℝ fun i : Fin n => (c.diagonal i : ℝ) := by
    ext x
    exact diagonal_apply _ _
  change Equivalent _ (Matrix.diagonal fun i : Fin n => (c.diagonal i : ℝ)).toQuadraticForm' at e
  rwa [hform] at e

/-- Compute strict sign counts. The nullity is the remaining dimension. -/
def signCount {n : ℕ} (p : ℤ → Bool) (w : Fin n → ℤ) : ℕ :=
  (List.ofFn fun i => if p (w i) then 1 else 0).sum

private theorem signCount_eq {n : ℕ} {p : ℝ → Prop} [DecidablePred p]
    {b : ℤ → Bool} {w : Fin n → ℤ} (h : ∀ r : ℤ, b r = true ↔ p (r : ℝ)) :
    signCount b w = {i | p (w i : ℝ)}.ncard := by
  classical
  rw [Set.ncard_eq_toFinset_card']
  have hset : Set.toFinset {i | p (w i : ℝ)} = Finset.univ.filter (fun i => p (w i : ℝ)) := by
    ext i
    simp
  rw [hset, Finset.card_filter, signCount, List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  simp only [h]

/-- Read out all three parts of inertia from a verified diagonalization. -/
theorem inertia_of_equivalent {n : ℕ} {Q : QuadraticForm ℝ (Fin n → ℝ)} {w : Fin n → ℤ}
    (h : Equivalent Q (weightedSumSquares ℝ fun i => (w i : ℝ))) :
    sigPos Q = signCount (fun r => decide (0 < r)) w ∧
    sigNeg Q = signCount (fun r => decide (r < 0)) w ∧
    Module.finrank ℝ Q.radical =
      n - (signCount (fun r => decide (0 < r)) w + signCount (fun r => decide (r < 0)) w) := by
  have hp := sigPos_of_equiv_weightedSumSquares h
  have hn := sigNeg_of_equiv_weightedSumSquares h
  rw [← signCount_eq (p := fun r : ℝ => 0 < r) (b := fun r : ℤ => decide (0 < r)) (by simp)] at hp
  rw [← signCount_eq (p := fun r : ℝ => r < 0) (b := fun r : ℤ => decide (r < 0)) (by simp)] at hn
  refine ⟨hp, hn, ?_⟩
  have hsum := sigPos_add_sigNeg_add_radical (Q := Q)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, hp, hn] at hsum
  omega

end ThresholdDistance.SignatureCertificate

namespace ThresholdDistance.SignatureCertificate

/-- The order compares lists of the same length coordinate by coordinate. -/
def Below {α : Type} (le : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: as, b :: bs => le a b && Below le as bs
  | _, _ => false

abbrev Signature := List ℕ
abbrev Box := List (Option ℕ)

/-- `none` denotes an unbounded box coordinate. -/
def boundLE (a b : Option ℕ) : Bool :=
  match a, b with
  | _, none => true
  | some a, some b => decide (a ≤ b)
  | none, some _ => false

def Dominates (x m : Signature) : Prop :=
  Below (fun a b : ℕ => decide (a ≤ b)) m x = true

def InBox (x : Signature) (b : Box) : Prop :=
  Below boundLE (x.map some) b = true

private theorem boundLE_trans {a b c : Option ℕ}
    (hab : boundLE a b = true) (hbc : boundLE b c = true) :
    boundLE a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [boundLE]
  omega

private theorem below_trans {a b c : Box}
    (hab : Below boundLE a b = true) (hbc : Below boundLE b c = true) :
    Below boundLE a c = true := by
  induction a generalizing b c with
  | nil =>
    cases b <;> cases c <;> simp_all [Below]
  | cons x xs ih =>
    cases b with
    | nil => simp [Below] at hab
    | cons y ys =>
      cases c with
      | nil => simp [Below] at hbc
      | cons z zs =>
        simp only [Below, Bool.and_eq_true] at *
        exact ⟨boundLE_trans hab.1 hbc.1, ih hab.2 hbc.2⟩

/-- Intersect this coordinate bound with a new finite bound. -/
private def cap (b : Option ℕ) (a : ℕ) : Option ℕ :=
  some (b.elim a (min a))

private theorem boundLE_cap (x a : ℕ) (b : Option ℕ) :
    boundLE (some x) (cap b a) = true ↔ boundLE (some x) b = true ∧ x ≤ a := by
  cases b <;> simp [cap, boundLE, and_comm]

/-- Subtract an upward cone by making one coordinate smaller than its generator. -/
private def split : Box → Signature → List Box
  | b :: bs, a :: as =>
    (if 1 < a then [cap b (a - 1) :: bs] else []) ++
    (split bs as).map (b :: ·)
  | _, _ => []

private theorem in_split {b : Box} {m x : Signature}
    (hp : ∀ a ∈ x, 0 < a) (hx : InBox x b)
    (hm : m.length = x.length) :
    (∃ c ∈ split b m, InBox x c) ↔ ¬ Dominates x m := by
  induction x generalizing b m with
  | nil =>
    cases m with
    | cons => simp at hm
    | nil =>
      cases b with
      | nil => simp [split, Dominates, Below]
      | cons => simp [InBox, Below] at hx
  | cons x xs ih =>
    cases b with
    | nil => simp [InBox, Below] at hx
    | cons b bs =>
      cases m with
      | nil => simp at hm
      | cons m ms =>
        simp only [InBox, List.map_cons, Below, Bool.and_eq_true] at hx
        simp only [List.length_cons, Nat.succ.injEq] at hm
        have hit := (ih (b := bs) (m := ms) (fun a ha => hp a (by simp [ha]))
          hx.2 hm)
        have hxpos : 0 < x := hp x (by simp)
        have hhead :
            (∃ c ∈ (if 1 < m then [cap b (m - 1) :: bs] else []),
              InBox (x :: xs) c) ↔ x < m := by
          split <;> rename_i h
          · simp only [List.mem_singleton, exists_eq_left, InBox, List.map_cons, Below,
              Bool.and_eq_true, boundLE_cap, hx.1, hx.2, true_and, and_true]
            omega
          · simp
            omega
        have htail :
            (∃ c ∈ (split bs ms).map (b :: ·), InBox (x :: xs) c) ↔ ¬ Dominates xs ms := by
          rw [← hit]
          simp [List.mem_map, InBox, Below, hx.1]
        simp only [split, List.mem_append, or_and_right, exists_or, hhead, htail,
          Dominates, Below, Bool.and_eq_true, decide_eq_true_eq, not_and_or,
          Nat.not_le]

/-- Insert a box while discarding redundant boxes. -/
private def insertBox (b : Box) (bs : List Box) : List Box :=
  if bs.any (Below boundLE b) then bs
  else b :: bs.filter (fun c => !(Below boundLE c b))

private theorem in_insertBox (x : Signature) (b : Box) (bs : List Box) :
    (∃ c ∈ insertBox b bs, InBox x c) ↔ InBox x b ∨ ∃ c ∈ bs, InBox x c := by
  unfold insertBox
  split <;> rename_i h
  · have ⟨c, hc, hbc⟩ := List.any_eq_true.mp h
    exact ⟨Or.inr, fun h' => h'.elim (fun hb => ⟨c, hc, below_trans hb hbc⟩) id⟩
  · simp only [List.mem_cons, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨c, rfl | ⟨hc, _⟩, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨c, hc, hx⟩
    · rintro (hb | ⟨c, hc, hx⟩)
      · exact ⟨b, Or.inl rfl, hb⟩
      · cases hcb : Below boundLE c b with
        | true => exact ⟨b, Or.inl rfl, below_trans hx hcb⟩
        | false => exact ⟨c, Or.inr ⟨hc, hcb⟩, hx⟩

private def prune (bs : List Box) : List Box :=
  bs.foldr insertBox []

private theorem in_prune (x : Signature) (bs : List Box) :
    (∃ b ∈ prune bs, InBox x b) ↔ ∃ b ∈ bs, InBox x b := by
  induction bs with
  | nil => simp [prune]
  | cons b bs ih =>
    change (∃ c ∈ insertBox b (prune bs), InBox x c) ↔ _
    rw [in_insertBox, ih]
    simp [or_and_right, exists_or]

/-- Skip splitting if the box cannot contain a signature above the generator. -/
private def cut (m : Signature) (b : Box) : List Box :=
  if Below boundLE (m.map some) b then split b m else [b]

private theorem in_cut {m x : Signature} {b : Box}
    (hp : ∀ a ∈ x, 0 < a) (hm : m.length = x.length) :
    (∃ c ∈ cut m b, InBox x c) ↔ InBox x b ∧ ¬ Dominates x m := by
  have below_some (a c : Signature) :
      Below boundLE (a.map some) (c.map some) =
        Below (fun a b : ℕ => decide (a ≤ b)) a c := by
    induction a generalizing c <;> cases c <;> simp_all [Below, boundLE]
  have split_below (b : Box) (m : Signature) (c : Box) (hc : c ∈ split b m) :
      Below boundLE c b = true := by
    induction b generalizing m c with
    | nil => simp [split] at hc
    | cons b bs ih =>
      cases m with
      | nil => simp [split] at hc
      | cons a as =>
        simp only [split, List.mem_append, List.mem_map] at hc
        rcases hc with hc | ⟨d, hd, rfl⟩
        · split at hc
          · obtain rfl := List.mem_singleton.mp hc
            have refl (bs : Box) : Below boundLE bs bs = true := by
              induction bs with
              | nil => rfl
              | cons b bs ih => cases b <;> simp [Below, boundLE, ih]
            simp only [Below, Bool.and_eq_true, refl, and_true]
            cases b <;> simp [cap, boundLE]
          · simp at hc
        · have hb : boundLE b b = true := by cases b <;> simp [boundLE]
          simp [Below, hb, ih as d hd]
  unfold cut
  split <;> rename_i h
  · constructor
    · rintro ⟨c, hc, hxc⟩
      have hxb : InBox x b := below_trans hxc (split_below b m c hc)
      exact ⟨hxb, (in_split hp hxb hm).mp ⟨c, hc, hxc⟩⟩
    · exact fun ⟨hxb, hn⟩ => (in_split hp hxb hm).mpr hn
  · simp only [List.mem_singleton, exists_eq_left, iff_self_and]
    intro hx hd
    apply h
    exact below_trans (by simpa only [below_some] using (show Below (fun a b : ℕ => decide (a ≤ b)) m x = true from hd)) hx

/-- Successively subtract the listed generators from the unbounded box. -/
def complement (n : ℕ) (ms : List Signature) : List Box :=
  match ms with
  | [] => [List.replicate n none]
  | m :: ms => prune ((complement n ms).flatMap (cut m))

theorem complement_spec {n : ℕ} {x : Signature} {ms : List Signature}
    (hx : x.length = n) (hp : ∀ a ∈ x, 0 < a)
    (hm : ∀ m ∈ ms, m.length = n) :
    (∃ b ∈ complement n ms, InBox x b) ↔ ¬ ∃ m ∈ ms, Dominates x m := by
  induction ms with
  | nil =>
    have full (s : Signature) : InBox s (List.replicate s.length none) := by
      induction s with
      | nil => rfl
      | cons x xs ih => simpa [InBox, List.replicate_succ, Below, boundLE] using ih
    simpa [complement, hx] using full x
  | cons m ms ih =>
    rw [complement, in_prune]
    simp only [List.mem_flatMap, List.mem_cons, or_and_right, exists_or, exists_eq_left, not_or]
    have ht := ih (fun a ha => hm a (by simp [ha]))
    have hl : m.length = x.length := (hm m (by simp)).trans hx.symm
    constructor
    · rintro ⟨b, ⟨c, hc, hb⟩, hxb⟩
      obtain ⟨hxc, hn⟩ := (in_cut hp hl).mp ⟨b, hb, hxb⟩
      exact ⟨hn, ht.mp ⟨c, hc, hxc⟩⟩
    · rintro ⟨hn, ht'⟩
      obtain ⟨c, hc, hxc⟩ := ht.mpr ht'
      obtain ⟨b, hb, hxb⟩ := (in_cut hp hl).mpr ⟨hxc, hn⟩
      exact ⟨b, ⟨c, hc, hb⟩, hxb⟩

/-- Both lists describe the same union when each box has a superset in the other list. -/
def sameCover (cs bs : List Box) : Bool :=
  let covered := fun (as bs : List Box) => as.all (fun a => bs.any (Below boundLE a))
  covered cs bs && covered bs cs

theorem sameCover_sound {cs bs : List Box} (h : sameCover cs bs = true) (x : Signature) :
    (∃ c ∈ cs, InBox x c) ↔ ∃ b ∈ bs, InBox x b := by
  have transport {cs bs : List Box} (h : cs.all (fun c => bs.any (Below boundLE c)) = true) :
      (∃ c ∈ cs, InBox x c) → ∃ b ∈ bs, InBox x b := by
    rintro ⟨c, hc, hx⟩
    obtain ⟨b, hb, hcb⟩ := List.any_eq_true.mp (List.all_eq_true.mp h c hc)
    exact ⟨b, hb, below_trans hx hcb⟩
  simp only [sameCover, Bool.and_eq_true] at h
  exact ⟨transport h.1, transport h.2⟩

/-- Check all unordered pairs of listed signatures for incomparability. -/
def antichain : List Signature → Bool
  | [] => true
  | m :: ms =>
    ms.all (fun s => !(Below (fun a b : ℕ => decide (a ≤ b)) m s) &&
      !(Below (fun a b : ℕ => decide (a ≤ b)) s m)) && antichain ms

theorem antichain_sound {ms : List Signature} (h : antichain ms = true) :
    ms.Pairwise (fun a b => ¬ Dominates a b ∧ ¬ Dominates b a) := by
  induction ms with
  | nil => exact .nil
  | cons m ms ih =>
    simp only [antichain, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Dominates] at h ⊢
    exact .cons (fun a ha => (h.1 a ha).symm) (ih h.2)

end ThresholdDistance.SignatureCertificate

namespace ThresholdDistance.SignatureCertificate

open Matrix QuadraticMap QuadraticForm
open scoped Matrix

private def endpointDiscount {n : ℕ} (i : Fin n) : ℕ :=
  if i.val = 0 ∨ i.val + 1 = n then 2 else 0

private def adjacent {n : ℕ} (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ j.val + 1 = i.val

private instance {n : ℕ} (i j : Fin n) : Decidable (adjacent i j) := by
  unfold adjacent
  infer_instance

private def integralMasked {n : ℕ} (b : Fin n → Option ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if (b i).isSome && (b j).isSome then
      if i = j then
        ((b i |>.getD 0 : ℤ) - (endpointDiscount i : ℤ)) *
          (if i.val % 2 = 0 then 1 else 2)
      else if adjacent i j then 2 else 0
    else 0

private noncomputable def scale {n : ℕ} (i : Fin n) : ℝ :=
  if i.val % 2 = 0 then 1 else Real.sqrt 2

private theorem scale_ne_zero {n : ℕ} (i : Fin n) : scale i ≠ 0 := by
  unfold scale
  split
  · norm_num
  · exact ne_of_gt (Real.sqrt_pos.2 (by norm_num))

private theorem scaled_eq {n : ℕ} (b : Fin n → Option ℕ) :
    (Matrix.diagonal scale)ᵀ * (SignatureBox.masked b) * Matrix.diagonal scale =
      (integralMasked b).map (Int.castRingHom ℝ) := by
  ext i j
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.map_apply]
  change scale i * (SignatureBox.masked b) i j * scale j = ((integralMasked b i j : ℤ) : ℝ)
  have hr : Real.sqrt (2 : ℝ) * Real.sqrt 2 = 2 := by
    rw [← pow_two, Real.sq_sqrt (by norm_num)]
  simp only [SignatureBox.masked, signatureDual, integralMasked, Matrix.of_apply, adjacent]
  split
  · split
    · subst j
      have hd : (discount i : ℝ) = (endpointDiscount i : ℝ) := by
        simp [discount, endpointDiscount]
      rw [hd]
      simp only [scale]
      split <;> rename_i h
      · simp
      · push_cast
        calc
          _ = Real.sqrt 2 * Real.sqrt 2 *
              ((↑((b i).getD 0) : ℝ) - ↑(endpointDiscount i)) := by ring
          _ = _ := by rw [hr, mul_comm]
    · split <;> rename_i h
      · have ha : ¬ (i.val % 2 = 0 ↔ j.val % 2 = 0) := by omega
        by_cases hi : i.val % 2 = 0
        · have hj : j.val % 2 ≠ 0 := by omega
          simp [scale, hi, hj, hr]
        · have hj : j.val % 2 = 0 := by omega
          simp [scale, hi, hj, hr]
      · simp
  · simp

/-- Check the elimination certificate and read out the three signs of the full-size form. -/
def maskedInertia {n : ℕ} (b : SignatureBox n) (c : IntegralWitness) : Option (ℕ × ℕ × ℕ) :=
  if c.check (integralMasked b) then
    let p := signCount (fun r => decide (0 < r)) (c.diagonal : Fin n → ℤ)
    let q := signCount (fun r => decide (r < 0)) (c.diagonal : Fin n → ℤ)
    some (p, q, n - (p + q))
  else none

theorem maskedInertia_sound {n : ℕ} {b : SignatureBox n} {c : IntegralWitness} {p q z : ℕ}
    (h : maskedInertia b c = some (p, q, z)) :
    sigPos (SignatureBox.masked b).toQuadraticForm' = p ∧
    sigNeg (SignatureBox.masked b).toQuadraticForm' = q ∧
    Module.finrank ℝ (SignatureBox.masked b).toQuadraticForm'.radical = z := by
  unfold maskedInertia at h
  split at h <;> rename_i hc
  · let S : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal scale
    let T : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal fun i => (scale i)⁻¹
    have hST : S * T = 1 := by
      dsimp [S, T]
      rw [Matrix.diagonal_mul_diagonal]
      simp [scale_ne_zero, Matrix.diagonal_one]
    have hTS : T * S = 1 := by
      dsimp [S, T]
      rw [Matrix.diagonal_mul_diagonal]
      simp [scale_ne_zero, Matrix.diagonal_one]
    obtain ⟨e⟩ := equivalent_of_congruence hST hTS (scaled_eq b)
    obtain ⟨f⟩ := IntegralWitness.sound hc
    have hcount := inertia_of_equivalent ⟨e.trans f⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    exact hcount
  · simp at h

end ThresholdDistance.SignatureCertificate

namespace ThresholdDistance.SignatureCertificate

open QuadraticForm QuadraticMap

/-- Read a list as coordinates of a given dimension. The checker verifies the length. -/
def coordinates {α : Type} [Inhabited α] (n : ℕ) (row : List α) : Fin n → α :=
  fun i => row[i.val]?.getD default

private theorem ofFn_coordinates {α : Type} [Inhabited α] {n : ℕ} {row : List α}
    (h : row.length = n) : List.ofFn (coordinates n row) = row := by
  subst n
  calc
    List.ofFn (coordinates row.length row) = List.ofFn row.get := by
      congr 1
      funext i
      simp [coordinates, List.get_eq_getElem]
    _ = row := List.ofFn_get row

private theorem below_ofFn {α : Type} (le : α → α → Bool) {n : ℕ} (x y : Fin n → α) :
    Below le (List.ofFn x) (List.ofFn y) = true ↔ ∀ i, le (x i) (y i) = true := by
  induction n with
  | zero => simp [Below]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Below, Bool.and_eq_true, ih]
    exact ⟨fun h i => Fin.cases h.1 (fun j => h.2 j) i,
      fun h => ⟨h 0, fun j => h j.succ⟩⟩

private theorem dominates_ofFn {n : ℕ} (x m : Fin n → ℕ) :
    Dominates (List.ofFn x) (List.ofFn m) ↔ m ≤ x := by
  change Dominates (List.ofFn x) (List.ofFn m) ↔ ∀ i, m i ≤ x i
  simpa only [Dominates, decide_eq_true_eq] using
    (below_ofFn (fun a b : ℕ => decide (a ≤ b)) m x)

private theorem contains_ofFn {n : ℕ} (x : Fin n → ℕ) (b : SignatureBox n) :
    InBox (List.ofFn x) (List.ofFn b) ↔ SignatureBox.Contains b x := by
  rw [InBox, List.map_ofFn, below_ofFn, SignatureBox.Contains]
  constructor
  · intro h i t ht
    simpa [ht, boundLE] using h i
  · intro h i
    cases hi : b i with
    | none => simp [boundLE]
    | some t => simpa [hi, boundLE] using h i t hi

private def missing {n : ℕ} (b : SignatureBox n) : ℕ :=
  (List.ofFn fun i => if (b i).isNone then 1 else 0).sum

private theorem missing_eq {n : ℕ} (b : SignatureBox n) :
    missing b = SignatureBox.unboundedCount b := by
  simp only [missing, SignatureBox.unboundedCount, List.sum_ofFn, Fintype.card_subtype,
    Finset.card_filter]

private theorem masked_some {n : ℕ} (x : Fin n → ℕ) :
    SignatureBox.masked (fun i => some (x i)) = signatureDual x := by
  ext i j
  rfl

abbrev GeneratorWitnesses := List (Signature × IntegralWitness)
abbrev BoxWitnesses := List (Box × IntegralWitness)

def generatorCheck (n positive negative : ℕ) (entry : Signature × IntegralWitness) :
    Bool :=
  decide (entry.1.length = n) &&
  entry.1.all (fun a => decide (0 < a)) &&
  decide (maskedInertia (fun i => some (coordinates n entry.1 i)) entry.2 =
    some (positive, negative, n - (positive + negative)))

def boxCheck (n upper : ℕ) (entry : Box × IntegralWitness) : Bool :=
  let b := coordinates n entry.1
  decide (entry.1.length = n) &&
  match maskedInertia b entry.2 with
  | none => false
  | some (p, _, _) => decide (missing b + p ≤ upper)

/-- Check the tables, exact generator inertia, and the uniform complement bounds. -/
def check (n positive negative : ℕ) (generators : GeneratorWitnesses) (boxes : BoxWitnesses) :
    Bool :=
  antichain (generators.map Prod.fst) &&
  sameCover (complement n (generators.map Prod.fst)) (boxes.map Prod.fst) &&
  generators.all (generatorCheck n positive negative) &&
  boxes.all (boxCheck n (positive - 1))

/-- Consequences of the checked data, ready for the graph-to-dual theorem. -/
structure Verified (n positive negative : ℕ) (generators : List (Fin n → ℕ))
    (boxes : List (SignatureBox n)) : Prop where
  antichain : generators.Pairwise (fun a b => ¬ a ≤ b ∧ ¬ b ≤ a)
  positive_sizes : ∀ m ∈ generators, ∀ i, 0 < m i
  inertia : ∀ m ∈ generators,
    sigPos (signatureDual m).toQuadraticForm' = positive ∧
    sigNeg (signatureDual m).toQuadraticForm' = negative ∧
    Module.finrank ℝ (signatureDual m).toQuadraticForm'.radical = n - (positive + negative)
  box_bounds : ∀ b ∈ boxes,
    SignatureBox.unboundedCount b + sigPos (SignatureBox.principal b).toQuadraticForm' ≤ positive - 1
  cover : ∀ x, (∀ i, 0 < x i) → (¬ ∃ m ∈ generators, m ≤ x) →
    ∃ b ∈ boxes, SignatureBox.Contains b x

theorem check_sound {n positive negative : ℕ} {gs : GeneratorWitnesses} {bs : BoxWitnesses}
    (h : check n positive negative gs bs = true) :
    Verified n positive negative ((gs.map Prod.fst).map (coordinates n))
      ((bs.map Prod.fst).map (coordinates n)) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, generatorCheck, boxCheck, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨ha, hc⟩, hg⟩, hb⟩
  have hlen : ∀ m ∈ gs.map Prod.fst, m.length = n := by
    rintro m hm
    obtain ⟨g, hg', rfl⟩ := List.mem_map.mp hm
    exact (hg g hg').1.1
  have blen : ∀ b ∈ bs.map Prod.fst, b.length = n := by
    rintro b hm
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    exact (hb s hs).1
  constructor
  · rw [List.pairwise_map]
    apply (antichain_sound ha).imp_of_mem
    intro a b hma hmb hab
    have hfa := ofFn_coordinates (hlen a hma)
    have hfb := ofFn_coordinates (hlen b hmb)
    rw [← dominates_ofFn, ← dominates_ofFn, hfa, hfb]
    exact hab.symm
  · rintro m hm i
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp hs
    have hp := (hg g hmem).1.2
    have hi : coordinates n g.1 i ∈ List.ofFn (coordinates n g.1) :=
      List.mem_ofFn.mpr ⟨i, rfl⟩
    rw [ofFn_coordinates (hg g hmem).1.1] at hi
    exact hp _ hi
  · rintro m hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨g, hmem, rfl⟩ := List.mem_map.mp ha
    have hform := maskedInertia_sound (hg g hmem).2
    rw [masked_some] at hform
    exact hform
  · rintro b hm
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    obtain ⟨s, hmem, rfl⟩ := List.mem_map.mp ha
    have hrow := (hb s hmem).2
    cases he : maskedInertia (coordinates n s.1) s.2 with
    | none => simp [he] at hrow
    | some v =>
      obtain ⟨p, q, z⟩ := v
      have hi := (maskedInertia_sound he).1
      rw [SignatureBox.sigPos_masked_eq_principal] at hi
      simpa only [he, decide_eq_true_eq, missing_eq, hi] using hrow
  · intro x hp hmiss
    have hnot : ¬ ∃ m ∈ gs.map Prod.fst, Dominates (List.ofFn x) m := by
      rintro ⟨m, hm, hxm⟩
      apply hmiss
      refine ⟨coordinates n m, List.mem_map_of_mem hm, ?_⟩
      rwa [← dominates_ofFn, ofFn_coordinates (hlen m hm)]
    have hpos : ∀ t ∈ List.ofFn x, 0 < t := by
      intro t ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      exact hp i
    have hc' := (complement_spec (List.length_ofFn) hpos hlen).mpr hnot
    obtain ⟨b, hmem, hxb⟩ := (sameCover_sound hc _).mp hc'
    refine ⟨coordinates n b, List.mem_map_of_mem hmem, ?_⟩
    rwa [← contains_ofFn, ofFn_coordinates (blen b hmem)]

end ThresholdDistance.SignatureCertificate
