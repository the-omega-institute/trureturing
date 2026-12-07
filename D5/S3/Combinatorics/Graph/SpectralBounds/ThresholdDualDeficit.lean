/- GID: D5/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpectralBounds/ThresholdDualDeficit
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Separated nonpositive directions bound the deficit of a tridiagonal form. -/
/- proof_shape: content
   escape_witness: A positive-pivot prefix has deficit at most two with two sharp pivot bounds.
   admission_basis: escape-witness
   Direct frozen dependencies: [] -/
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt

open Matrix
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace ThresholdDistance

/-- The running deficit and the most recent positive elimination pivot. -/
private def PivotInvariant (weight : ℤ) (pivot : ℝ) : Prop :=
  weight ≤ 2 ∧ (weight = 2 → pivot ≤ 1) ∧ (weight = 1 → pivot ≤ 2)

private theorem pivotInvariant_start (diagonal : ℤ) (h : 0 < diagonal) :
    PivotInvariant (3 - diagonal) (diagonal : ℝ) := by
  constructor
  · omega
  constructor
  · intro hw
    have : diagonal = 1 := by omega
    simp [this]
  · intro hw
    have : diagonal = 2 := by omega
    simp [this]

private theorem pivotInvariant_advance {weight diagonal : ℤ} {pivot : ℝ}
    (h : PivotInvariant weight pivot) (hp : 0 < pivot)
    (hn : 0 < (diagonal : ℝ) - 2 / pivot) :
    PivotInvariant (weight + (3 - diagonal)) ((diagonal : ℝ) - 2 / pivot) := by
  obtain ⟨hw, hw₂, hw₁⟩ := h
  have htwo : 0 < (2 : ℝ) / pivot := div_pos (by norm_num) hp
  have hd : 0 < diagonal := by exact_mod_cast (show 0 < (diagonal : ℝ) by linarith)
  rcases eq_or_lt_of_le hw with rfl | hweight
  · have hratio : (2 : ℝ) ≤ 2 / pivot := (le_div_iff₀ hp).2 (by linarith [hw₂ rfl])
    have hd' : 2 < diagonal := by exact_mod_cast (show 2 < (diagonal : ℝ) by linarith)
    refine ⟨by omega, ?_, ?_⟩
    · intro he
      have : diagonal = 3 := by omega
      rw [this]
      push_cast
      linarith
    · intro he
      have : diagonal = 4 := by omega
      rw [this]
      push_cast
      linarith
  · rcases eq_or_lt_of_le (show weight ≤ 1 by omega) with rfl | hweight'
    · have hratio : (1 : ℝ) ≤ 2 / pivot := (le_div_iff₀ hp).2 (by linarith [hw₁ rfl])
      have hd' : 1 < diagonal := by exact_mod_cast (show 1 < (diagonal : ℝ) by linarith)
      refine ⟨by omega, ?_, ?_⟩
      · intro he
        have : diagonal = 2 := by omega
        rw [this]
        push_cast
        linarith
      · intro he
        have : diagonal = 3 := by omega
        rw [this]
        push_cast
        linarith
    · refine ⟨by omega, ?_, ?_⟩
      · intro he
        have : diagonal = 1 := by omega
        rw [this]
        push_cast
        linarith
      · intro he
        have hbound : diagonal ≤ 2 := by omega
        have : (diagonal : ℝ) ≤ 2 := by exact_mod_cast hbound
        linarith

/-- The part of the tridiagonal quadratic form beyond the first diagonal entry. -/
private def tailEnergy (edge : ℝ) : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | diagonal :: rest, x =>
      2 * edge * x 0 * x 1 + diagonal * (x 1)^2 +
        tailEnergy edge rest (fun i => x (i + 1))

private def energy (edge pivot : ℝ) (rest : List ℤ) (x : ℕ → ℝ) : ℝ :=
  pivot * (x 0)^2 + tailEnergy edge rest x

/-- The first nonpositive pivot terminates a block. -/
private inductive PivotCut : ℝ → List ℤ → Prop
  | stop {pivot : ℝ} (h : pivot ≤ 0) : PivotCut pivot []
  | advance {pivot : ℝ} {diagonal : ℤ} {rest : List ℤ} (h : 0 < pivot)
      (hrest : PivotCut ((diagonal : ℝ) - 2 / pivot) rest) :
      PivotCut pivot (diagonal :: rest)

private noncomputable def prependElimination (edge pivot : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => -edge / pivot * x 0
  | i + 1 => x i

private theorem energy_prependElimination {edge pivot : ℝ} {diagonal : ℤ}
    {rest : List ℤ} (he : edge ^ 2 = 2) (hp : 0 < pivot) (x : ℕ → ℝ) :
    energy edge pivot (diagonal :: rest) (prependElimination edge pivot x) =
      energy edge ((diagonal : ℝ) - 2 / pivot) rest x := by
  unfold energy
  rw [tailEnergy]
  change pivot * (-edge / pivot * x 0)^2 +
      (2 * edge * (-edge / pivot * x 0) * x 0 + diagonal * (x 0)^2 +
        tailEnergy edge rest x) =
    ((diagonal : ℝ) - 2 / pivot) * (x 0)^2 + tailEnergy edge rest x
  field_simp [ne_of_gt hp]
  rw [he]
  ring

/-- A cut has a nonpositive direction whose last coordinate is one. -/
private theorem PivotCut.nonpositive_direction {edge pivot : ℝ} {rest : List ℤ}
    (he : edge ^ 2 = 2) (h : PivotCut pivot rest) :
    ∃ x : ℕ → ℝ, x rest.length = 1 ∧
      (∀ i, rest.length < i → x i = 0) ∧ energy edge pivot rest x ≤ 0 := by
  induction h with
  | stop h =>
    refine ⟨fun i => if i = 0 then 1 else 0, rfl, ?_, ?_⟩
    · intro i hi
      have hi0 : i ≠ 0 := by simpa using Nat.ne_of_gt hi
      simp [hi0]
    · simpa [energy, tailEnergy] using h
  | @advance pivot diagonal rest hp _ ih =>
    obtain ⟨x, hlast, hsupp, hx⟩ := ih
    refine ⟨prependElimination edge pivot x, hlast, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ j =>
        exact hsupp j (by simp at hi; omega)
    · rw [energy_prependElimination he hp]
      exact hx

def deficit : List ℤ → ℤ
  | [] => 0
  | a :: rest => (3 - a) + deficit rest

@[simp] theorem deficit_append (xs ys : List ℤ) :
    deficit (xs ++ ys) = deficit xs + deficit ys := by
  induction xs with
  | nil => simp [deficit]
  | cons a xs ih => simp [deficit, ih, Int.add_assoc]

private theorem scan (entries : List ℤ) {weight : ℤ} {pivot : ℝ}
    (hi : PivotInvariant weight pivot) (hp : 0 < pivot) :
    weight + deficit entries ≤ 2 ∨
      ∃ body cut tail, entries = body ++ cut :: tail ∧
        PivotCut pivot (body ++ [cut]) ∧ weight + deficit body ≤ 2 := by
  induction entries generalizing weight pivot with
  | nil => exact Or.inl (by simpa [deficit] using hi.1)
  | cons a rest ih =>
    by_cases ha : 0 < (a : ℝ) - 2 / pivot
    · rcases ih (pivotInvariant_advance hi hp ha) ha with h | ⟨body, cut, tail, hr, hc, hw⟩
      · left
        simp only [deficit]
        omega
      · refine Or.inr ⟨a :: body, cut, tail, ?_, PivotCut.advance hp hc, ?_⟩
        · simpa using congrArg (List.cons a) hr
        · simp only [deficit]
          omega
    · exact Or.inr ⟨[], a, rest, rfl, PivotCut.advance hp (PivotCut.stop (le_of_not_gt ha)),
        by simpa [deficit] using hi.1⟩

/-- Successive pivot-cut blocks are separated by a coordinate excluded from both. -/
private inductive SeparatedCuts : List ℤ → ℕ → Prop
  | zero (entries : List ℤ) : SeparatedCuts entries 0
  | last {a : ℤ} {block : List ℤ} (h : PivotCut (a : ℝ) block) :
      SeparatedCuts (a :: block) 1
  | cons {a gap : ℤ} {block tail : List ℤ} {count : ℕ} (h : PivotCut (a : ℝ) block)
      (next : SeparatedCuts tail count) :
      SeparatedCuts ((a :: block) ++ gap :: tail) (count + 1)

/-- Every entry is positive except that the final entry may be as small as -1. -/
def RightBoundary (entries : List ℤ) : Prop :=
  (∀ a ∈ entries, -1 ≤ a) ∧
    ∀ (pre : List ℤ) (a : ℤ) (post : List ℤ),
      post ≠ [] → entries = pre ++ a :: post → 1 ≤ a

private theorem rightBoundary_suffix {pre tail : List ℤ} (h : RightBoundary (pre ++ tail)) :
    RightBoundary tail := by
  refine ⟨fun a ha => h.1 a (List.mem_append_right pre ha), ?_⟩
  intro before a after hn he
  exact h.2 (pre ++ before) a after hn (by rw [he, List.append_assoc])

/-- The two endpoint discounts leave a total allowance of two beyond six per cut. -/
private theorem separated_cuts (entries : List ℤ)
    (hbound : ∀ a ∈ entries, -1 ≤ a)
    (hrest : RightBoundary entries.tail) :
    ∃ count, SeparatedCuts entries count ∧ deficit entries ≤ 6 * (count : ℤ) + 2 := by
  induction entries using (measure (fun xs : List ℤ => xs.length)).wf.induction with
  | h entries ih =>
    cases entries with
    | nil => exact ⟨0, .zero [], by simp [deficit]⟩
    | cons a rest =>
      have ha : -1 ≤ a := hbound a (by simp)
      change RightBoundary rest at hrest
      have finish (block tail : List ℤ) (hr : rest = block ++ tail) (hc : PivotCut (a : ℝ) block)
          (ht : deficit (a :: block) ≤ 6) (hn : tail ≠ [] → deficit (a :: block) ≤ 4) :
          ∃ count, SeparatedCuts (a :: rest) count ∧
            deficit (a :: rest) ≤ 6 * (count : ℤ) + 2 := by
        cases tail with
        | nil =>
          simp only [List.append_nil] at hr
          subst rest
          exact ⟨1, .last hc, by omega⟩
        | cons gap remainder =>
          have hcut := hn (List.cons_ne_nil _ _)
          have hg := hrest.1 gap (by simp [hr])
          have he : a :: rest = (a :: block) ++ gap :: remainder := by rw [hr]; rfl
          cases remainder with
          | nil =>
            refine ⟨1, he ▸ SeparatedCuts.cons hc (.zero []), ?_⟩
            rw [he, deficit_append]
            change deficit (a :: block) + (3 - gap + 0) ≤ 8
            omega
          | cons b after =>
            have hg' : 1 ≤ gap := hrest.2 block gap (b :: after) (by simp) hr
            have hR : RightBoundary (b :: after) := by
              apply rightBoundary_suffix (pre := block ++ [gap])
              simpa [List.append_assoc, ← hr] using hrest
            have hRb : ∀ c ∈ b :: after, -1 ≤ c := hR.1
            have hRafter : RightBoundary (b :: after).tail :=
              rightBoundary_suffix (pre := [b]) hR
            have hlen : (b :: after).length < (a :: rest).length := by
              simp [hr]
              omega
            obtain ⟨count, hsep, hcost⟩ := ih (b :: after) hlen hRb hRafter
            refine ⟨count + 1, he ▸ SeparatedCuts.cons hc hsep, ?_⟩
            rw [he, deficit_append]
            change deficit (a :: block) + (3 - gap + deficit (b :: after)) ≤ _
            push_cast
            omega
      by_cases hap : 0 < a
      · rcases scan rest (pivotInvariant_start a hap) (by exact_mod_cast hap) with
          hcost | ⟨body, cut, tail, hr, hc, hw⟩
        · exact ⟨0, .zero _, by simpa [deficit] using hcost⟩
        · have hblock : deficit (a :: (body ++ [cut])) =
              (3 - a + deficit body) + (3 - cut) := by simp [deficit, Int.add_assoc]
          have hl : -1 ≤ cut := hrest.1 cut (by simp [hr])
          apply finish (body ++ [cut]) tail
          · simpa [List.append_assoc] using hr
          · exact hc
          · omega
          · intro hne
            have hpos := hrest.2 body cut tail hne hr
            omega
      · apply finish [] rest rfl (PivotCut.stop (by exact_mod_cast le_of_not_gt hap))
        · simp [deficit]
          omega
        · intro _
          simp [deficit]
          omega

/-- The quadratic form includes the outgoing edge of the last coordinate.
Vectors supported by the list have zero value at that edge's other endpoint. -/
private def blockForm (edge : ℝ) : List ℤ → (ℕ → ℝ) → ℝ
  | [], _ => 0
  | a :: tail, x =>
      (a : ℝ) * (x 0)^2 + 2 * edge * x 0 * x 1 +
        blockForm edge tail (fun i => x (i + 1))

private theorem blockForm_append (edge : ℝ) (a b : List ℤ) (x : ℕ → ℝ) :
    blockForm edge (a ++ b) x =
      blockForm edge a x + blockForm edge b (fun i => x (i + a.length)) := by
  induction a generalizing x with
  | nil => simp [blockForm]
  | cons d a ih =>
    simp only [List.cons_append, List.length_cons, blockForm]
    rw [ih]
    simp only [add_assoc]

private theorem blockForm_congr (edge : ℝ) (a : List ℤ) {x y : ℕ → ℝ}
    (h : ∀ i ≤ a.length, x i = y i) :
    blockForm edge a x = blockForm edge a y := by
  induction a generalizing x y with
  | nil => rfl
  | cons d a ih =>
    rw [blockForm, blockForm, h 0 (by simp), h 1 (by simp)]
    rw [ih (fun i hi => h (i + 1) (by simpa using hi))]

private theorem blockForm_smul (edge : ℝ) (a : List ℤ) (x : ℕ → ℝ) (s : ℝ) :
    blockForm edge a (fun i => s * x i) = s^2 * blockForm edge a x := by
  induction a generalizing x with
  | nil => simp [blockForm]
  | cons d a ih =>
    simp only [blockForm, ih]
    ring

private theorem blockForm_eq_energy (edge : ℝ) (d : ℤ) (rest : List ℤ) (x : ℕ → ℝ) :
    blockForm edge (d :: rest) x = energy edge d rest x +
      2 * edge * x rest.length * x (rest.length + 1) := by
  induction rest generalizing d x with
  | nil => simp [blockForm, energy, tailEnergy]
  | cons a rest ih =>
    unfold energy
    rw [tailEnergy, blockForm, ih]
    simp only [energy, List.length_cons, Nat.add_assoc]
    ring

private theorem blockForm_gap (edge : ℝ) (block tail : List ℤ) (gap : ℤ)
    (x : ℕ → ℝ) (h : x block.length = 0) :
    blockForm edge (block ++ gap :: tail) x =
      blockForm edge block x + blockForm edge tail (fun i => x (i + (block.length + 1))) := by
  rw [blockForm_append, blockForm]
  simp [h, Nat.add_left_comm, Nat.add_comm]

private def extend (block : List ℤ) (x y : ℕ → ℝ) (s : ℝ) (i : ℕ) : ℝ :=
  if i < block.length then s * x i
  else if i = block.length then 0
  else y (i - (block.length + 1))

private theorem extend_prefix {block : List ℤ} {x y : ℕ → ℝ} {s : ℝ}
    (hx : x block.length = 0) (i : ℕ) (hi : i ≤ block.length) :
    extend block x y s i = s * x i := by
  rcases lt_or_eq_of_le hi with h | rfl
  · simp [extend, h]
  · simp [extend, hx]

private theorem extend_suffix (block : List ℤ) (x y : ℕ → ℝ) (s : ℝ) (i : ℕ) :
    extend block x y s (i + (block.length + 1)) = y i := by
  have hn : ¬i + (block.length + 1) < block.length := by omega
  have he : i + (block.length + 1) ≠ block.length := by omega
  simp [extend, hn, he]

private def coefficientTail {n : ℕ} (c : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => c i.succ

private def extendLinear {r : ℕ} (block : List ℤ) (x : ℕ → ℝ)
    (F : (Fin r → ℝ) →ₗ[ℝ] (ℕ → ℝ)) : (Fin (r + 1) → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun c := extend block x (F (coefficientTail c)) (c 0)
  map_add' c d := by
    have he : coefficientTail (c + d) = coefficientTail c + coefficientTail d := rfl
    funext i
    simp only [extend, he, map_add, Pi.add_apply]
    split
    · ring
    · split <;> simp
  map_smul' s c := by
    have he : coefficientTail (s • c) = s • coefficientTail c := rfl
    funext i
    simp only [extend, he, map_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split
    · ring
    · split <;> simp

private theorem extendLinear_injective {r : ℕ} {d : ℤ} {rest : List ℤ} {x : ℕ → ℝ}
    (hlast : x rest.length = 1) {F : (Fin r → ℝ) →ₗ[ℝ] (ℕ → ℝ)}
    (hF : Function.Injective F) :
    Function.Injective (extendLinear (d :: rest) x F) := by
  intro a b hab
  have hlt : rest.length < (d :: rest).length := by simp
  have hzero : a 0 = b 0 := by
    have h := congrFun hab rest.length
    change extend (d :: rest) x (F (coefficientTail a)) (a 0) rest.length =
      extend (d :: rest) x (F (coefficientTail b)) (b 0) rest.length at h
    simpa [extend, hlt, hlast] using h
  have htail : coefficientTail a = coefficientTail b := by
    apply hF
    funext i
    have h := congrFun hab (i + ((d :: rest).length + 1))
    simpa only [extendLinear, LinearMap.coe_mk, AddHom.coe_mk, extend_suffix] using h
  funext i
  refine Fin.cases hzero (fun j => congrFun htail j) i

/-- A separated family of cuts embeds a coefficient vector injectively into the
nonpositive cone of the quadratic form. -/
private theorem SeparatedCuts.nonpositive_subspace {edge : ℝ} (he : edge ^ 2 = 2)
    {entries : List ℤ} {r : ℕ} (h : SeparatedCuts entries r) :
    ∃ F : (Fin r → ℝ) →ₗ[ℝ] (ℕ → ℝ), Function.Injective F ∧
      (∀ c i, entries.length ≤ i → F c i = 0) ∧
      (∀ c, blockForm edge entries (F c) ≤ 0) := by
  induction h with
  | zero entries =>
    exact ⟨0, fun _ _ _ => Subsingleton.elim _ _, by simp, by
      intro c
      have hz (a : List ℤ) : blockForm edge a (fun _ => 0) = 0 := by
        induction a with
        | nil => rfl
        | cons d a ih => simp [blockForm, ih]
      exact (hz entries).le⟩
  | @last d rest cut =>
    obtain ⟨x, hx, hs, hn⟩ := cut.nonpositive_direction he
    let zeroTail : (Fin 0 → ℝ) →ₗ[ℝ] (ℕ → ℝ) := 0
    let F := extendLinear (d :: rest) x zeroTail
    have hx' : x (d :: rest).length = 0 := hs _ (by simp)
    refine ⟨F, extendLinear_injective hx (fun _ _ _ => Subsingleton.elim _ _), ?_, ?_⟩
    · intro c i hi
      have hafter : ¬ i ≤ rest.length := by simpa using hi
      simp [F, extendLinear, extend, hafter, zeroTail]
    · intro c
      have hpre : blockForm edge (d :: rest) (F c) =
          blockForm edge (d :: rest) (fun i => c 0 * x i) :=
        blockForm_congr edge _ (extend_prefix hx')
      rw [hpre, blockForm_smul, blockForm_eq_energy, hs _ (Nat.lt_succ_self _)]
      simp only [mul_zero, add_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn
  | @cons d gap rest tail count cut _ ih =>
    obtain ⟨G, hG, hGs, hGn⟩ := ih
    obtain ⟨x, hx, hs, hn⟩ := cut.nonpositive_direction he
    let block := d :: rest
    let F := extendLinear block x G
    have hx' : x block.length = 0 := hs _ (by simp [block])
    refine ⟨F, extendLinear_injective hx hG, ?_, ?_⟩
    · intro c i hi
      have hlen : block.length + 1 + tail.length ≤ i := by
        simpa [block, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hi
      have hgt : block.length < i := by omega
      have hd : tail.length ≤ i - (block.length + 1) := by omega
      simp [F, extendLinear, extend, Nat.not_lt_of_ge hgt.le, hgt.ne', hGs _ _ hd]
    · intro c
      change blockForm edge (block ++ gap :: tail) (F c) ≤ 0
      have hgap : F c block.length = 0 := by simp [F, extendLinear, extend]
      rw [blockForm_gap edge block tail gap (F c) hgap]
      have hp : blockForm edge block (F c) =
          blockForm edge block (fun i => c 0 * x i) :=
        blockForm_congr edge _ (extend_prefix hx')
      have ht : (fun i => F c (i + (block.length + 1))) = G (coefficientTail c) := by
        funext i
        exact extend_suffix block x (G (coefficientTail c)) (c 0) i
      rw [hp, ht, blockForm_smul]
      have hc : blockForm edge block x ≤ 0 := by
        simpa [block, blockForm_eq_energy, hs _ (Nat.lt_succ_self _)] using hn
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hc) (hGn _)

private def matrixForm {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ :=
  x ⬝ᵥ (A *ᵥ x)

private theorem diagonal_form {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (x : ι → ℝ) :
    matrixForm A x = ∑ i, hA.eigenvalues i *
      (((star (hA.eigenvectorUnitary : Matrix ι ι ℝ)) *ᵥ x) i)^2 := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := star U
  have htranspose : Uᵀ = V := by
    ext i j
    simp [V, Matrix.star_eq_conjTranspose]
  have hA' : A = U * diagonal hA.eigenvalues * V := by
    conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
    rfl
  unfold matrixForm
  conv_lhs => rw [hA']
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, htranspose]
  unfold dotProduct
  simp only [mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem positive_count_add_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {r : ℕ}
    (F : (Fin r → ℝ) →ₗ[ℝ] (ι → ℝ)) (hF : Function.Injective F)
    (hn : ∀ x, matrixForm A (F x) ≤ 0) :
    (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card + r ≤ Fintype.card ι := by
  classical
  let N := {i : ι // ¬ 0 < hA.eigenvalues i}
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let V : Matrix ι ι ℝ := star U
  let project : (Fin r → ℝ) →ₗ[ℝ] (N → ℝ) :=
    { toFun := fun x i => (V *ᵥ F x) i.val
      map_add' := by intro x y; funext i; simp [mulVec_add, Pi.add_apply]
      map_smul' := by intro s x; funext i; simp [mulVec_smul, Pi.smul_apply] }
  have hj : Function.Injective project := by
    apply (injective_iff_map_eq_zero project.toAddMonoidHom).mpr
    intro x hx
    have hcoordinates : V *ᵥ F x = 0 := by
      funext i
      by_cases hp : 0 < hA.eigenvalues i
      · have hall (j : ι) : 0 ≤ hA.eigenvalues j * ((V *ᵥ F x) j)^2 := by
          by_cases h : 0 < hA.eigenvalues j
          · exact mul_nonneg h.le (sq_nonneg _)
          · have hzero : (V *ᵥ F x) j = 0 := congrFun hx ⟨j, h⟩
            simp [hzero]
        have hs : ∑ j, hA.eigenvalues j * ((V *ᵥ F x) j)^2 ≤ 0 := by
          simpa only [diagonal_form hA] using hn x
        have hterm : hA.eigenvalues i * ((V *ᵥ F x) i)^2 ≤ 0 :=
          (Finset.single_le_sum (fun j _ => hall j) (Finset.mem_univ i)).trans hs
        change (V *ᵥ F x) i = 0
        by_contra hne
        exact (not_lt_of_ge hterm) (mul_pos hp (sq_pos_of_ne_zero hne))
      · exact congrFun hx ⟨i, hp⟩
    apply hF
    rw [map_zero]
    have huv : U * V = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    calc
      F x = U *ᵥ (V *ᵥ F x) := by rw [mulVec_mulVec, huv, one_mulVec]
      _ = 0 := by simp [hcoordinates]
  have hdim := LinearMap.finrank_le_finrank_of_injective hj
  have hr : r ≤ Fintype.card N := by simpa [Module.finrank_pi_fintype] using hdim
  have hc := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i => 0 < hA.eigenvalues i)
  change r ≤ Fintype.card {i : ι // ¬ 0 < hA.eigenvalues i} at hr
  rw [Fintype.card_subtype] at hr
  simp only [Finset.card_univ] at hc
  omega

private def restrict (length : ℕ) : (ℕ → ℝ) →ₗ[ℝ] (Fin length → ℝ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- For any Hermitian realization of the tridiagonal form, the deficit is at most
six times the size of its nonpositive spectral part, plus two. -/
private theorem spectral_deficit {edge : ℝ} (he : edge ^ 2 = 2) (entries : List ℤ)
    (hbound : ∀ a ∈ entries, -1 ≤ a) (hrest : RightBoundary entries.tail)
    {A : Matrix (Fin entries.length) (Fin entries.length) ℝ} (hA : A.IsHermitian)
    (hform : ∀ x : ℕ → ℝ, (∀ i, entries.length ≤ i → x i = 0) →
      matrixForm A (restrict entries.length x) = blockForm edge entries x) :
    deficit entries ≤ 6 * ((entries.length -
      (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card : ℕ) : ℤ) + 2 := by
  obtain ⟨r, hc, hw⟩ := separated_cuts entries hbound hrest
  obtain ⟨F, hF, hFs, hFn⟩ := hc.nonpositive_subspace he
  let G := (restrict entries.length).comp F
  have hG : Function.Injective G := by
    intro x y hxy
    apply hF
    funext i
    by_cases hi : i < entries.length
    · exact congrFun hxy ⟨i, hi⟩
    · rw [hFs _ _ (le_of_not_gt hi), hFs _ _ (le_of_not_gt hi)]
  have hGn (x) : matrixForm A (G x) ≤ 0 := by
    change matrixForm A (restrict entries.length (F x)) ≤ 0
    rw [hform _ (hFs x)]
    exact hFn x
  have hindex := positive_count_add_le hA G hG hGn
  simp only [Fintype.card_fin] at hindex
  have hr : (r : ℤ) ≤ ((entries.length -
      (Finset.univ.filter (fun i => 0 < hA.eigenvalues i)).card : ℕ) : ℤ) := by omega
  omega

noncomputable def tridiagonal (edge : ℝ) (entries : List ℤ) :
    Matrix (Fin entries.length) (Fin entries.length) ℝ :=
  fun i j => if i = j then (entries.get i : ℝ)
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then edge else 0

theorem tridiagonal_hermitian (edge : ℝ) (entries : List ℤ) :
    (tridiagonal edge entries).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply]
  simp only [star_trivial, tridiagonal]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h, or_comm]

private theorem tridiagonal_tail (edge : ℝ) (d : ℤ) (entries : List ℤ)
    (i j : Fin entries.length) :
    tridiagonal edge (d :: entries) i.succ j.succ =
      tridiagonal edge entries i j := by
  simp [tridiagonal, Fin.succ_inj]

private theorem tridiagonal_first (edge : ℝ) (d : ℤ) (entries : List ℤ)
    (j : Fin entries.length) :
    tridiagonal edge (d :: entries) 0 j.succ = if j.val = 0 then edge else 0 := by
  have hn : (0 : Fin (entries.length + 1)) ≠ j.succ := by intro h; have := congrArg Fin.val h; simp at this
  change tridiagonal edge (d :: entries) ⟨0, by simp⟩ j.succ = _
  change (if (0 : Fin (entries.length + 1)) = j.succ then _ else _) = _
  rw [ite_eq_right hn]
  simp [eq_comm]

private theorem tridiagonal_first_sum (edge : ℝ) (d : ℤ) (entries : List ℤ)
    (x : ℕ → ℝ) (hx : ∀ i, (d :: entries).length ≤ i → x i = 0) :
    (∑ j : Fin entries.length, tridiagonal edge (d :: entries) 0 j.succ *
      x j.succ.val) = edge * x 1 := by
  simp only [tridiagonal_first]
  cases entries with
  | nil => simp [hx 1 (by simp)]
  | cons a entries =>
    refine (Fin.sum_univ_succ (fun j : Fin (entries.length + 1) =>
      (if j.val = 0 then edge else 0) * x j.succ.val)).trans ?_
    have hsum : (∑ j : Fin entries.length, (if j.succ.val = 0 then edge else 0) *
        x j.succ.succ.val) = 0 := by simp
    rw [hsum]
    simp

private theorem tridiagonal_form (edge : ℝ) (entries : List ℤ) (x : ℕ → ℝ)
    (hx : ∀ i, entries.length ≤ i → x i = 0) :
    (fun i : Fin entries.length => x i.val) ⬝ᵥ
      ((tridiagonal edge entries) *ᵥ (fun i => x i.val)) = blockForm edge entries x := by
  induction entries generalizing x with
  | nil => simp [dotProduct, blockForm]
  | cons d entries ih =>
    have ht (i : ℕ) (hi : entries.length ≤ i) : x (i + 1) = 0 := hx _ (by simpa using hi)
    have hi := ih (fun i => x (i + 1)) ht
    simp only [dotProduct, mulVec] at hi ⊢
    have hsym (i : Fin entries.length) :
        tridiagonal edge (d :: entries) i.succ 0 =
          tridiagonal edge (d :: entries) 0 i.succ := by
      have h := congr_fun (congr_fun (tridiagonal_hermitian edge (d :: entries)) 0) i.succ
      simpa using h
    have h00 : tridiagonal edge (d :: entries) 0 0 = (d : ℝ) := by simp [tridiagonal]
    refine (Fin.sum_univ_succ (fun i : Fin (entries.length + 1) =>
      x i.val * ∑ j : Fin (entries.length + 1), tridiagonal edge (d :: entries) i j *
        x j.val)).trans ?_
    have hrow (i : Fin (entries.length + 1)) :
        (∑ j : Fin (entries.length + 1), tridiagonal edge (d :: entries) i j *
          x j.val) = tridiagonal edge (d :: entries) i 0 * x 0 +
          ∑ j : Fin entries.length, tridiagonal edge (d :: entries) i j.succ *
            x j.succ.val := Fin.sum_univ_succ _
    simp_rw [hrow, h00, hsym, tridiagonal_tail,
      mul_add, Finset.sum_add_distrib]
    have hs := tridiagonal_first_sum edge d entries x hx
    rw [hs]
    have hcross : (∑ i : Fin entries.length, x i.succ.val *
        (tridiagonal edge (d :: entries) 0 i.succ * x 0)) =
        (edge * x 1) * x 0 := by
      rw [← hs, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hcross]
    have ht' : (∑ i : Fin entries.length, x i.succ.val *
        ∑ j : Fin entries.length, tridiagonal edge entries i j * x j.succ.val) =
        blockForm edge entries (fun i => x (i + 1)) := hi
    rw [ht', blockForm]
    simp only [Fin.val_zero]
    ring

theorem concrete_spectral_deficit (entries : List ℤ)
    (hbound : ∀ a ∈ entries, -1 ≤ a) (hrest : RightBoundary entries.tail) :
    deficit entries ≤ 6 * ((entries.length -
      (Finset.univ.filter (fun i => 0 <
        (tridiagonal_hermitian (Real.sqrt 2) entries).eigenvalues i)).card : ℕ) : ℤ) + 2 := by
  apply spectral_deficit (edge := Real.sqrt 2) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
    entries hbound hrest (tridiagonal_hermitian _ _)
  intro x hx
  exact tridiagonal_form _ _ x hx

end ThresholdDistance
