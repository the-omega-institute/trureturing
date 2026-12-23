/- GID: D5/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Proportional coloring polynomials match child branches at a bounded palette. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.

reconstruct
proof_shape: content
escape_witness: Proportional child products give a multiset relation on normalized slopes, and their ratio identities give proportionality at the induction palette.
-/

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Localization.FractionRing

section

open scoped BigOperators

namespace D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

open Polynomial

/-- A forest factor after its constant term has been divided out. -/
noncomputable def linearFactor {K : Type*} [Field K] (a : K) : K[X] :=
  1 + C a * X

private theorem linearFactor_ne_zero {K : Type*} [Field K] (a : K) :
    linearFactor a ≠ 0 := by
  intro h
  have := congrArg (eval (0 : K)) h
  simp [linearFactor] at this

private theorem roots_linearFactor {K : Type*} [Field K] {a : K} (ha : a ≠ 0) :
    (linearFactor a).roots = {-a⁻¹} := by
  let u := Units.mk0 a ha
  simpa [linearFactor, u, add_comm] using
    (roots_C_mul_X_add_C_of_IsUnit (1 : K) u)

private theorem roots_product_linearFactor {K : Type*} [Field K] (s : Multiset K)
    (hs : ∀ a ∈ s, a ≠ 0) :
    ((s.map linearFactor).prod).roots = s.map (fun a => -a⁻¹) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      roots_mul (mul_ne_zero (linearFactor_ne_zero a) ?_), roots_linearFactor (hs a (by simp)),
      ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)), Multiset.map_cons,
      Multiset.singleton_add]
    exact Multiset.prod_ne_zero fun h => by
      obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h
      exact linearFactor_ne_zero b hb

/-- Equality of the products matches slopes with all their multiplicities. -/
private theorem slopes_eq_of_product_eq {K : Type*} [Field K] {s t : Multiset K}
    (hs : ∀ a ∈ s, a ≠ 0) (ht : ∀ a ∈ t, a ≠ 0)
    (h : (s.map linearFactor).prod = (t.map linearFactor).prod) : s = t := by
  have he := congrArg roots h
  rw [roots_product_linearFactor s hs, roots_product_linearFactor t ht] at he
  exact (Multiset.map_eq_map (fun _ _ e => inv_injective (neg_injective e))).mp he

section FractionRing
variable {R : Type*} [CommRing R] [IsDomain R]
local notation "K" => FractionRing R
local notation "ι" => algebraMap R K

noncomputable def slope (p b : R) : K := ι b / ι p
noncomputable def splitFactor (p b : R) : R[X] := C p + C b * X

private theorem slope_ne_zero {p b : R} (hp : p ≠ 0) (hb : b ≠ 0) :
    slope p b ≠ 0 :=
  div_ne_zero (by simpa using (IsFractionRing.injective R K).ne hb)
    (by simpa using (IsFractionRing.injective R K).ne hp)

private theorem slope_eq_iff {p b q d : R} (hp : p ≠ 0) (hq : q ≠ 0) :
    slope p b = slope q d ↔ b * q = d * p := by
  have hp' : ι p ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hp
  have hq' : ι q ≠ 0 := by simpa using (IsFractionRing.injective R K).ne hq
  rw [slope, slope, div_eq_div_iff hp' hq', ← map_mul, ← map_mul,
    (IsFractionRing.injective R K).eq_iff]

private theorem map_splitFactor {p b : R} (hp : p ≠ 0) :
    (splitFactor p b).map ι = C (ι p) * linearFactor (slope p b) := by
  have hp' : ι p ≠ 0 := by
    simpa using (IsFractionRing.injective R K).ne hp
  have hcancel : ι p * slope p b = ι b := by
    rw [mul_comm, slope, div_mul_cancel₀ _ hp']
  simp [splitFactor, linearFactor, mul_add, ← mul_assoc, ← C_mul, hcancel]

private theorem product_splitFactor_normalized (s : Multiset (R × R))
    (hs : ∀ a ∈ s, a.1 ≠ 0) :
    ((s.map fun a => splitFactor a.1 a.2).prod).map ι =
      C (ι ((s.map Prod.fst).prod)) *
        (s.map fun a => linearFactor (slope a.1 a.2)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.map_mul]
    rw [map_splitFactor (hs a (by simp)), ih (fun b hb => hs b (Multiset.mem_cons_of_mem hb)),
      map_mul, C_mul]
    ac_rfl

private theorem product_fst_ne_zero (s : Multiset (R × R)) (hs : ∀ a ∈ s, a.1 ≠ 0) :
    (s.map Prod.fst).prod ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨a, ha, hzero⟩ := Multiset.mem_map.mp h
  exact hs a ha hzero

/-- Proportional split forest products force a matching of their descendant ratios. -/
private theorem match_slopes_of_proportional {s t : Multiset (R × R)} {c d : R}
    (hc : c ≠ 0)
    (hs : ∀ a ∈ s, a.1 ≠ 0 ∧ a.2 ≠ 0) (ht : ∀ a ∈ t, a.1 ≠ 0 ∧ a.2 ≠ 0)
    (h : C c * (s.map fun a => splitFactor a.1 a.2).prod =
      C d * (t.map fun a => splitFactor a.1 a.2).prod) :
    (s.map fun a => slope a.1 a.2) = (t.map fun a => slope a.1 a.2) := by
  have hs₀ := fun a ha => (hs a ha).1
  have ht₀ := fun a ha => (ht a ha).1
  have hconst := congrArg (evalRingHom (0 : R)) h
  simp only [map_mul] at hconst
  simp only [coe_evalRingHom, eval_C] at hconst
  have heval (m : Multiset (R × R)) :
      ((m.map fun a => splitFactor a.1 a.2).prod).eval 0 = (m.map Prod.fst).prod := by
    change evalRingHom 0 _ = _
    rw [map_multiset_prod, Multiset.map_map]
    simp [Function.comp_def, splitFactor]
  rw [heval s, heval t] at hconst
  have hmap := congrArg (Polynomial.mapRingHom ι) h
  simp only [map_mul, coe_mapRingHom, map_C] at hmap
  rw [product_splitFactor_normalized s hs₀, product_splitFactor_normalized t ht₀,
    ← mul_assoc, ← mul_assoc, ← C_mul, ← C_mul, ← map_mul, ← map_mul, ← hconst] at hmap
  have hnonzero : C (ι (c * (s.map Prod.fst).prod)) ≠ 0 := by
    rw [C_ne_zero]
    simpa using (IsFractionRing.injective R K).ne (mul_ne_zero hc (product_fst_ne_zero s hs₀))
  have hprod := mul_left_cancel₀ hnonzero hmap
  apply slopes_eq_of_product_eq
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact slope_ne_zero (hs a ha).1 (hs a ha).2
  · intro z hz
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hz
    exact slope_ne_zero (ht a ha).1 (ht a ha).2
  · simpa only [Multiset.map_map, Function.comp_def] using hprod

end FractionRing
end D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

end

section

namespace D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

open MvPolynomial
local notation "A" => fun n : ℕ => MvPolynomial (Fin n) ℚ

abbrev ColorPolynomial := (k : ℕ) → A k

/-- Retain the first k variables and substitute zero for the rest. -/
noncomputable def truncate (k m : ℕ) : A m →+* A k :=
  eval₂Hom C (fun i => if h : i.val < k then X ⟨i.val, h⟩ else 0)

def Stable (P : ColorPolynomial) : Prop :=
  ∀ k m, k ≤ m → truncate k m (P m) = P k

noncomputable def prepend (m : ℕ) : A m →+* A (m + 1) :=
  (rename Fin.succ).toRingHom

def LeastColorRecurrence (P B : ColorPolynomial) : Prop :=
  ∀ m, P (m + 1) = prepend m (P m) + X 0 * prepend m (B m)

/-- `B/P` equality with denominators cleared. -/
def CrossEqual (P B Q D : ColorPolynomial) (m : ℕ) : Prop :=
  B m * Q m = D m * P m

def Proportional (P Q : ColorPolynomial) (m : ℕ) : Prop :=
  ∃ c d : ℚ, c ≠ 0 ∧ d ≠ 0 ∧ C c * P m = C d * Q m

private theorem CrossEqual.restrict {P B Q D : ColorPolynomial} (hP : Stable P) (hB : Stable B)
    (hQ : Stable Q) (hD : Stable D) {k m : ℕ} (hk : k ≤ m)
    (h : CrossEqual P B Q D m) : CrossEqual P B Q D k := by
  simpa only [CrossEqual, map_mul, hP k m hk, hB k m hk, hQ k m hk, hD k m hk]
    using congrArg (truncate k m) h

private theorem prepend_cross {P B Q D : ColorPolynomial} (hP : LeastColorRecurrence P B)
    (hQ : LeastColorRecurrence Q D) {m : ℕ} (h : CrossEqual P B Q D m) :
    P (m + 1) * prepend m (Q m) = Q (m + 1) * prepend m (P m) := by
  have hh := congrArg (prepend m) h
  simp only [map_mul] at hh
  rw [hP, hQ, add_mul, add_mul, mul_assoc, mul_assoc, hh]
  rw [mul_comm (prepend m (P m))]

def tailIndex (n k : ℕ) (i : Fin n) : Fin (n + k) := ⟨k + i.val, by omega⟩

noncomputable def tail (n k : ℕ) : A n →+* A (n + k) :=
  (rename (tailIndex n k)).toRingHom

private theorem tail_injective (n k : ℕ) : Function.Injective (tail n k) :=
  rename_injective _ (fun a b h => Fin.ext (by
    have hh := congrArg Fin.val h
    change k + a.val = k + b.val at hh
    omega))

private theorem tail_zero (n : ℕ) (p : A n) : tail n 0 p = p := by
  change rename (tailIndex n 0) p = p
  have hi : tailIndex n 0 = id := by funext i; ext; simp [tailIndex]
  rw [hi, rename_id_apply]

private theorem tail_succ (n k : ℕ) (p : A n) : tail n (k + 1) p = prepend (n + k) (tail n k p) := by
  change rename (tailIndex n (k + 1)) p = rename Fin.succ (rename (tailIndex n k) p)
  rw [rename_rename]
  have hh : tailIndex n (k + 1) = Fin.succ ∘ tailIndex n k := by
    funext i
    apply Fin.ext
    change k + 1 + i.val = k + i.val + 1
    omega
  rw [hh]

/-- Propagate the ratio one least color at a time. -/
private theorem tail_cross {P B Q D : ColorPolynomial} (hP : LeastColorRecurrence P B)
    (hQ : LeastColorRecurrence Q D) (n k : ℕ)
    (hnz : ∀ j < k, Q (n + j) ≠ 0)
    (hcross : ∀ j < k, CrossEqual P B Q D (n + j)) :
    P (n + k) * tail n k (Q n) = Q (n + k) * tail n k (P n) := by
  induction k with
  | zero => simp only [Nat.add_zero, tail_zero, mul_comm]
  | succ k ih =>
    have hk := ih (fun j hj => hnz j (by omega)) (fun j hj => hcross j (by omega))
    have hh := congrArg (prepend (n + k)) hk
    simp only [map_mul] at hh
    have hs := prepend_cross hP hQ (hcross k (by omega))
    have hn : prepend (n + k) (Q (n + k)) ≠ 0 := by
      have hi : Function.Injective (prepend (n + k)) := rename_injective _ (Fin.succ_injective _)
      simpa only [map_zero] using hi.ne (hnz k (by omega))
    rw [tail_succ, tail_succ]
    apply mul_right_cancel₀ hn
    calc
      _ = (P (n + (k + 1)) * prepend (n + k) (Q (n + k))) *
          prepend (n + k) (tail n k (Q n)) := by ac_rfl
      _ = (Q (n + (k + 1)) * prepend (n + k) (P (n + k))) *
          prepend (n + k) (tail n k (Q n)) := congrArg (fun p => p * prepend (n + k) (tail n k (Q n))) hs
      _ = Q (n + (k + 1)) * (prepend (n + k) (P (n + k)) *
          prepend (n + k) (tail n k (Q n))) := by ac_rfl
      _ = _ := by rw [hh]; ac_rfl

/-- Set the prefix variables to one and leave the tail as variables. -/
noncomputable def fixPrefix (k m : ℕ) : A m →+* A m :=
  eval₂Hom C (fun i => if i.val < k then 1 else X i)

private theorem fixPrefix_tail (n k : ℕ) (p : A n) : fixPrefix k (n + k) (tail n k p) = tail n k p := by
  change eval₂Hom C _ (rename (tailIndex n k) p) = rename (tailIndex n k) p
  rw [eval₂Hom_rename, rename_eq_aeval]
  congr 2
  funext i
  have hi : ¬ (tailIndex n k i).val < k := by simp [tailIndex]
  simp [hi]

private theorem truncate_fixPrefix {k m : ℕ} (p : A m) :
    truncate k m (fixPrefix k m p) = C (eval (fun _ => 1) (truncate k m p)) := by
  have hh : (truncate k m).comp (fixPrefix k m) =
      C.comp ((eval (fun _ : Fin k => (1 : ℚ))).comp (truncate k m)) := by
    apply MvPolynomial.ringHom_ext <;> intro i
    · simp [truncate, fixPrefix]
    · by_cases hi : i.val < k <;> simp [truncate, fixPrefix, hi]
  exact RingHom.congr_fun hh p

/-- A common tail can be canceled before setting its variables to zero. -/
private theorem proportional_of_cross {P B Q D : ColorPolynomial}
    (hP : Stable P) (hB : Stable B) (hQ : Stable Q) (hD : Stable D)
    (hPr : LeastColorRecurrence P B) (hQr : LeastColorRecurrence Q D)
    {n k m : ℕ} (hlen : n + k ≤ m + 1)
    (hnz : ∀ j, n ≤ j → Q j ≠ 0)
    (hP₁ : eval (fun _ => 1) (P k) ≠ 0) (hQ₁ : eval (fun _ => 1) (Q k) ≠ 0)
    (h : CrossEqual P B Q D m) :
    Proportional P Q k := by
  have ht := tail_cross hPr hQr n k (fun j _ => hnz (n + j) (by omega))
    (fun j hj => h.restrict hP hB hQ hD (show n + j ≤ m by omega))
  have hf := congrArg (fixPrefix k (n + k)) ht
  simp only [map_mul, fixPrefix_tail] at hf
  have he :
      P (n + k) * fixPrefix k (n + k) (Q (n + k)) =
      Q (n + k) * fixPrefix k (n + k) (P (n + k)) := by
    have hn : tail n k (Q n) ≠ 0 := by
      simpa only [map_zero] using (tail_injective n k).ne (hnz n le_rfl)
    apply mul_right_cancel₀ hn
    calc
      _ = (P (n + k) * tail n k (Q n)) * fixPrefix k (n + k) (Q (n + k)) := by ac_rfl
      _ = Q (n + k) * (fixPrefix k (n + k) (Q (n + k)) * tail n k (P n)) := by
        rw [ht]
        ac_rfl
      _ = _ := by rw [← hf]; ac_rfl
  have hz := congrArg (truncate k (n + k)) he
  have hle : k ≤ n + k := by omega
  simp only [map_mul, truncate_fixPrefix, hP k (n + k) hle, hQ k (n + k) hle] at hz
  exact ⟨_, _, hQ₁, hP₁, by simpa only [mul_comm] using hz⟩

end D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

end

section

namespace D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

open MvPolynomial
open scoped BigOperators
local notation "A" => fun n : ℕ => MvPolynomial (Fin n) ℚ


/-- The polynomial data and laws used by the induction on tree size. -/
structure ColorSystem (T : Type*) where
  size : T → ℕ
  children : T → Multiset T
  P : T → ColorPolynomial
  positive_size : ∀ t, 0 < size t
  child_lt : ∀ t u, u ∈ children t → size u < size t
  stable : ∀ t, Stable (P t)
  nonzero_at_ones : ∀ t k, size t ≤ k → eval (fun _ => 1) (P t k) ≠ 0

namespace ColorSystem

variable {T S : Type*}

noncomputable def forest (F : T → ColorPolynomial) (s : Multiset T) : ColorPolynomial :=
  fun k => (s.map (fun t => F t k)).prod

noncomputable def B (E : ColorSystem T) (t : T) : ColorPolynomial :=
  forest E.P (E.children t)

def HasLeastColorRecurrence (E : ColorSystem T) : Prop :=
  ∀ t, LeastColorRecurrence (E.P t) (E.B t)

private theorem stable_B (E : ColorSystem T) (t : T) : Stable (E.B t) := by
  intro k m hm
  simp only [B, forest, map_multiset_prod, Multiset.map_map, Function.comp_def, E.stable _ k m hm]

private theorem nonzero_P (E : ColorSystem T) (t : T) {k : ℕ} (hk : E.size t ≤ k) :
    E.P t k ≠ 0 := by
  intro h
  exact E.nonzero_at_ones t k hk (by simp [h])

private theorem nonzero_B (E : ColorSystem T) (t : T) {k : ℕ} (hk : E.size t ≤ k + 1) :
    E.B t k ≠ 0 := by
  apply Multiset.prod_ne_zero
  intro h
  obtain ⟨u, hu, hu0⟩ := Multiset.mem_map.mp h
  have hlt := E.child_lt t u hu
  exact E.nonzero_P u (by omega) hu0

private theorem children_eq_zero_of_size_le_one (E : ColorSystem T) (t : T)
    (ht : E.size t ≤ 1) : E.children t = 0 := by
  apply Multiset.eq_zero_of_forall_notMem
  intro u hu
  have hlt := E.child_lt t u hu
  have hpos := E.positive_size u
  omega

private theorem finSucc_prepend (k : ℕ) (p : A k) :
    finSuccEquiv ℚ k (prepend k p) = Polynomial.C p := by
  have hhom : (finSuccEquiv ℚ k).toRingHom.comp (prepend k) = Polynomial.C := by
    apply MvPolynomial.ringHom_ext <;> intro x
    · simp [prepend, finSuccEquiv_apply]
    · simp [prepend, finSuccEquiv_X_succ]
  exact RingHom.congr_fun hhom p

private theorem finSucc_split (E : ColorSystem T) (hE : HasLeastColorRecurrence E) (t : T) (k : ℕ) :
    finSuccEquiv ℚ k (E.P t (k + 1)) = splitFactor (E.P t k) (E.B t k) := by
  rw [hE t k, map_add, map_mul, finSucc_prepend, finSucc_prepend, finSuccEquiv_X_zero,
    splitFactor, mul_comm Polynomial.X]

private theorem coeff_one_C_mul_split {R : Type*} [CommRing R] [IsDomain R]
    (c p b : R) : (Polynomial.C c * splitFactor p b).coeff 1 = c * b := by
  simp [splitFactor, Polynomial.coeff_C_mul]

private theorem proportional_B (E : ColorSystem T) (F : ColorSystem S)
    (hE : HasLeastColorRecurrence E) (hF : HasLeastColorRecurrence F) (t : T) (s : S)
    {k : ℕ} (h : Proportional (E.P t) (F.P s) (k + 1)) :
    Proportional (E.B t) (F.B s) k := by
  obtain ⟨c, d, hc, hd, h⟩ := h
  refine ⟨c, d, hc, hd, ?_⟩
  have hh := congrArg (finSuccEquiv ℚ k) h
  simp only [map_mul, finSuccEquiv_apply, eval₂Hom_C] at hh
  have hh' : Polynomial.C (C c : A k) * splitFactor (E.P t k) (E.B t k) =
      Polynomial.C (C d : A k) * splitFactor (F.P s k) (F.B s k) := by
    simpa only [RingHom.comp_apply, ← finSuccEquiv_apply, finSucc_split E hE, finSucc_split F hF] using hh
  simpa only [coeff_one_C_mul_split] using congrArg (fun p => Polynomial.coeff p 1) hh'

private theorem finSucc_forest (E : ColorSystem T) (hE : HasLeastColorRecurrence E)
    (s : Multiset T) (k : ℕ) :
    finSuccEquiv ℚ k (forest E.P s (k + 1)) =
      (s.map fun t => splitFactor (E.P t k) (E.B t k)).prod := by
  change (finSuccEquiv ℚ k).toRingHom _ = _
  rw [forest, map_multiset_prod, Multiset.map_map]
  congr 2
  funext t
  exact finSucc_split E hE t k

private theorem matching_children (E : ColorSystem T) (F : ColorSystem S)
    (hE : HasLeastColorRecurrence E) (hF : HasLeastColorRecurrence F)
    (t : T) (s : S) {k : ℕ}
    (ht : E.size t ≤ k + 1) (hs : F.size s ≤ k + 1)
    (h : Proportional (E.B t) (F.B s) (k + 1)) :
    Multiset.Rel (fun u v => CrossEqual (E.P u) (E.B u) (F.P v) (F.B v) k)
      (E.children t) (F.children s) := by
  obtain ⟨c, d, hc, _, h⟩ := h
  have hh := congrArg (finSuccEquiv ℚ k) h
  change finSuccEquiv ℚ k (C c * forest E.P (E.children t) (k + 1)) =
    finSuccEquiv ℚ k (C d * forest F.P (F.children s) (k + 1)) at hh
  have hconstant (x : ℚ) : finSuccEquiv ℚ k (C x) = Polynomial.C (C x) := by
    simp [finSuccEquiv_apply]
  simp only [map_mul, hconstant, finSucc_forest E hE, finSucc_forest F hF] at hh
  have hneE (u : T) (hu : u ∈ E.children t) : E.size u ≤ k := by
    have := E.child_lt t u hu
    omega
  have hneF (v : S) (hv : v ∈ F.children s) : F.size v ≤ k := by
    have := F.child_lt s v hv
    omega
  have hm := match_slopes_of_proportional
    (s := (E.children t).map (fun u => (E.P u k, E.B u k)))
    (t := (F.children s).map (fun v => (F.P v k, F.B v k)))
    (show (C c : A k) ≠ 0 from C_ne_zero.mpr hc)
    (by
      intro a ha
      obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨E.nonzero_P u (hneE u hu), E.nonzero_B u (Nat.le_succ_of_le (hneE u hu))⟩)
    (by
      intro a ha
      obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp ha
      exact ⟨F.nonzero_P v (hneF v hv), F.nonzero_B v (Nat.le_succ_of_le (hneF v hv))⟩)
    (by simpa only [Multiset.map_map, Function.comp_def] using hh)
  simp only [Multiset.map_map, Function.comp_def] at hm
  have hr := Multiset.rel_map.mp (Multiset.rel_eq.mpr hm)
  refine hr.mono ?_
  intro u hu v hv he
  exact (slope_eq_iff (E.nonzero_P u (hneE u hu)) (F.nonzero_P v (hneF v hv))).mp he

end ColorSystem

/-- A sufficient alphabet length for all pairs with size at most n. -/
def alphabetBound : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | n + 2 => alphabetBound (n + 1) + n + 4

private theorem le_alphabetBound (n : ℕ) : n ≤ alphabetBound n := by
  induction n with
  | zero => rfl
  | succ n ih => cases n <;> simp only [alphabetBound] <;> omega

open ColorSystem

/-- The algebraic induction, parameterized by the gluing law for rooted isomorphisms. -/
theorem reconstruct {T S : Type*} (E : ColorSystem T) (F : ColorSystem S)
    (hE : E.HasLeastColorRecurrence) (hF : F.HasLeastColorRecurrence)
    (Iso : T → S → Prop)
    (glue : ∀ t s, Multiset.Rel Iso (E.children t) (F.children s) → Iso t s)
    (n : ℕ) (t : T) (s : S)
    (ht : E.size t ≤ n) (hs : F.size s ≤ n)
    (h : Proportional (E.P t) (F.P s) (alphabetBound n)) :
    Iso t s := by
  induction n generalizing t s with
  | zero => exact False.elim (by have := E.positive_size t; omega)
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      apply glue
      rw [children_eq_zero_of_size_le_one E t ht, children_eq_zero_of_size_le_one F s hs]
      exact .zero
    let m := alphabetBound n + n + 1
    have hl : alphabetBound (n + 1) = m + 1 + 1 := by
      cases n with
      | zero => exact (hn rfl).elim
      | succ n => rfl
    rw [hl] at h
    have hB := proportional_B E F hE hF t s h
    have hm : n + 1 ≤ m + 1 := by dsimp [m]; omega
    have hmatch := matching_children E F hE hF t s (ht.trans hm) (hs.trans hm) hB
    apply glue
    refine hmatch.mono ?_
    intro u hu v hv hcross
    have hu' : E.size u ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (E.child_lt t u hu) ht)
    have hv' : F.size v ≤ n := Nat.lt_succ_iff.mp (lt_of_lt_of_le (F.child_lt s v hv) hs)
    refine ih u v hu' hv' ?_
    exact proportional_of_cross (E.stable u) (E.stable_B u) (F.stable v) (F.stable_B v)
      (hE u) (hF v) (n := n) (by dsimp [m]; omega)
      (fun j hj => F.nonzero_P v (hv'.trans hj))
      (E.nonzero_at_ones u _ (hu'.trans (le_alphabetBound n)))
      (F.nonzero_at_ones v _ (hv'.trans (le_alphabetBound n))) hcross

end D5.S3.Combinatorics.Graph.Coloring.FiniteAlphabetReconstruction

end
