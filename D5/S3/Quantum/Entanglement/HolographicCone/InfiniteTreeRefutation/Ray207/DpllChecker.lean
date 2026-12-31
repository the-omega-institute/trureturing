/- GID: D5/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/DpllChecker
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/HolographicCone/InfiniteTreeRefutation/Ray207/DpllChecker
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: none
   digest: Eliminating candidate forest roots -/

/- Derived from the preserved ER111 proof by this project.
   ER207 data: He, Hubeny and Rota, JHEP 06 (2025) 055. -/

module

import all D5.S3.Quantum.Entanglement.HolographicCone.TreeRefutation.GraphModel
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.RayWitness
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.CertificateData
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.SignatureProof
import all D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeRefutation.Ray207.ProfileData

/-! Eliminating candidate forest roots -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.privateModule false
set_option maxRecDepth 10000
set_option linter.style.longLine.maxLineLength 700
open scoped BigOperators
open D5.S3.Quantum.Entanglement.HolographicCone.TreeTopologyConjectureRefutation

namespace D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207

/-! Soundness and kernel evaluation of the ER207 certificate. -/

section TreeCertificate

private def singletonMask (p : Fin 7) : Fin 128 :=
  ⟨2 ^ p.val, Nat.pow_lt_pow_right (by decide) p.isLt⟩

private theorem coalition_singletonMask (p : Fin 7) :
    coalition (singletonMask p) = {p} := by
  classical
  ext i
  simp [singletonMask, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]

private noncomputable def rayGain (X : Finset (Fin 7)) : ℝ :=
  (∑ p ∈ X, ray {p}) - ray X

private def singletonTotal (x : Fin 128) : ℕ :=
  ∑ p ∈ coalition x, rayNat (singletonMask p)

set_option linter.style.longLine.maxLineLength 160 in
private def gainData : ℕ := 0xeaa6a664a6646222a662642262202000a6626220624220006220200020000000a662622062202000622042002000000062202000402000004000200020000000
set_option linter.style.longLine.maxLineLength 160 in
private def rayData : ℕ := 0x2242444244446642446446446666664244646664644666446666664666464422446466646666664466644646664644246666664464464424664444244424220

private def rayEval (x : Fin 128) : ℕ := (rayData / 16 ^ x.val) % 16

set_option maxRecDepth 4096 in
private theorem rayEval_eq (x : Fin 128) : rayEval x = rayNat x :=
  (by decide +kernel : ∀ x : Fin 128, rayEval x = rayNat x) x

private def gainNat (x : Fin 128) : ℕ := (gainData / 16 ^ x.val) % 16

set_option maxRecDepth 2048 in
private theorem rayGain_coalition (x : Fin 128) : rayGain (coalition x) = (gainNat x : ℝ) := by
  have h : ∀ z : Fin 128, rayNat z ≤ singletonTotal z := by decide +kernel
  have he : ∑ p ∈ coalition x, ray {p} = (singletonTotal x : ℝ) := by
    rw [singletonTotal, Nat.cast_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [← ray_coalition, coalition_singletonMask]
  calc
    rayGain (coalition x) = (singletonTotal x : ℝ) - (rayNat x : ℝ) := by
      rw [rayGain, he, ray_coalition]
    _ = ((singletonTotal x - rayNat x : ℕ) : ℝ) := (Nat.cast_sub (h x)).symm
    _ = (gainNat x : ℝ) := by
      have hg : ∀ y : Fin 128, singletonTotal y - rayNat y = gainNat y := by decide +kernel
      rw [hg]

private def ProfileCoalition (x : Fin 128) : Prop := x ≠ 127 ∧ 0 < rayGain (coalition x)

private def maskUnion (x y : Fin 128) : Fin 128 :=
  ⟨x.val ||| y.val, Nat.or_lt_two_pow (n := 7) x.isLt y.isLt⟩

private def maskInter (x y : Fin 128) : Fin 128 :=
  ⟨x.val &&& y.val, Nat.and_lt_two_pow (n := 7) _ y.isLt⟩

private def maskDiff (x y : Fin 128) : Fin 128 :=
  ⟨x.val &&& (127 ^^^ y.val), Nat.and_lt_two_pow _
    (Nat.xor_lt_two_pow (by decide : 127 < 2 ^ 7) y.isLt)⟩

private theorem coalition_union (x y : Fin 128) :
    coalition (maskUnion x y) = coalition x ∪ coalition y := by
  ext p
  simp [maskUnion, Finset.mem_union, Bool.or_eq_true]

private theorem coalition_inter (x y : Fin 128) :
    coalition (maskInter x y) = coalition x ∩ coalition y := by
  ext p
  simp [maskInter, Finset.mem_inter, Bool.and_eq_true]

private theorem coalition_diff (x y : Fin 128) :
    coalition (maskDiff x y) = coalition x \ coalition y := by
  ext p
  have h := Nat.testBit_two_pow_sub_one 7 p.val
  change (127 : Nat).testBit p.val = _ at h
  rw [decide_eq_true p.isLt] at h
  simp [maskDiff, Finset.mem_sdiff, h]

private theorem coalition_disjoint {x y : Fin 128} (h : x.val &&& y.val = 0) :
    Disjoint (coalition x) (coalition y) := by
  rw [Finset.disjoint_iff_inter_eq_empty, ← coalition_inter]
  have he : maskInter x y = 0 := Fin.ext h
  rw [he]
  decide

private theorem coalition_subset {x y : Fin 128} (h : x.val &&& y.val = x.val) :
    coalition x ⊆ coalition y := by
  rw [← Finset.inter_eq_left, ← coalition_inter]
  exact congrArg coalition (Fin.ext h)

private structure SignatureConditions (q : Fin 128 → Bool) : Prop where
  empty : q 0 = false
  full : q 127 = true
  zero_gain : ∀ x, rayGain (coalition x) = 0 → q x = false
  mono : ∀ x y, coalition x ⊆ coalition y → q x = true → q y = true
  disjoint : ∀ x y, Disjoint (coalition x) (coalition y) → q x = true → q y = false
  submod : ∀ x y z, coalition z = coalition x ∪ coalition y →
    ray (coalition x ∩ coalition y) + ray (coalition z) = ray (coalition x) + ray (coalition y) →
    q z = (q x || q y)
  mmi : ∀ a b c ab ac bc abc,
    coalition ab = coalition a ∪ coalition b →
    coalition ac = coalition a ∪ coalition c →
    coalition bc = coalition b ∪ coalition c →
    coalition abc = coalition a ∪ coalition b ∪ coalition c →
    Disjoint (coalition a) (coalition b) →
    Disjoint (coalition a) (coalition c) →
    Disjoint (coalition b) (coalition c) →
    ray (coalition a) + ray (coalition b) + ray (coalition c) + ray (coalition abc) =
      ray (coalition ab) + ray (coalition ac) + ray (coalition bc) →
    q abc = (q ab || q ac || q bc)

private structure Compatible (q r : Fin 128 → Bool) : Prop where
  submod : ∀ x y,
    ray (coalition x ∩ coalition y) + ray (coalition x ∪ coalition y) =
      ray (coalition x) + ray (coalition y) →
    ¬ (q x = true ∧ q y = false ∧ r x = false ∧ r y = true)
  posimod : ∀ x y,
    ray (coalition x \ coalition y) + ray (coalition y \ coalition x) =
      ray (coalition x) + ray (coalition y) →
    ¬ (q x = true ∧ q y = true ∧ r x = false ∧ r y = false)

private def fullMask : ℕ := 2 ^ 128 - 1

private def oneBit (x : Fin 128) : ℕ := 2 ^ x.val

private def maskSubset (a b : ℕ) : Bool := (a &&& b) == a

private theorem maskSubset_bit {a b : ℕ} (h : maskSubset a b = true)
    {k : ℕ} (hk : a.testBit k = true) : b.testBit k = true := by
  have he : a &&& b = a := by simpa [maskSubset] using h
  have e := congrArg (fun n => n.testBit k) he
  simpa [Nat.testBit_and, hk] using e

private theorem oneBit_testBit (x y : Fin 128) : (oneBit x).testBit y.val = decide (x = y) := by
  simp [oneBit, Nat.testBit_two_pow, Fin.ext_iff]

private def field (code shift : ℕ) : Fin 128 := Fin.ofNat 128 (code / 2 ^ shift)

private def submodTight (a b : Fin 128) : Bool :=
  rayEval (maskInter a b) + rayEval (maskUnion a b) == rayEval a + rayEval b

private def posimodTight (a b : Fin 128) : Bool :=
  rayEval (maskDiff a b) + rayEval (maskDiff b a) == rayEval a + rayEval b

private theorem submodTight_sound {a b : Fin 128} (h : submodTight a b = true) :
    ray (coalition a ∩ coalition b) + ray (coalition a ∪ coalition b) =
      ray (coalition a) + ray (coalition b) := by
  rw [← coalition_inter, ← coalition_union, ray_coalition, ray_coalition,
    ray_coalition, ray_coalition]
  have h' : rayEval (maskInter a b) + rayEval (maskUnion a b) = rayEval a + rayEval b := by
    simpa [submodTight] using h
  rw [rayEval_eq, rayEval_eq, rayEval_eq, rayEval_eq] at h'
  exact_mod_cast h'

private theorem posimodTight_sound {a b : Fin 128} (h : posimodTight a b = true) :
    ray (coalition a \ coalition b) + ray (coalition b \ coalition a) =
      ray (coalition a) + ray (coalition b) := by
  rw [← coalition_diff, ← coalition_diff, ray_coalition, ray_coalition,
    ray_coalition, ray_coalition]
  have h' : rayEval (maskDiff a b) + rayEval (maskDiff b a) = rayEval a + rayEval b := by
    simpa [posimodTight] using h
  rw [rayEval_eq, rayEval_eq, rayEval_eq, rayEval_eq] at h'
  exact_mod_cast h'

/-- Tags 0 to 5 denote zero gain, the full set, disjointness, inclusion,
tight submodularity and tight monogamy. Each code carries three coalition indices. -/
private def readClause (code : ℕ) : ℕ × ℕ :=
  let a := field code 3
  let b := field code 10
  let c := field code 17
  match code % 8 with
  | 0 => (0, oneBit a)
  | 1 => (oneBit 127, 0)
  | 2 => (0, oneBit a ||| oneBit b)
  | 3 => (oneBit b, oneBit a)
  | 4 => (oneBit a ||| oneBit b, oneBit (maskUnion a b))
  | 5 => (oneBit (maskUnion a b) ||| oneBit (maskUnion a c) ||| oneBit (maskUnion b c),
      oneBit (maskUnion (maskUnion a b) c))
  | _ => (0, 0)

private def validClause (code : ℕ) : Bool :=
  let a := field code 3
  let b := field code 10
  let c := field code 17
  match code % 8 with
  | 0 => gainNat a == 0
  | 1 => true
  | 2 => (a.val &&& b.val) == 0
  | 3 => maskSubset a.val b.val
  | 4 => submodTight a b
  | 5 => ((a.val &&& b.val) == 0) && ((a.val &&& c.val) == 0) && ((b.val &&& c.val) == 0) &&
    (rayEval a + rayEval b + rayEval c + rayEval (maskUnion (maskUnion a b) c) ==
      rayEval (maskUnion a b) + rayEval (maskUnion a c) + rayEval (maskUnion b c))
  | _ => false

private def Satisfies (q : Fin 128 → Bool) (positive negative : ℕ) : Prop :=
  ∃ x : Fin 128, (positive.testBit x.val = true ∧ q x = true) ∨
    (negative.testBit x.val = true ∧ q x = false)

private theorem validClause_sound {q : Fin 128 → Bool} (h : SignatureConditions q)
    {code : ℕ} (hc : validClause code = true) :
    Satisfies q (readClause code).1 (readClause code).2 := by
  let a := field code 3
  let b := field code 10
  let c := field code 17
  have hrem : code % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases hr : code % 8 <;> simp only [validClause, readClause, hr] at hc ⊢
  · have hg : gainNat a = 0 := by simpa [a] using hc
    exact ⟨a, Or.inr ⟨Nat.testBit_two_pow_self,
      h.zero_gain a (by rw [rayGain_coalition, hg]; simp)⟩⟩
  · exact ⟨127, Or.inl ⟨Nat.testBit_two_pow_self, h.full⟩⟩
  · have hd := coalition_disjoint (show a.val &&& b.val = 0 by simpa [a, b] using hc)
    by_cases ha : q a = true
    · exact ⟨b, Or.inr ⟨by simp [b, oneBit_testBit], h.disjoint a b hd ha⟩⟩
    · exact ⟨a, Or.inr ⟨by simp [a, oneBit_testBit], Bool.eq_false_iff.mpr ha⟩⟩
  · by_cases ha : q a = true
    · have he : a.val &&& b.val = a.val := by simpa [a, b, maskSubset] using hc
      exact ⟨b, Or.inl ⟨Nat.testBit_two_pow_self, h.mono a b (coalition_subset he) ha⟩⟩
    · exact ⟨a, Or.inr ⟨Nat.testBit_two_pow_self, Bool.eq_false_iff.mpr ha⟩⟩
  · by_cases ha : q a = true
    · exact ⟨a, Or.inl ⟨by simp [a, oneBit_testBit], ha⟩⟩
    · by_cases hb : q b = true
      · exact ⟨b, Or.inl ⟨by simp [b, oneBit_testBit], hb⟩⟩
      · have hu := h.submod a b (maskUnion a b) (coalition_union a b)
          (by rw [coalition_union]; exact submodTight_sound hc)
        exact ⟨maskUnion a b, Or.inr ⟨Nat.testBit_two_pow_self, by
          simpa [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb] using hu⟩⟩
  · let ab := maskUnion a b
    let ac := maskUnion a c
    let bc := maskUnion b c
    let abc := maskUnion ab c
    have he : (a.val &&& b.val = 0 ∧ a.val &&& c.val = 0 ∧ b.val &&& c.val = 0) ∧
        rayEval a + rayEval b + rayEval c + rayEval abc = rayEval ab + rayEval ac + rayEval bc := by
      simpa [a, b, c, ab, ac, bc, abc, Bool.and_eq_true, and_assoc] using hc
    have hu := h.mmi a b c ab ac bc abc (coalition_union a b) (coalition_union a c)
      (coalition_union b c)
      (by rw [coalition_union, coalition_union]) (coalition_disjoint he.1.1)
      (coalition_disjoint he.1.2.1) (coalition_disjoint he.1.2.2) (by
        have heq := he.2
        simp only [rayEval_eq] at heq
        simp only [ray_coalition]
        exact_mod_cast heq)
    by_cases h₁ : q ab = true
    · exact ⟨ab, Or.inl ⟨by simp [a, b, ab, oneBit_testBit], h₁⟩⟩
    · by_cases h₂ : q ac = true
      · exact ⟨ac, Or.inl ⟨by simp [a, c, ac, oneBit_testBit], h₂⟩⟩
      · by_cases h₃ : q bc = true
        · exact ⟨bc, Or.inl ⟨by simp [b, c, bc, oneBit_testBit], h₃⟩⟩
        · exact ⟨abc, Or.inr ⟨Nat.testBit_two_pow_self, by
            simpa [Bool.eq_false_iff.mpr h₁, Bool.eq_false_iff.mpr h₂, Bool.eq_false_iff.mpr h₃]
              using hu⟩⟩
  · contradiction
  · contradiction

/-- The true and false masks record facts already proved about an assignment. -/
private def ExtendsAssignment (q : Fin 128 → Bool) (yes no : ℕ) : Prop :=
  (∀ x : Fin 128, yes.testBit x.val = true → q x = true) ∧
  (∀ x : Fin 128, no.testBit x.val = true → q x = false)

private theorem assignment_yes {q : Fin 128 → Bool} {yes no : ℕ} {x : Fin 128}
    (h : ExtendsAssignment q yes no) (hx : q x = true) :
    ExtendsAssignment q (yes ||| oneBit x) no := by
  refine ⟨fun y hy => ?_, h.2⟩
  rw [Nat.testBit_or, oneBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hy | rfl
  · exact h.1 y hy
  · exact hx

private theorem assignment_no {q : Fin 128 → Bool} {yes no : ℕ} {x : Fin 128}
    (h : ExtendsAssignment q yes no) (hx : q x = false) :
    ExtendsAssignment q yes (no ||| oneBit x) := by
  refine ⟨h.1, fun y hy => ?_⟩
  rw [Nat.testBit_or, oneBit_testBit, Bool.or_eq_true, decide_eq_true_eq] at hy
  rcases hy with hy | rfl
  · exact h.2 y hy
  · exact hx

private def disproved (code yes no : ℕ) : Bool :=
  let (p, n) := readClause code
  validClause code && maskSubset p no && maskSubset n yes

private theorem disproved_sound {q : Fin 128 → Bool} (h : SignatureConditions q)
    {code yes no : ℕ} (ha : ExtendsAssignment q yes no)
    (hc : disproved code yes no = true) : False := by
  have he : (validClause code = true ∧ maskSubset (readClause code).1 no = true) ∧
      maskSubset (readClause code).2 yes = true := by
    simpa only [disproved, Bool.and_eq_true] using hc
  obtain ⟨x, hx | hx⟩ := validClause_sound h he.1.1
  · rw [ha.2 x (maskSubset_bit he.1.2 hx.1)] at hx
    exact Bool.noConfusion hx.2
  · rw [ha.1 x (maskSubset_bit he.2 hx.1)] at hx
    exact Bool.noConfusion hx.2

private def assumeYes (yes : ℕ) (x : Fin 128) (value : Bool) : ℕ :=
  if value then yes ||| oneBit x else yes

private def assumeNo (no : ℕ) (x : Fin 128) (value : Bool) : ℕ :=
  if value then no else no ||| oneBit x

private theorem assignment_assume {q : Fin 128 → Bool} {yes no : ℕ} {x : Fin 128} {value : Bool}
    (h : ExtendsAssignment q yes no) (hx : q x = value) :
    ExtendsAssignment q (assumeYes yes x value) (assumeNo no x value) := by
  cases value
  · exact assignment_no h hx
  · exact assignment_yes h hx

private def forced (code yes no : ℕ) (x : Fin 128) (value : Bool) : Bool :=
  disproved code (assumeYes yes x (!value)) (assumeNo no x (!value))

private theorem forced_sound {q : Fin 128 → Bool} (h : SignatureConditions q)
    {code yes no : ℕ} {x : Fin 128} {value : Bool}
    (ha : ExtendsAssignment q yes no) (hc : forced code yes no x value = true) :
    ExtendsAssignment q (assumeYes yes x value) (assumeNo no x value) := by
  apply assignment_assume ha
  by_contra hne
  have he : q x = !value := by cases hq : q x <;> cases value <;> simp_all
  exact disproved_sound h (assignment_assume ha he) hc

private def propagate (steps : List (ℕ × Fin 128 × Bool)) (yes no : ℕ) : Option (ℕ × ℕ) :=
  match steps with
  | [] => some (yes, no)
  | (code, x, value) :: tail =>
    if forced code yes no x value then
      propagate tail (assumeYes yes x value) (assumeNo no x value)
    else none

private theorem propagate_sound {q : Fin 128 → Bool} (hq : SignatureConditions q)
    {steps : List (ℕ × Fin 128 × Bool)} {yes no yes' no' : ℕ} (ha : ExtendsAssignment q yes no)
    (h : propagate steps yes no = some (yes', no')) : ExtendsAssignment q yes' no' := by
  induction steps generalizing yes no with
  | nil =>
    simp only [propagate, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ha
  | cons head tail ih =>
    obtain ⟨code, x, value⟩ := head
    simp only [propagate] at h
    split at h
    next hc => exact ih (forced_sound hq ha hc) h
    next => contradiction

private def signatureBits (sigTable : Fin 413 → ℕ) (i : Fin 413) : ℕ := sigTable i

private def readSignature (sigTable : Fin 413 → ℕ) (i : Fin 413) (x : Fin 128) : Bool :=
  (signatureBits sigTable i).testBit x.val

private def checkDpll (sigTable : Fin 413 → ℕ) (tree : DpllTree) (yes no : ℕ) : Bool :=
  match tree with
  | .done i => (yes ||| no == fullMask) && (yes == signatureBits sigTable i)
  | .fail code => disproved code yes no
  | .branch x l r => checkDpll sigTable l yes (no ||| oneBit x) &&
    checkDpll sigTable r (yes ||| oneBit x) no
  | .units steps next =>
    match propagate steps yes no with
    | some (yes', no') => checkDpll sigTable next yes' no'
    | none => false

private theorem checkDpll_sound {q : Fin 128 → Bool} (hq : SignatureConditions q)
    {sigTable : Fin 413 → ℕ} {tree : DpllTree} {yes no : ℕ}
    (ha : ExtendsAssignment q yes no) (h : checkDpll sigTable tree yes no = true) :
    ∃ i, readSignature sigTable i = q := by
  induction tree generalizing yes no with
  | done i =>
    have he : yes ||| no = fullMask ∧ yes = signatureBits sigTable i := by
      simpa [checkDpll, Bool.and_eq_true] using h
    refine ⟨i, funext fun x => ?_⟩
    have hx : fullMask.testBit x.val = true := by
      change (2 ^ 128 - 1).testBit x.val = true
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true x.isLt]
    rw [← he.1, Nat.testBit_or, Bool.or_eq_true] at hx
    change (signatureBits sigTable i).testBit x.val = q x
    rw [← he.2]
    rcases hx with hyes | hno
    · rw [hyes, ha.1 x hyes]
    · rw [ha.2 x hno]
      cases hyes : yes.testBit x.val
      · rfl
      · have heq := ha.1 x hyes
        rw [ha.2 x hno] at heq
        contradiction
  | fail code => exact (disproved_sound hq ha h).elim
  | branch x l r ihl ihr =>
    have he : checkDpll sigTable l yes (no ||| oneBit x) = true ∧
        checkDpll sigTable r (yes ||| oneBit x) no = true := by
      simpa [checkDpll, Bool.and_eq_true] using h
    cases hx : q x
    · exact ihl (assignment_no ha hx) he.1
    · exact ihr (assignment_yes ha hx) he.2
  | units steps next ih =>
    cases he : propagate steps yes no with
    | none => simp [checkDpll, he] at h
    | some pair =>
      obtain ⟨yes', no'⟩ := pair
      exact ih (propagate_sound hq ha he) (by simpa [checkDpll, he] using h)

private def sigData (i : Fin 413) : ℕ := signatureTable.get i.val

/-- The exhaustive branching proof from the checked clauses. -/
private def signature (i : Fin 413) : Fin 128 → Bool := readSignature sigData i

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1500000 in
-- The kernel reduces every branch of the signature certificate.
private theorem enumerates_signatures : checkDpll sigData signatureProof 0 0 = true := by
  decide +kernel

private theorem signature_index {q : Fin 128 → Bool} (h : SignatureConditions q) :
    ∃ i : Fin 413, signature i = q :=
  checkDpll_sound h ⟨by simp, by simp⟩ enumerates_signatures

private def profileRow (i : Fin 413) : Fin 64 × Fin 128 × Array ℕ := profileRows.get i.val

private def profileGroup (g : Fin 64) : Fin 128 × List (Fin 128) × ℕ := profileGroups.get g.val

private def labelBound (i : Fin 413) : Fin 128 := (profileGroup (profileRow i).1).1

private def coverage (i : Fin 413) (x : Fin 128) : Finset (Fin 7) :=
  coalition (maskInter (labelBound i) x)

private def terminalSignature (p : Fin 7) (x : Fin 128) : Bool := x.val.testBit p.val

private def checkEdgeExclusion (q r : Fin 128 → Bool) (code : ℕ) : Bool :=
  let a := field code 3
  let b := field code 10
  match code % 8 with
  | 0 => submodTight a b && q a && !q b && !r a && r b
  | 1 => posimodTight a b && q a && q b && !r a && !r b
  | 2 => posimodTight a b && r a && r b && !q a && !q b
  | _ => false

private theorem checkEdgeExclusion_sound {q r : Fin 128 → Bool} {code : ℕ}
    (hqr : Compatible q r) (hrq : Compatible r q)
    (h : checkEdgeExclusion q r code = true) : False := by
  let a := field code 3
  let b := field code 10
  have hrem : code % 8 < 8 := Nat.mod_lt _ (by decide)
  interval_cases he : code % 8 <;> simp only [checkEdgeExclusion, he, Bool.and_eq_true,
    Bool.not_eq_true', and_assoc] at h
  · exact hqr.submod a b (submodTight_sound h.1) h.2
  · exact hqr.posimod a b (posimodTight_sound h.1) h.2
  · exact hrq.posimod a b (posimodTight_sound h.1) h.2
  all_goals contradiction

private def eligibleMask (x : Fin 128) : Bool := x != 127 && gainNat x > 0

private theorem eligible_sound {x : Fin 128} (h : eligibleMask x = true) :
    ProfileCoalition x := by
  have he : x ≠ 127 ∧ 0 < gainNat x := by simpa [eligibleMask, Bool.and_eq_true] using h
  refine ⟨he.1, ?_⟩
  rw [rayGain_coalition]
  exact_mod_cast he.2

private def zeroEntry (i : Fin 413) (x : Fin 128) : Bool :=
  eligibleMask x && signature i x && (gainNat (maskInter (labelBound i) x) == 0)

private theorem zeroEntry_sound {i : Fin 413} {x : Fin 128} (h : zeroEntry i x = true) :
    ProfileCoalition x ∧ signature i x = true ∧ rayGain (coverage i x) = 0 := by
  have he : (eligibleMask x = true ∧ signature i x = true) ∧
      gainNat (maskInter (labelBound i) x) = 0 := by
    simpa [zeroEntry, Bool.and_eq_true] using h
  exact ⟨eligible_sound he.1.1, he.1.2, by simp [coverage, rayGain_coalition, he.2]⟩

private def terminalAllowed (i : Fin 413) (p : Fin 7) : Bool :=
  (labelBound i).val.testBit p.val ||
    checkEdgeExclusion (signature i) (terminalSignature p) (profileRow i).2.2[p.val]!

private def validateProfile (i : Fin 413) : Bool :=
  (List.finRange 7).all (terminalAllowed i) &&
    zeroEntry i (profileRow i).2.1 &&
    (profileGroup (profileRow i).1).2.1.all (zeroEntry i)

private def packedCoalitions : List (Fin 128) → ℕ
  | [] => 0
  | x :: xs => oneBit x ||| packedCoalitions xs

set_option maxRecDepth 4096 in
private theorem profileGroup_packed (g : Fin 64) :
    packedCoalitions (profileGroup g).2.1 = (profileGroup g).2.2 :=
  (by decide +kernel : ∀ g : Fin 64,
    packedCoalitions (profileGroup g).2.1 = (profileGroup g).2.2) g

private theorem packedCoalitions_subset {xs : List (Fin 128)} {bits : ℕ}
    (h : ∀ x ∈ xs, bits.testBit x.val = true) : maskSubset (packedCoalitions xs) bits = true := by
  simp only [maskSubset, beq_iff_eq]
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  cases hp : (packedCoalitions xs).testBit k
  · simp
  · have he : ∃ x ∈ xs, x.val = k := by
      induction xs with
      | nil => simp [packedCoalitions] at hp
      | cons x ys ih =>
        rw [packedCoalitions, Nat.testBit_or, Bool.or_eq_true_iff] at hp
        rcases hp with h₁ | h₂
        · exact ⟨x, by simp, by simpa [oneBit, Nat.testBit_two_pow] using h₁⟩
        · obtain ⟨y, hy, hek⟩ := ih (fun z hz => h z (by simp [hz])) h₂
          exact ⟨y, by simp [hy], hek⟩
    obtain ⟨x, hx, rfl⟩ := he
    simp [h x hx]

private def attachAllowed (i : Fin 413) (g : Fin 64) : Bool :=
  maskSubset (profileGroup g).1.val (labelBound i).val ||
    !maskSubset (profileGroup g).2.2 (sigData i)

private def validateAttachment (i : Fin 413) : Bool :=
  (List.finRange 64).all (attachAllowed i)

private def profileBlock (check : Fin 413 → Bool) (b : Fin 13) : Bool :=
  (List.range 32).all fun k =>
    if h : b.val * 32 + k < 413 then check ⟨b.val * 32 + k, h⟩ else true

private theorem profileBlock_sound {check : Fin 413 → Bool}
    (h : ∀ b : Fin 13, profileBlock check b = true) (i : Fin 413) : check i = true := by
  let b : Fin 13 := ⟨i.val / 32, by have hi := i.isLt; omega⟩
  let k := i.val % 32
  have hk : k ∈ List.range 32 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  have he := List.all_eq_true.mp (h b) k hk
  have hv : b.val * 32 + k = i.val := by dsimp [b,k]; omega
  change (if h : b.val * 32 + k < 413 then check ⟨b.val * 32 + k,h⟩ else true) = true at he
  simpa only [hv, dite_eq_left i.isLt, Fin.eta] using he

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_0 : profileBlock validateProfile 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_1 : profileBlock validateProfile 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_2 : profileBlock validateProfile 2 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_3 : profileBlock validateProfile 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_4 : profileBlock validateProfile 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_5 : profileBlock validateProfile 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_6 : profileBlock validateProfile 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_7 : profileBlock validateProfile 7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_8 : profileBlock validateProfile 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_9 : profileBlock validateProfile 9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_10 : profileBlock validateProfile 10 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_11 : profileBlock validateProfile 11 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem profiles_block_12 : profileBlock validateProfile 12 = true := by decide +kernel

private theorem profiles_checked (b : Fin 13) : profileBlock validateProfile b = true := by
  fin_cases b
  · exact profiles_block_0
  · exact profiles_block_1
  · exact profiles_block_2
  · exact profiles_block_3
  · exact profiles_block_4
  · exact profiles_block_5
  · exact profiles_block_6
  · exact profiles_block_7
  · exact profiles_block_8
  · exact profiles_block_9
  · exact profiles_block_10
  · exact profiles_block_11
  · exact profiles_block_12

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_0 : profileBlock validateAttachment 0 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_1 : profileBlock validateAttachment 1 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_2 : profileBlock validateAttachment 2 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_3 : profileBlock validateAttachment 3 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_4 : profileBlock validateAttachment 4 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_5 : profileBlock validateAttachment 5 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_6 : profileBlock validateAttachment 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_7 : profileBlock validateAttachment 7 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_8 : profileBlock validateAttachment 8 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_9 : profileBlock validateAttachment 9 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_10 : profileBlock validateAttachment 10 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_11 : profileBlock validateAttachment 11 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
-- The kernel reduces one block of signature coverage checks.
private theorem attachments_block_12 : profileBlock validateAttachment 12 = true := by
  decide +kernel

private theorem attachments_checked (b : Fin 13) : profileBlock validateAttachment b = true := by
  fin_cases b
  · exact attachments_block_0
  · exact attachments_block_1
  · exact attachments_block_2
  · exact attachments_block_3
  · exact attachments_block_4
  · exact attachments_block_5
  · exact attachments_block_6
  · exact attachments_block_7
  · exact attachments_block_8
  · exact attachments_block_9
  · exact attachments_block_10
  · exact attachments_block_11
  · exact attachments_block_12

private theorem validateProfile_sound (i : Fin 413) :
    ((List.finRange 7).all (terminalAllowed i) = true ∧ zeroEntry i (profileRow i).2.1 = true) ∧
    (profileGroup (profileRow i).1).2.1.all (zeroEntry i) = true := by
  simpa only [validateProfile, Bool.and_eq_true] using profileBlock_sound profiles_checked i

private theorem coverage_terminal {i : Fin 413} {x : Fin 128} {p : Fin 7}
    (h₁ : Compatible (signature i) (terminalSignature p))
    (h₂ : Compatible (terminalSignature p) (signature i))
    (hp : p ∈ coalition x) :
    p ∈ coverage i x := by
  have he := List.all_eq_true.mp (validateProfile_sound i).1.1 p (List.mem_finRange p)
  have he' : (labelBound i).val.testBit p.val = true ∨
      checkEdgeExclusion (signature i) (terminalSignature p) (profileRow i).2.2[p.val]! = true :=
    Bool.or_eq_true_iff.mp he
  have h : p ∈ coalition (labelBound i) := (mem_coalition _ _).mpr
    (he'.resolve_right (checkEdgeExclusion_sound h₁ h₂))
  rw [coverage, coalition_inter]
  exact Finset.mem_inter.mpr ⟨h, hp⟩

private theorem coverage_child {i j : Fin 413} {x : Fin 128}
    (h : ¬ ∃ y, ProfileCoalition y ∧ signature j y = true ∧ signature i y = false ∧
      rayGain (coverage j y) = 0) :
    coverage j x ⊆ coverage i x := by
  let g := (profileRow j).1
  have hg := List.all_eq_true.mp (profileBlock_sound attachments_checked i) g (List.mem_finRange g)
  have hfold : maskSubset (labelBound j).val (labelBound i).val = true ∨
      (!maskSubset (profileGroup g).2.2 (sigData i)) = true := Bool.or_eq_true_iff.mp hg
  have hs : maskSubset (profileGroup g).2.2 (sigData i) = true := by
    rw [← profileGroup_packed]
    apply packedCoalitions_subset
    intro y hy
    obtain ⟨h₁, h₂, h₃⟩ := zeroEntry_sound (List.all_eq_true.mp (validateProfile_sound j).2 y hy)
    change signature i y = true
    cases hbit : signature i y
    · exact (h ⟨y, h₁, h₂, hbit, h₃⟩).elim
    · rfl
  have he := hfold.resolve_right (by simp [hs])
  rw [coverage, coalition_inter, coverage, coalition_inter]
  exact Finset.inter_subset_inter (coalition_subset (by simpa [maskSubset] using he)) (by rfl)

private theorem coverage_root (i : Fin 413) :
    ∃ x, ProfileCoalition x ∧ signature i x = true ∧ rayGain (coverage i x) = 0 :=
  ⟨(profileRow i).2.1, zeroEntry_sound (validateProfile_sound i).1.2⟩

end TreeCertificate

end D5.S3.Quantum.Entanglement.HolographicCone.InfiniteTreeTopologyRefutation.Ray207
