/- GID: D5/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/ElegantJoint/OddTunableEJM
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.ZMod.Basic]
   utility: none
   digest: Actual binary subspace supports, crossing-edge classification and exact character cancellation for odd tunable Elegant Joint Measurements. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/- Library-first: protected Quantum/Entanglement/ElegantJointMeasurementNoiseBounds
   and related source-noise modules concern a different triangle-network EJM.
   Quantum/Algebra/AffineWalsh/SignedCharacterReadout has binary-character
   constructions. Here the actual four-generator binary support and its puncture
   are verified directly; the physical Pauli normal-form conjugations and
   continuous complex phase-to-Bloch identity are in the companion proof. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open scoped BigOperators
namespace D5.S3.Quantum.Measurement.ElegantJoint.OddTunableEJM

abbrev Word (m : ℕ) := Fin (m+1) → ZMod 2
abbrev Parameters := Fin 4 → ZMod 2

/-- The actual four-dimensional binary support code before removing zero.
The two low endpoints and the final qubit are free; all odd interior
coordinates equal the alternating-generator coefficient. -/
def code (m : ℕ) (a : Parameters) : Word m := fun i =>
  if i.val = 0 then a 0
  else if i.val = m-1 then a 1
  else if i.val = m then a 3
  else if i.val % 2 = 1 then a 2
  else 0

/-- The exact binary phase support of the odd-order deformation. -/
def support (m : ℕ) : Set (Word m) := Set.range (code m) \ {0}

theorem code_zero (m : ℕ) : code m 0 = 0 := by
  funext i
  simp [code]

theorem code_add (m : ℕ) (a b : Parameters) : code m (a+b) = code m a + code m b := by
  funext i
  simp only [code, Pi.add_apply]
  split_ifs <;> simp

/-- The 16 coefficient vectors label 16 genuinely distinct binary strings. -/
theorem code_injective (m : ℕ) (hm : 6 ≤ m) : Function.Injective (code m) := by
  intro a b h
  funext k
  fin_cases k
  · have he := congrFun h ⟨0, by omega⟩
    simpa [code] using he
  · have he := congrFun h ⟨m-1, by omega⟩
    simpa [code, show m-1 ≠ 0 by omega] using he
  · have he := congrFun h ⟨1, by omega⟩
    simpa [code, show 1 ≠ m-1 by omega, show 1 ≠ m by omega] using he
  · have he := congrFun h ⟨m, by omega⟩
    simpa [code, show m ≠ 0 by omega, show m ≠ m-1 by omega] using he

private theorem word_add_self {m : ℕ} (x : Word m) : x+x=0 := by
  funext i
  change x i+x i=0
  have h : (2 : ZMod 2)=0 := by decide
  rw [← two_mul, h, zero_mul]

theorem translation_mem_iff {m : ℕ} (s x : Word m)
    (hs : s ∈ Set.range (code m)) :
    x+s ∈ Set.range (code m) ↔ x ∈ Set.range (code m) := by
  obtain ⟨a, rfl⟩ := hs
  constructor
  · rintro ⟨b, hb⟩
    refine ⟨b+a, ?_⟩
    rw [code_add, hb, add_assoc, word_add_self, add_zero]
  · rintro ⟨b,rfl⟩
    exact ⟨b+a, code_add m b a⟩

/-- An inside translation has exactly one oriented crossing of the punctured
binary subspace: the shift itself is the retained endpoint. -/
theorem inside_crossing_iff {m : ℕ} (s x : Word m)
    (hs : s ∈ Set.range (code m)) (hne : s ≠ 0) :
    x ∈ support m ∧ x+s ∉ support m ↔ x=s := by
  constructor
  · rintro ⟨hx,hn⟩
    have hmem := (translation_mem_iff s x hs).2 hx.1
    have hz : x+s=0 := by
      by_contra hh
      exact hn ⟨hmem, hh⟩
    calc
      x = x + s + s := by rw [add_assoc, word_add_self, add_zero]
      _ = s := by rw [hz, zero_add]
  · intro h
    subst x
    exact ⟨⟨hs,hne⟩, by rw [word_add_self]; simp [support]⟩

/-- Outside translations are disjoint cosets: every retained point crosses. -/
theorem outside_crossing {m : ℕ} (s x : Word m)
    (hs : s ∉ Set.range (code m)) (hx : x ∈ support m) :
    x+s ∉ Set.range (code m) := by
  intro h
  have h' := (translation_mem_iff x s hx.1).1 (by simpa [add_comm] using h)
  exact hs h'

/-- The actual low adjacent-pair Pauli shift. -/
def adjacent (m j : ℕ) : Word m := fun i =>
  if i.val = j ∨ i.val+1 = j then 1 else 0

/-- No actual adjacent pair shift belongs to the support code. The two
separated interior ones at 1 and 3 force the alternating parameter to vanish;
then an interior coordinate of the shift remains uncovered. -/
theorem adjacent_not_in_code (m j : ℕ) (hm : 6 ≤ m)
    (hj : 1 ≤ j) (hj' : j ≤ m-1) :
    adjacent m j ∉ Set.range (code m) := by
  rintro ⟨a, ha⟩
  have h1 : a 2 = if 1 = j ∨ 1+1 = j then 1 else 0 := by
    have h := congrFun ha ⟨1, by omega⟩
    simpa [code, adjacent, show 1 ≠ m-1 by omega, show 1 ≠ m by omega] using h
  have h3 : a 2 = if 3 = j ∨ 3+1 = j then 1 else 0 := by
    have h := congrFun ha ⟨3, by omega⟩
    simpa [code, adjacent, show 3 ≠ m-1 by omega, show 3 ≠ m by omega] using h
  have hc : a 2 = 0 := by
    by_cases h : 1=j ∨ 1+1=j
    · have hh : ¬(3=j ∨ 3+1=j) := by omega
      simpa [hh] using h3
    · simpa [h] using h1
  let k : ℕ := if j=m-1 then j-1 else j
  have hk0 : 0<k := by dsimp [k]; split_ifs <;> omega
  have hkm : k<m-1 := by dsimp [k]; split_ifs <;> omega
  have hkj : k=j ∨ k+1=j := by dsimp [k]; split_ifs <;> omega
  have h := congrFun ha ⟨k,by omega⟩
  have hbad : (0:ZMod 2)=1 := by
    simp [code, adjacent, hk0.ne', show k≠m-1 by omega, show k≠m by omega,
      hkj, hc] at h
  exact zero_ne_one hbad

/-- The physical adjacent bit character in the code coordinate frame. -/
def adjacentParity (m j : ℕ) (hj : 1≤j) (hj' : j≤m-1) (a : Parameters) : ZMod 2 :=
  code m a ⟨j-1,by omega⟩ + code m a ⟨j,by omega⟩

theorem adjacentParity_add (m j : ℕ) (hj : 1≤j) (hj' : j≤m-1) (a b : Parameters) :
    adjacentParity m j hj hj' (a+b) =
      adjacentParity m j hj hj' a + adjacentParity m j hj hj' b := by
  simp only [adjacentParity, code_add, Pi.add_apply]
  abel

/-- Every adjacent character is nontrivial on the actual parameter space. -/
theorem adjacentParity_witness (m j : ℕ) (hm : 6≤m) (hj : 1≤j) (hj' : j≤m-1) :
    ∃ a : Parameters, adjacentParity m j hj hj' a = 1 := by
  by_cases h0 : j=1
  · subst j
    refine ⟨fun k => if k=0 then 1 else 0, ?_⟩
    simp [adjacentParity, code, show 1≠m-1 by omega, show 1≠m by omega]
  by_cases hlast : j=m-1
  · refine ⟨fun k => if k=1 then 1 else 0, ?_⟩
    simp [adjacentParity, code, hlast, show m-1-1≠0 by omega,
      show m-1-1≠m-1 by omega, show m-1-1≠m by omega,
      show m-1≠0 by omega]
  · refine ⟨fun k => if k=2 then 1 else 0, ?_⟩
    have h0' : j-1≠0 := by omega
    have h1' : j-1≠m-1 := by omega
    have h2' : j-1≠m := by omega
    have h3' : j≠0 := by omega
    have h4' : j≠m := by omega
    simp only [adjacentParity, code, h0', h1', h2', h3', hlast, h4', ite_false,
      ite_true]
    have hp : (j-1)%2=1 ↔ j%2≠1 := by omega
    by_cases hjp : j%2=1
    · have hprev : (j-1)%2≠1 := by omega
      simp [hjp,hprev]
    · have hprev : (j-1)%2=1 := hp.mpr hjp
      simp [hjp,hprev]

/-- Signed binary character with exact integer codomain. -/
def bitSign (a : ZMod 2) : ℤ := if a=0 then 1 else -1

private theorem bitSign_flip (a : ZMod 2) : bitSign (a+1) = -bitSign a := by
  fin_cases a <;> decide

/-- Nonzero binary characters cancel exactly by coefficient translation. -/
theorem character_sum_zero (f : Parameters → ZMod 2)
    (hadd : ∀ a b, f (a+b)=f a+f b) (w : Parameters) (hw : f w=1) :
    ∑ a : Parameters, bitSign (f a) = 0 := by
  classical
  have h := Fintype.sum_equiv (Equiv.addRight w)
    (fun a : Parameters => bitSign (f (a+w)))
    (fun a : Parameters => bitSign (f a)) (fun a => rfl)
  simp only [hadd, hw, bitSign_flip, Finset.sum_neg_distrib] at h
  omega

/-- Exact adjacent-pair cancellation used for all interior X components. -/
theorem adjacent_character_cancellation (m j : ℕ) (hm : 6≤m)
    (hj : 1≤j) (hj' : j≤m-1) :
    ∑ a : Parameters, bitSign (adjacentParity m j hj hj' a) = 0 := by
  obtain ⟨w,hw⟩ := adjacentParity_witness m j hm hj hj'
  exact character_sum_zero _ (adjacentParity_add m j hj hj') w hw

/-- A unit coordinate word, used for actual physical Pauli shift masks. -/
def unitWord (m j : ℕ) : Word m := fun i => if i.val=j then 1 else 0

theorem unit_left_mem (m : ℕ) (_hm : 6≤m) : unitWord m 0 ∈ Set.range (code m) := by
  refine ⟨fun k => if k=0 then 1 else 0, ?_⟩
  funext i
  unfold code unitWord
  split_ifs <;> rfl

theorem unit_right_mem (m : ℕ) (hm : 6≤m) :
    unitWord m (m-1) ∈ Set.range (code m) := by
  refine ⟨fun k => if k=1 then 1 else 0, ?_⟩
  funext i
  unfold code unitWord
  split_ifs <;> first | rfl | omega

theorem unit_last_mem (m : ℕ) (hm : 6≤m) :
    unitWord m m ∈ Set.range (code m) := by
  refine ⟨fun k => if k=3 then 1 else 0, ?_⟩
  funext i
  unfold code unitWord
  split_ifs <;> first | rfl | omega

/-- The internal Y shift remains outside the actual code after adding the
final qubit flip. -/
theorem adjacent_last_not_in_code (m j : ℕ) (hm : 6≤m) (hj : 1≤j) (hj' : j≤m-1) :
    adjacent m j + unitWord m m ∉ Set.range (code m) := by
  rw [translation_mem_iff (unitWord m m) (adjacent m j) (unit_last_mem m hm)]
  exact adjacent_not_in_code m j hm hj hj'

/-- The exact finite set of binary phase-flipped strings. -/
def supportFinset (m : ℕ) : Finset (Word m) :=
  (Finset.univ.image (code m)).erase 0

theorem supportFinset_card (m : ℕ) (hm : 6≤m) : (supportFinset m).card = 15 := by
  unfold supportFinset
  rw [Finset.card_erase_of_mem (by
    apply Finset.mem_image.mpr
    exact ⟨0,Finset.mem_univ _,code_zero m⟩),
    Finset.card_image_of_injective _ (code_injective m hm),
    Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  norm_num

/-- Full binary Walsh character, evaluated on the actual code. -/
def codeCharacter (m : ℕ) (w : Word m) (a : Parameters) : ZMod 2 :=
  ∑ i, w i * code m a i

theorem codeCharacter_add (m : ℕ) (w : Word m) (a b : Parameters) :
    codeCharacter m w (a+b) = codeCharacter m w a + codeCharacter m w b := by
  simp only [codeCharacter, code_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Every actual Fourier character with a nonzero final coordinate cancels
on the support code. This is the internal Y cancellation. -/
theorem final_character_cancellation (m : ℕ) (hm : 6≤m) (w : Word m)
    (hw : w ⟨m,by omega⟩=1) :
    ∑ a : Parameters, bitSign (codeCharacter m w a) = 0 := by
  let b : Parameters := fun k => if k=3 then 1 else 0
  have hb : code m b = unitWord m m := by
    funext i
    unfold b code unitWord
    split_ifs <;> first | rfl | omega
  apply character_sum_zero _ (codeCharacter_add m w) b
  unfold codeCharacter
  rw [hb]
  have he (i : Fin (m+1)) : (i.val=m) ↔ i=(⟨m,by omega⟩ : Fin (m+1)) := by
    constructor
    · intro h; apply Fin.ext; exact h
    · intro h; exact congrArg Fin.val h
  simp only [unitWord, he, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, hw]

theorem supportFinset_mem (m : ℕ) (x : Word m) :
    x ∈ supportFinset m ↔ x ∈ support m := by
  classical
  simp [supportFinset,support,Finset.mem_erase,Finset.mem_image,
    Set.mem_range,Set.mem_singleton_iff,and_comm]

/-- Literal finite oriented crossing edges, represented by their retained endpoint. -/
def crossingFinset (m : ℕ) (s : Word m) : Finset (Word m) := by
  classical
  exact (supportFinset m).filter fun x => x+s ∉ support m

theorem crossingFinset_inside_eq (m : ℕ) (s : Word m)
    (hs : s ∈ Set.range (code m)) (hne : s≠0) :
    crossingFinset m s = {s} := by
  classical
  ext x
  simp only [crossingFinset,Finset.mem_filter,supportFinset_mem,Finset.mem_singleton]
  exact inside_crossing_iff s x hs hne

theorem crossingFinset_outside_eq (m : ℕ) (s : Word m)
    (hs : s ∉ Set.range (code m)) :
    crossingFinset m s = supportFinset m := by
  classical
  ext x
  simp only [crossingFinset,Finset.mem_filter,supportFinset_mem]
  constructor
  · exact And.left
  · intro hx
    exact ⟨hx,fun hn => outside_crossing s x hs hx hn.1⟩

/-- The punctured support sum is the full binary parameter sum minus
its origin, without multiplicity because the actual code is injective. -/
theorem support_sum_add_origin (m : ℕ) (hm : 6≤m) (g : Word m → ℤ) :
    (∑ x ∈ supportFinset m, g x) + g 0 = ∑ a : Parameters, g (code m a) := by
  classical
  unfold supportFinset
  rw [Finset.sum_erase_add _ _ (by
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,code_zero m⟩)]
  rw [Finset.sum_image (fun a _ b _ h => code_injective m hm h)]

/-- The actual interior-X crossing coefficient equals one: the negative
adjacent pair character cancels on the complete code and removal of
the origin contributes exactly one. -/
theorem internal_X_crossing_coefficient (m j : ℕ) (hm : 6≤m)
    (hj : 1≤j) (hj' : j≤m-1) :
    ∑ x ∈ crossingFinset m (adjacent m j),
      - bitSign (x ⟨j-1,by omega⟩ + x ⟨j,by omega⟩) = 1 := by
  rw [crossingFinset_outside_eq m _ (adjacent_not_in_code m j hm hj hj')]
  have h := support_sum_add_origin m hm
    (fun x => -bitSign (x ⟨j-1,by omega⟩ + x ⟨j,by omega⟩))
  simp only [Pi.zero_apply,add_zero,bitSign,ite_true] at h
  have hz := adjacent_character_cancellation m j hm hj hj'
  have hsum : (∑ a : Parameters, -bitSign (code m a ⟨j-1,by omega⟩ +
      code m a ⟨j,by omega⟩)) = 0 := by
    rw [Finset.sum_neg_distrib]
    change -(∑ a, bitSign (adjacentParity m j hj hj' a)) = 0
    rw [hz, neg_zero]
  -- Keep the actual integer character instead of passing a sign assumption.
  change (∑ x ∈ supportFinset m, -bitSign (x ⟨j-1,by omega⟩ + x ⟨j,by omega⟩)) + -1 =
    (∑ a : Parameters, -bitSign (code m a ⟨j-1,by omega⟩ + code m a ⟨j,by omega⟩)) at h
  rw [hsum] at h
  omega

/-- Actual internal-Y crossing coefficient for the nonzero-final-coordinate
Pauli character. No numerical extrapolation from a finite n is used. -/
theorem internal_Y_crossing_coefficient (m j : ℕ) (hm : 6≤m)
    (hj : 1≤j) (hj' : j≤m-1) (w : Word m) (hw : w ⟨m,by omega⟩=1) :
    ∑ x ∈ crossingFinset m (adjacent m j + unitWord m m),
      -bitSign (∑ i, w i * x i) = 1 := by
  rw [crossingFinset_outside_eq m _ (adjacent_last_not_in_code m j hm hj hj')]
  have h := support_sum_add_origin m hm (fun x => -bitSign (∑ i, w i*x i))
  have hz := final_character_cancellation m hm w hw
  have hsum : (∑ a : Parameters, -bitSign (∑ i, w i * code m a i)) = 0 := by
    rw [Finset.sum_neg_distrib]
    change -(∑ a, bitSign (codeCharacter m w a)) = 0
    rw [hz, neg_zero]
  simp only [Pi.zero_apply,mul_zero,Finset.sum_const_zero,bitSign,ite_true] at h
  change (∑ x ∈ supportFinset m, -bitSign (∑ i,w i*x i)) + -1 =
    (∑ a : Parameters, -bitSign (∑ i,w i*code m a i)) at h
  rw [hsum] at h
  omega

/-- Literal tail Z mask in the physical Pauli conjugation. -/
def tailMask (m j : ℕ) : Word m := fun i =>
  if j ≤ i.val ∧ i.val < m then 1 else 0

/-- The actual binary character frequency s+z for an interior physical Y. -/
def internalYMask (m j : ℕ) : Word m :=
  adjacent m j + unitWord m m + tailMask m j

theorem actual_internal_Y_coefficient (m j : ℕ) (hm : 6≤m)
    (hj : 1≤j) (hj' : j≤m-1) :
    ∑ x ∈ crossingFinset m (adjacent m j + unitWord m m),
      -bitSign (∑ i, internalYMask m j i * x i) = 1 := by
  apply internal_Y_crossing_coefficient m j hm hj hj'
  simp [internalYMask,adjacent,unitWord,tailMask,show m≠j by omega,
    show m+1≠j by omega]

/-- The literal eleven binary strings for the exceptional five-qubit support. -/
def support5 : List ℕ := [1,7,8,10,11,16,17,23,24,26,27]

private def bitWeight5 (x : ℕ) : ℤ :=
  ((List.range 5).filter (fun j => x.testBit j)).length

private def basePhase5 (x : ℕ) : ℤ := if x=0 then 0 else bitWeight5 x - 1

/-- Exact crossing phase exponent at the five-qubit physical Pauli mask. -/
def crossPhase5 (u s z p : ℕ) : ℤ :=
  (p : ℤ) + 2 * bitWeight5 (u &&& z) + basePhase5 u - basePhase5 (u ^^^ s)

/-- Exact multiplicity of the specified quarter turn among actual crossing edges. -/
def crossCount5 (s z p q : ℕ) : ℕ :=
  (support5.filter fun u =>
    !(support5.contains (u ^^^ s)) && crossPhase5 u s z p % 4 == (q:ℤ)).length

def crossCounts5 (s z p : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (crossCount5 s z p 0, crossCount5 s z p 1, crossCount5 s z p 2, crossCount5 s z p 3)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
/-- All fifteen literal physical Pauli masks, with exact signed-root
multiplicities, for the exceptional five-qubit witness. -/
theorem five_qubit_exact_cross_counts :
    crossCounts5 1 0 0 = (1,2,0,2) ∧
    crossCounts5 17 15 1 = (1,2,0,2) ∧
    crossCounts5 16 15 0 = (1,0,0,0) ∧
    crossCounts5 3 0 0 = (4,0,3,0) ∧
    crossCounts5 19 14 1 = (4,0,3,0) ∧
    crossCounts5 16 14 0 = (1,0,0,0) ∧
    crossCounts5 6 0 0 = (4,0,3,0) ∧
    crossCounts5 22 12 1 = (4,0,3,0) ∧
    crossCounts5 16 12 0 = (1,0,0,0) ∧
    crossCounts5 12 0 0 = (4,0,3,0) ∧
    crossCounts5 28 8 1 = (4,0,3,0) ∧
    crossCounts5 16 8 0 = (1,0,0,0) ∧
    crossCounts5 8 16 0 = (1,4,0,4) ∧
    crossCounts5 24 16 3 = (0,4,1,4) ∧
    crossCounts5 16 0 0 = (1,0,0,0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

end D5.S3.Quantum.Measurement.ElegantJoint.OddTunableEJM
