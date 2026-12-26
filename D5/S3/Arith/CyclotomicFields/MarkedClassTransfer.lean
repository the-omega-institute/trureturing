/- GID: D5/S3/Arith/CyclotomicFields/MarkedClassTransfer
   generality: I
   mirror-B: D5/B/S3/Arith/CyclotomicFields/MarkedClassTransfer
   mirror-E: none(waiver:marked-class-transfer)
   anchors: []
   utility: none
   digest: Actual cyclic maps, equal image orders and exact mixed norm/extension kernel sizes. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.MarkedClassTransfer

/-- The actual additive map from a cyclic domain sending its generator to
an annihilated element, using the existing ZMod additive lifting theorem. -/
noncomputable def cyclicMap (n : ℕ) {A : Type*} [AddCommGroup A]
    (a : A) (h : n • a=0) : ZMod n →+ A :=
  ZMod.lift n ⟨zmultiplesHom A a,by simpa using h⟩

private theorem cyclicMap_int {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : A) (h : n • a=0) (j : ℤ) :
    cyclicMap n a h (j : ZMod n)=j • a := by
  simp [cyclicMap]

private theorem cyclicMap_nat {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : A) (h : n • a=0) (j : ℕ) :
    cyclicMap n a h (j : ZMod n)=j • a := by
  simpa using cyclicMap_int a h (j:ℤ)

private theorem cyclicMap_range {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : A) (h : n • a=0) :
    (cyclicMap n a h).range=AddSubgroup.zmultiples a := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨j,rfl⟩ := ZMod.intCast_surjective y
    rw [cyclicMap_int]
    exact AddSubgroup.zsmul_mem_zmultiples a j
  · intro hx
    obtain ⟨j,hj⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    exact ⟨(j:ZMod n),by rw [cyclicMap_int,hj]⟩

private theorem cyclicMap_range_card {n : ℕ} {A : Type*} [AddCommGroup A]
    (a : A) (h : n • a=0) :
    Nat.card (cyclicMap n a h).range=addOrderOf a := by
  rw [cyclicMap_range,Nat.card_zmultiples]

private theorem primePowerOrder (p b a : ℕ) (hp : 0<p) :
    addOrderOf ((p^a : ℕ) : ZMod (p^b)) = p^(b-a) := by
  rw [ZMod.addOrderOf_coe (p^a) (Nat.pow_pos hp).ne']
  by_cases h : a≤b
  · rw [Nat.gcd_eq_right (Nat.pow_dvd_pow p h),Nat.pow_div h hp]
  · have h' : b≤a := by omega
    rw [Nat.gcd_eq_left (Nat.pow_dvd_pow p h'),Nat.div_self (Nat.pow_pos hp),
      Nat.sub_eq_zero_of_le h',pow_zero]

private theorem killedPower (p a b c : ℕ) (h : c≤a+b) :
    p^a • ((p^b : ℕ) : ZMod (p^c))=0 := by
  rw [nsmul_eq_mul,←Nat.cast_mul,←pow_add]
  exact (ZMod.natCast_eq_zero_iff _ _).2 (Nat.pow_dvd_pow p h)

/-- Norm of a marked class in the mixed anti-ray/cyclotomic triangle:
the input generator is sent to the residue-degree power. -/
noncomputable def normMap (p r n s m : ℕ)
    (hnr : n≤r) (hnm : n≤m) (hrs : r≤s) (hms : m≤s) :
    ZMod (p^(s-m)) →+ ZMod (p^(r-n)) :=
  cyclicMap (p^(s-m)) ((p^(m-n):ℕ):ZMod (p^(r-n)))
    (killedPower p (s-m) (m-n) (r-n) (by omega))

/-- Extension of ideals in the same triangle: the input generator is sent
to the ramification-degree power. The field attachment remains written. -/
noncomputable def extensionMap (p r n s m : ℕ)
    (hnr : n≤r) (hnm : n≤m) (hrs : r≤s) (hms : m≤s) :
    ZMod (p^(r-n)) →+ ZMod (p^(s-m)) :=
  cyclicMap (p^(r-n)) ((p^(s-r):ℕ):ZMod (p^(s-m)))
    (killedPower p (r-n) (s-r) (s-m) (by omega))

/-- The two actual maps, not just individual elements, have equal
image cardinality throughout the triangle. -/
theorem mixed_image_card (p r n s m : ℕ) (hp : 0<p)
    (hnr : n≤r) (hnm : n≤m) (hrs : r≤s) (hms : m≤s) :
    Nat.card (normMap p r n s m hnr hnm hrs hms).range=p^(r-m) ∧
    Nat.card (extensionMap p r n s m hnr hnm hrs hms).range=p^(r-m) := by
  constructor
  · unfold normMap
    rw [cyclicMap_range_card,primePowerOrder p (r-n) (m-n) hp]
    congr 1
    omega
  · unfold extensionMap
    rw [cyclicMap_range_card,primePowerOrder p (s-m) (s-r) hp]
    congr 1
    omega

/-- Exact kernel cardinalities of the genuine norm and extension maps.
The quotient lengths are the actual finite group orders, not estimates. -/
theorem mixed_kernel_card (p r n s m : ℕ) (hp : 0<p)
    (hnr : n≤r) (hnm : n≤m) (hrs : r≤s) (hms : m≤s) :
    Nat.card (normMap p r n s m hnr hnm hrs hms).ker=
      p^(s-m-(r-m)) ∧
    Nat.card (extensionMap p r n s m hnr hnm hrs hms).ker=
      p^(r-n-(r-m)) := by
  obtain ⟨hN,hE⟩ := mixed_image_card p r n s m hp hnr hnm hrs hms
  constructor
  · have he := AddSubgroup.card_ker_mul_card_range (normMap p r n s m hnr hnm hrs hms)
    rw [hN,Nat.card_zmod] at he
    apply Nat.mul_right_cancel (Nat.pow_pos hp : 0<p^(r-m))
    rw [he,←pow_add]
    congr 1
    omega
  · have he := AddSubgroup.card_ker_mul_card_range (extensionMap p r n s m hnr hnm hrs hms)
    rw [hE,Nat.card_zmod] at he
    apply Nat.mul_right_cancel (Nat.pow_pos hp : 0<p^(r-m))
    rw [he,←pow_add]
    congr 1
    omega

private theorem hom_ext_one {n : ℕ} {A : Type*} [AddCommGroup A]
    (f g : ZMod n →+ A) (h : f 1=g 1) : f=g := by
  ext x
  obtain ⟨j,rfl⟩ := ZMod.intCast_surjective x
  rw [show ((j:ℤ):ZMod n)=j • (1:ZMod n) by simp [zsmul_eq_mul],map_zsmul,map_zsmul,h]

/-- The two actual norm-extension compositions both multiply by the
relative field degree in the marked cyclic group model. -/
theorem mixed_composition (p r n s m : ℕ)
    (hnr : n≤r) (hnm : n≤m) (hrs : r≤s) (hms : m≤s) :
    let N := normMap p r n s m hnr hnm hrs hms
    let E := extensionMap p r n s m hnr hnm hrs hms
    let deg := p^((s-r)+(m-n))
    N.comp E=deg • (AddMonoidHom.id (ZMod (p^(r-n)))) ∧
    E.comp N=deg • (AddMonoidHom.id (ZMod (p^(s-m)))) := by
  dsimp only
  have hN : (normMap p r n s m hnr hnm hrs hms) 1=
      ((p^(m-n):ℕ):ZMod (p^(r-n))) := by
    unfold normMap
    rw [←Nat.cast_one,cyclicMap_nat,one_nsmul]
  have hE : (extensionMap p r n s m hnr hnm hrs hms) 1=
      ((p^(s-r):ℕ):ZMod (p^(s-m))) := by
    unfold extensionMap
    rw [←Nat.cast_one,cyclicMap_nat,one_nsmul]
  constructor
  · apply hom_ext_one
    change normMap p r n s m hnr hnm hrs hms
      (extensionMap p r n s m hnr hnm hrs hms 1)=
        p^((s-r)+(m-n)) • (1:ZMod (p^(r-n)))
    rw [hE]
    unfold normMap
    rw [cyclicMap_nat,nsmul_eq_mul,nsmul_eq_mul,mul_one,←Nat.cast_mul,←pow_add]
  · apply hom_ext_one
    change extensionMap p r n s m hnr hnm hrs hms
      (normMap p r n s m hnr hnm hrs hms 1)=
        p^((s-r)+(m-n)) • (1:ZMod (p^(s-m)))
    rw [hN]
    unfold extensionMap
    rw [cyclicMap_nat,nsmul_eq_mul,nsmul_eq_mul,mul_one,←Nat.cast_mul,←pow_add,
      add_comm (m-n) (s-r)]

#print axioms mixed_image_card
#print axioms mixed_kernel_card
#print axioms mixed_composition
end D5.S3.Arith.CyclotomicFields.MarkedClassTransfer
