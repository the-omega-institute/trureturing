/- GID: D5/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/PrimitiveCayleyNormKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact quotient cardinal, reflection and tail for a primitive Cayley uniformizer. -/

import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Field.ZMod
import Lean.Elab.Tactic.Omega

/-! An exact signed filtration and cardinal readout for finite primitive Cayley quotients. -/

namespace WSS.CayleyChain

variable {R : Type*} [CommRing R]

def PowIdeal (u : R) (d : Nat) : Ideal R := Ideal.span ({u ^ d} : Set R)

theorem residue_unit (u : R) (hn : IsNilpotent u) (x : R)
    (h : IsUnit (Ideal.Quotient.mk (PowIdeal u 1) x)) : IsUnit x := by
  have hspan : IsNilpotent (PowIdeal u 1) := by
    obtain ⟨n, hn⟩ := hn
    refine ⟨n, ?_⟩
    simp [PowIdeal, Ideal.span_singleton_pow, hn]
  exact (hspan.isUnit_quotient_mk_iff).mp h

theorem isNilpotent_trace_uniformizer (u p v : R) (e m : Nat)
    (hu : u ^ e = p * v) (hp : p ^ m = 0) : u ^ (e*m) = 0 := by
  rw [pow_mul, hu, mul_pow, hp, zero_mul]

theorem powIdeal_anti (u : R) {s t : Nat} (h : s ≤ t) :
    PowIdeal u t ≤ PowIdeal u s := by
  apply (Ideal.span_singleton_le_iff_mem _).2
  exact Ideal.mem_span_singleton.mpr
    ⟨u ^ (t-s), by rw [← pow_add, Nat.add_sub_of_le h]⟩

theorem element_factor (u : R) (hn : IsNilpotent u)
    (hunit : ∀ a : R, ¬ u ∣ a → IsUnit a) {x : R} (hx : x ≠ 0) :
    ∃ s : Nat, ∃ a : R, IsUnit a ∧ x = u ^ s * a := by
  classical
  obtain ⟨n, hn⟩ := hn
  have hex : ∃ j : Nat, ¬ u ^ (j+1) ∣ x := by
    refine ⟨n, ?_⟩
    rw [pow_succ, hn, zero_mul]
    simpa
  let s := Nat.find hex
  have hs : ¬ u ^ (s+1) ∣ x := Nat.find_spec hex
  have hd : u ^ s ∣ x := by
    cases hh : s with
    | zero => simp
    | succ k =>
      by_contra h
      have hk : k < Nat.find hex := by change k < s; omega
      exact (Nat.find_min hex hk) (by simpa [hh] using h)
  obtain ⟨a, ha⟩ := hd
  refine ⟨s, a, hunit a ?_, ha⟩
  rintro ⟨b, rfl⟩
  exact hs ⟨b, by rw [ha, pow_succ, mul_assoc]⟩

theorem powIdeal_of_unit_factor {u a : R} {s : Nat} (ha : IsUnit a) :
    Ideal.span ({u ^ s * a} : Set R) = PowIdeal u s := by
  apply le_antisymm <;> apply (Ideal.span_singleton_le_iff_mem _).2
  · exact Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
  · obtain ⟨a, rfl⟩ := ha
    exact Ideal.mem_span_singleton.mpr ⟨↑(a⁻¹), by simp [mul_assoc]⟩

/-- The annihilators are genuine single powers, not just numerical estimates. -/
theorem all_ideals_powers (u : R) (hn : IsNilpotent u)
    (hunit : ∀ a : R, ¬ u ∣ a → IsUnit a) (I : Ideal R) :
    ∃ s : Nat, I = PowIdeal u s := by
  classical
  by_cases h0 : I = ⊥
  · obtain ⟨n, hh⟩ := hn
    exact ⟨n, by simp [h0, PowIdeal, hh]⟩
  have hx : ∃ x : R, x ∈ I ∧ x ≠ 0 := by
    by_contra! h
    exact h0 (le_antisymm (fun x hx => Ideal.mem_bot.mpr (h x hx)) bot_le)
  obtain ⟨x, hx, hx0⟩ := hx
  have hex : ∃ s : Nat, u ^ s ∈ I ∧ u ^ s ≠ 0 := by
    obtain ⟨s, a, ha, hxa⟩ := element_factor u hn hunit hx0
    have hspan : Ideal.span ({x} : Set R) = PowIdeal u s := by
      rw [hxa, powIdeal_of_unit_factor ha]
    have hh : PowIdeal u s ≤ I := hspan ▸ (Ideal.span_singleton_le_iff_mem _).2 hx
    refine ⟨s, (Ideal.span_singleton_le_iff_mem _).1 hh, ?_⟩
    intro h
    apply hx0
    rw [hxa, h, zero_mul]
  let s := Nat.find hex
  refine ⟨s, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).2 (Nat.find_spec hex).1)⟩
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨r, a, ha, hya⟩ := element_factor u hn hunit hy0
  have hrr : u ^ r ∈ I ∧ u ^ r ≠ 0 := by
    have hh : PowIdeal u r ≤ I := by
      rw [← powIdeal_of_unit_factor ha, ← hya]
      exact (Ideal.span_singleton_le_iff_mem _).2 hy
    refine ⟨(Ideal.span_singleton_le_iff_mem _).1 hh, ?_⟩
    intro h
    exact hy0 (by rw [hya, h, zero_mul])
  have hle : s ≤ r := Nat.find_min' hex hrr
  exact powIdeal_anti u hle (Ideal.mem_span_singleton.mpr ⟨a,hya⟩)


theorem divisor_of_grade (u : R) (hn : IsNilpotent u) (hunit : ∀ a : R, ¬ u ∣ a → IsUnit a)
    (d : Nat) (hnz : u ^ d ≠ 0) (x : R) :
    (u ^ (d+1) ∣ u ^ d * x) ↔ u ∣ x := by
  constructor
  · rintro ⟨z,hz⟩
    by_contra h
    obtain ⟨v, rfl⟩ := hunit x h
    have hh : u ^ (d+1) ∣ u ^ d := by
      refine ⟨z * ↑(v⁻¹), ?_⟩
      rw [← mul_assoc, ← hz, mul_assoc]
      simp
    -- In a nilpotent local chain the next proper grade cannot swallow the current one.
    obtain ⟨y,hy⟩ := hh
    have hyz : u ^ d * (1-u*y) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_succ, ← hy, sub_self]
    have hV := ((Commute.all u y).isNilpotent_mul_right hn).isUnit_one_sub
    exact hnz (hV.mul_left_eq_zero.mp hyz)
  · rintro ⟨z,hz⟩
    exact ⟨z, by rw [hz,pow_succ,mul_assoc]⟩

def truncation (u : R) (d : Nat) :
    (R ⧸ PowIdeal u (d+1)) →+ (R ⧸ PowIdeal u d) :=
  (Ideal.Quotient.factor (powIdeal_anti u (Nat.le_succ d))).toAddMonoidHom

theorem truncation_surj (u : R) (d : Nat) : Function.Surjective (truncation u d) :=
  Ideal.Quotient.factor_surjective (powIdeal_anti u (Nat.le_succ d))

noncomputable def exact_grade (u : R) (hn : IsNilpotent u)
    (hunit : ∀ x : R, ¬ u ∣ x → IsUnit x) (d : Nat) (hnz : u ^ d ≠ 0) :
    (R ⧸ PowIdeal u 1) ≃ (truncation u d).ker := by
  let mk₁ := Ideal.Quotient.mk (PowIdeal u 1)
  let mkD := Ideal.Quotient.mk (PowIdeal u (d+1))
  let rep := Function.surjInv (f := mk₁) Ideal.Quotient.mk_surjective
  have hrep x : mk₁ (rep x) = x :=
    Function.rightInverse_surjInv Ideal.Quotient.mk_surjective x
  let f (x : R ⧸ PowIdeal u 1) : (truncation u d).ker :=
    ⟨mkD (u^d * rep x), by
      change (Ideal.Quotient.mk (PowIdeal u d)) (u^d * rep x) = 0
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))⟩
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro x y h
    have hxy : mkD (u^d * rep x) = mkD (u^d * rep y) := congrArg Subtype.val h
    have hxy' : u^(d+1) ∣ u^d * (rep x - rep y) := by
      rw [mul_sub]
      exact Ideal.mem_span_singleton.mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hxy)
    have hq : mk₁ (rep x) = mk₁ (rep y) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      exact Ideal.mem_span_singleton.mpr (by
        simpa using (divisor_of_grade u hn hunit d hnz _).mp hxy')
    simpa only [hrep] using hq
  · intro y
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (I := PowIdeal u (d+1)) y.val
    have hy : (Ideal.Quotient.mk (PowIdeal u d)) a = 0 := by
      have hmem := y.property
      change truncation u d y.val = 0 at hmem
      rw [← ha] at hmem
      exact hmem
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hy)
    refine ⟨mk₁ b, Subtype.ext ?_⟩
    change mkD (u^d * rep (mk₁ b)) = y.val
    rw [← ha, hb]
    apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
    rw [← mul_sub]
    apply Ideal.mem_span_singleton.mpr
    apply (divisor_of_grade u hn hunit d hnz _).mpr
    have hb' := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp (hrep (mk₁ b))
    simpa using (Ideal.mem_span_singleton.mp hb')

theorem exact_quotient_card (u : R) (hn : IsNilpotent u)
    (hunit : ∀ x : R, ¬ u ∣ x → IsUnit x) (d : Nat)
    (h : ∀ j < d, u ^ j ≠ 0) :
    Nat.card (R ⧸ PowIdeal u d) = Nat.card (R ⧸ PowIdeal u 1) ^ d := by
  induction d with
  | zero =>
    have htop : PowIdeal u 0 = ⊤ := by simp [PowIdeal]
    rw [htop,pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨0⟩⟩
  | succ d ih =>
    rw [← AddSubgroup.card_ker_mul_card_of_surjective (f := truncation u d) (truncation_surj u d),
      ← Nat.card_congr (exact_grade u hn hunit d (h d (by omega))),
      ih (fun j hj => h j (by omega)),pow_succ,mul_comm]

/-- The size of the actual cyclic quotient recovers its entire ideal of relations. -/
theorem read_annihilator_by_card (u : R) (hn : IsNilpotent u)
    (hunit : ∀ x : R, ¬ u ∣ x → IsUnit x) (I : Ideal R) (p ell : Nat)
    (hp : 2 ≤ p) (hres : Nat.card (R ⧸ PowIdeal u 1) = p)
    (hsize : Nat.card (R ⧸ I) = p ^ ell) :
    I = PowIdeal u ell := by
  classical
  obtain ⟨r,hr⟩ := all_ideals_powers u hn hunit I
  have hE : ∃ j : Nat, u^j ∈ I := by
    refine ⟨r, ?_⟩
    rw [hr]
    exact Ideal.mem_span_singleton_self _
  let d := Nat.find hE
  have hI : I = PowIdeal u d := by
    refine le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem I).2 (Nat.find_spec hE))
    rw [hr]
    apply powIdeal_anti u
    apply Nat.find_min' hE
    rw [hr]
    exact Ideal.mem_span_singleton_self _
  have hnonzero (j : Nat) (hj : j < d) : u^j ≠ 0 := by
    intro hz
    exact (Nat.find_min hE hj) (by rw [hz]; exact I.zero_mem)
  have hcard := exact_quotient_card u hn hunit d hnonzero
  rw [hres, ← hI, hsize] at hcard
  have heq : ell = d := Nat.pow_right_injective hp hcard
  simpa only [heq] using hI

theorem primitive_power_grade (u p v : R) (e n : Nat)
    (hu : u^e = p * v) (hv : IsUnit v) :
    Ideal.span ({p^n} : Set R) = PowIdeal u (e*n) := by
  have h : u^(e*n) = p^n * v^n := by rw [pow_mul,hu,mul_pow]
  have h' : Ideal.span ({p^n * v^n} : Set R) = PowIdeal p n :=
    powIdeal_of_unit_factor (hv.pow n)
  exact h'.symm.trans (by rw [PowIdeal,h])

theorem primitive_merges_ideals (u p v : R) (e ell t : Nat)
    (hu : u^e = p*v) (hv : IsUnit v) :
    Ideal.span ({p^t} : Set R) ⊔ PowIdeal u ell = PowIdeal u (min (e*t) ell) := by
  rw [primitive_power_grade u p v e t hu hv]
  by_cases hh : e*t ≤ ell
  · rw [min_eq_left hh, sup_eq_left.mpr (powIdeal_anti u hh)]
  · have hh' : ell ≤ e*t := by omega
    rw [min_eq_right hh', sup_eq_right.mpr (powIdeal_anti u hh')]

/-- The reflection on the residue line multiplies the coefficient by the parity sign. -/
theorem reflected_grade (τ : R →+* R) (u a : R) (hu : τ u = -u) (d : Nat) :
    τ (u^d*a) = (-1 : R)^d * (u^d * τ a) := by
  rw [map_mul, map_pow, hu, ← neg_one_mul u, mul_pow, mul_assoc]

theorem rotation_fixed_line (u : R) (hn : IsNilpotent u)
    (hunit : ∀ x : R, ¬ u ∣ x → IsUnit x) (d : Nat) (hnz : u^d ≠ 0) (x : R) :
    (Ideal.Quotient.mk (PowIdeal u (d+1)) (u*x) = 0) ↔ u^d ∣ x := by
  constructor
  · intro h
    by_cases hz : x = 0
    · simp [hz]
    obtain ⟨s, a, ha, hx⟩ := element_factor u hn hunit hz
    have hxp : u*x = u^(s+1)*a := by rw [hx, ← mul_assoc, pow_succ']
    have hmem : u^(s+1)*a ∈ PowIdeal u (d+1) := by
      rw [← hxp]
      exact Ideal.Quotient.eq_zero_iff_mem.1 h
    have hle : PowIdeal u (s+1) ≤ PowIdeal u (d+1) := by
      rw [← powIdeal_of_unit_factor ha]
      exact (Ideal.span_singleton_le_iff_mem _).2 hmem
    have hds : d ≤ s := by
      by_contra! hlt
      have hdiv : u^(d+1) ∣ u^d := Ideal.mem_span_singleton.1
        (hle (powIdeal_anti u (by omega : s+1 ≤ d) (Ideal.mem_span_singleton_self _)))
      obtain ⟨z,hz'⟩ := hdiv
      have hc : u^d * (1-u*z) = 0 := by
        rw [mul_sub,mul_one,← mul_assoc,← pow_succ,← hz',sub_self]
      exact hnz (((Commute.all u z).isNilpotent_mul_right hn).isUnit_one_sub.mul_left_eq_zero.mp hc)
    rw [hx]
    exact dvd_mul_of_dvd_left
      (Ideal.mem_span_singleton.1 (powIdeal_anti u hds (Ideal.mem_span_singleton_self _))) a
  · rintro ⟨a,rfl⟩
    apply Ideal.Quotient.eq_zero_iff_mem.2
    rw [← mul_assoc, ← pow_succ']
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)

theorem reflection_scalar_on_grade (τ : R →+* R) (u a : R) (hu : τ u = -u)
    (ha : u ∣ τ a - a) (d : Nat) :
    Ideal.Quotient.mk (PowIdeal u (d+1)) (τ (u^d*a)) =
      Ideal.Quotient.mk (PowIdeal u (d+1)) ((-1 : R)^d * (u^d*a)) := by
  rw [reflected_grade τ u a hu]
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
  obtain ⟨b,hb⟩ := ha
  have hh : (-1 : R)^d * (u^d * τ a) - (-1 : R)^d * (u^d * a) =
      u^(d+1) * ((-1 : R)^d*b) := by
    rw [← mul_sub, ← mul_sub, hb, pow_succ]
    ac_rfl
  rw [hh]
  exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)

theorem adjacent_width_starts_tail (ell q e : Nat)
    (h : min q e = min ell e) (hsmall : ell < e) : q = ell := by omega

theorem zero_growth_no_restart (q e : Nat) (h : min q e = 0) (he : e ≠ 0) :
    q = 0 := by omega

theorem primitive_local_norm_kernel (p e m ell : Nat) [Fact p.Prime]
    (u z : R) (hu : u^e = (p:R) * (1+u*z)) (hp : (p:R)^m = 0)
    (ρ : (R ⧸ PowIdeal u 1) ≃+* ZMod p) (I : Ideal R)
    (hsize : Nat.card (R ⧸ I) = p ^ ell) :
    I = PowIdeal u ell ∧
      ∀ t : Nat, Ideal.span ({(p:R)^t} : Set R) ⊔ I = PowIdeal u (min (e*t) ell) := by
  have hn : IsNilpotent u := ⟨e*m,isNilpotent_trace_uniformizer u (p:R) (1+u*z) e m hu hp⟩
  have hunit (x : R) (hx : ¬ u ∣ x) : IsUnit x := by
    let q := Ideal.Quotient.mk (PowIdeal u 1) x
    have hx0 : q ≠ 0 := by
      intro h
      exact hx (by simpa using (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)))
    have hx1 : ρ q ≠ 0 := fun h => hx0 (ρ.injective (h.trans (map_zero ρ).symm))
    apply residue_unit u hn x
    simpa only [RingEquiv.symm_apply_apply] using (isUnit_iff_ne_zero.mpr hx1).map ρ.symm
  have hc : Nat.card (R ⧸ PowIdeal u 1) = p := by
    rw [Nat.card_congr ρ.toEquiv, Nat.card_eq_fintype_card, ZMod.card]
  have hi := read_annihilator_by_card u hn hunit I p ell (Fact.out : p.Prime).two_le hc hsize
  exact ⟨hi, fun t => hi ▸ primitive_merges_ideals u (p:R) (1+u*z) e ell t hu
    ((Commute.all u z).isNilpotent_mul_right hn).isUnit_one_add⟩

/-- A strict observed increment starts the whole scalar tail, not just one step. -/
theorem adjacent_class_number_tail {A : Type*} (Q : Nat → A) (pact : A → A)
    (q e : Nat → Nat) (ell : Nat) (hobs : min (q 0) (e 0) = min ell (e 0))
    (hstart : ell < e 0) (hq : ∀ j, q (j+1) ≤ q j) (he : ∀ j, e j ≤ e (j+1))
    (hstep : ∀ j, q j < e j → Q (j+1) = pact (Q j)) :
    ∀ j, q j < e j ∧ Q j = pact^[j] (Q 0) := by
  have h0 : q 0 = ell := adjacent_width_starts_tail ell (q 0) (e 0) hobs hstart
  intro j
  induction j with
  | zero => exact ⟨h0 ▸ hstart, rfl⟩
  | succ j ih =>
    refine ⟨lt_of_le_of_lt (hq j) (lt_of_lt_of_le ih.1 (he j)), ?_⟩
    rw [hstep j ih.1, ih.2, Function.iterate_succ_apply']

#print axioms adjacent_class_number_tail
#print axioms primitive_local_norm_kernel
#print axioms read_annihilator_by_card
#print axioms primitive_merges_ideals
#print axioms rotation_fixed_line
#print axioms reflection_scalar_on_grade
#print axioms reflected_grade
#print axioms all_ideals_powers
#print axioms exact_grade
#print axioms exact_quotient_card
end WSS.CayleyChain
