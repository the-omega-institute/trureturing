/- GID: D5/S3/Arith/CyclotomicFields/SynchronizedTraceRectangles
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/SynchronizedTraceRectangles
   mirror-E: none(waiver:exact-finite-mathematical-certificate)
   anchors: []
   utility: none
   digest: Exact simultaneous sum-difference congruence rectangle count for arbitrary positive divisors of a common modulus. -/
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic

namespace D5.S3.Arith.CyclotomicFields.SynchronizedTraceRectangles

def rectangleMap {M D E : ℕ} (hD : D ∣ M) (hE : E ∣ M) :
    (ZMod M × ZMod M) →+ (ZMod D × ZMod E) :=
  ((ZMod.castHom hD (ZMod D)).toAddMonoidHom.comp
    (AddMonoidHom.fst _ _ - AddMonoidHom.snd _ _)).prod
  ((ZMod.castHom hE (ZMod E)).toAddMonoidHom.comp
    (AddMonoidHom.fst _ _ + AddMonoidHom.snd _ _))

theorem rectangleMap_int {M D E : ℕ} (hD : D ∣ M) (hE : E ∣ M) (k l : ℤ) :
    rectangleMap hD hE ((k : ZMod M), (l : ZMod M)) =
    ((↑(k-l) : ZMod D), (↑(k+l) : ZMod E)) := by
  ext <;> simp [rectangleMap, ← Int.cast_sub, ← Int.cast_add]

theorem integer_halves (a b : ℤ) (h : (a+b) % 2 = 0) :
    ∃ k l : ℤ, k-l=a ∧ k+l=b := by
  refine ⟨(a+b)/2, (b-a)/2, ?_, ?_⟩ <;> omega

theorem rectangleMap_surjective {M D E : ℕ} (hD : D ∣ M) (hE : E ∣ M)
    (h : D % 2 = 1 ∨ E % 2 = 1) : Function.Surjective (rectangleMap hD hE) := by
  rintro ⟨x,y⟩
  obtain ⟨a, ha⟩ := ZMod.intCast_surjective x
  obtain ⟨b, hb⟩ := ZMod.intCast_surjective y
  by_cases h0 : (a+b) % 2 = 0
  · obtain ⟨k,l,hk,hl⟩ := integer_halves a b h0
    exact ⟨(↑k,↑l), by rw [rectangleMap_int,hk,hl,ha,hb]⟩
  · rcases h with h | h
    · have h1 : (a + (D : ℤ) + b) % 2 = 0 := by omega
      obtain ⟨k,l,hk,hl⟩ := integer_halves (a+D) b h1
      refine ⟨(↑k,↑l), ?_⟩
      rw [rectangleMap_int,hk,hl,hb]
      simp [ha]
    · have h1 : (a + (b + (E : ℤ))) % 2 = 0 := by omega
      obtain ⟨k,l,hk,hl⟩ := integer_halves a (b+E) h1
      refine ⟨(↑k,↑l), ?_⟩
      rw [rectangleMap_int,hk,hl,ha]
      simp [hb]

theorem rectangleMap_card_odd {M D E : ℕ} [NeZero M] [NeZero D] [NeZero E]
    (hD : D ∣ M) (hE : E ∣ M) (h : D % 2 = 1 ∨ E % 2 = 1) :
    Nat.card (rectangleMap hD hE).ker * (D*E) = M*M := by
  have hh := AddSubgroup.card_ker_mul_card_of_surjective (rectangleMap_surjective hD hE h)
  simpa only [Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card] using hh

def parityMap {D E : ℕ} (hD : 2 ∣ D) (hE : 2 ∣ E) :
    (ZMod D × ZMod E) →+ ZMod 2 :=
  (ZMod.castHom hD (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.fst _ _) +
  (ZMod.castHom hE (ZMod 2)).toAddMonoidHom.comp (AddMonoidHom.snd _ _)

theorem parityMap_surjective {D E : ℕ} (hD : 2 ∣ D) (hE : 2 ∣ E) :
    Function.Surjective (parityMap hD hE) := by
  intro x
  obtain ⟨a,ha⟩ := ZMod.castHom_surjective hD x
  exact ⟨(a,0), by simpa [parityMap] using ha⟩

theorem parityMap_int {D E : ℕ} (hD : 2 ∣ D) (hE : 2 ∣ E) (a b : ℤ) :
    parityMap hD hE ((a : ZMod D), (b : ZMod E)) = (↑(a+b) : ZMod 2) := by
  simp [parityMap]

theorem rectangleMap_range_even {M D E : ℕ} (hD : D ∣ M) (hE : E ∣ M)
    (hD2 : 2 ∣ D) (hE2 : 2 ∣ E) :
    (rectangleMap hD hE).range = (parityMap hD2 hE2).ker := by
  ext z
  rcases z with ⟨x,y⟩
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨⟨u,v⟩,h⟩
    obtain ⟨k,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨l,rfl⟩ := ZMod.intCast_surjective v
    rw [rectangleMap_int] at h
    rw [← h, parityMap_int]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
    push_cast
    exact ⟨k, by ring⟩
  · intro h
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective x
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective y
    rw [parityMap_int] at h
    have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (a+b) 2).1 h
    norm_num at hh
    have hh' := Int.dvd_iff_emod_eq_zero.mp hh
    obtain ⟨k,l,hk,hl⟩ := integer_halves a b hh'
    exact ⟨(↑k,↑l), by rw [rectangleMap_int,hk,hl]⟩

theorem rectangleMap_card_even {M D E : ℕ} [NeZero M] [NeZero D] [NeZero E]
    (hD : D ∣ M) (hE : E ∣ M) (hD2 : 2 ∣ D) (hE2 : 2 ∣ E) :
    Nat.card (rectangleMap hD hE).ker * (D*E) = 2 * (M*M) := by
  have h1 := AddSubgroup.card_ker_mul_card_range (rectangleMap hD hE)
  rw [rectangleMap_range_even hD hE hD2 hE2] at h1
  have h2 := AddSubgroup.card_ker_mul_card_of_surjective (parityMap_surjective hD2 hE2)
  have a : Nat.card (rectangleMap hD hE).ker * Nat.card (parityMap hD2 hE2).ker = M*M := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card] using h1
  have b : Nat.card (parityMap hD2 hE2).ker * 2 = D*E := by
    simpa only [Nat.card_eq_fintype_card,Fintype.card_prod,ZMod.card] using h2
  rw [← b, ← mul_assoc, a, mul_comm]

theorem rectangleMap_kernel_iff {M D E : ℕ} (hD : D ∣ M) (hE : E ∣ M)
    (x : ZMod M × ZMod M) :
    x ∈ (rectangleMap hD hE).ker ↔
      ZMod.castHom hD (ZMod D) (x.1 - x.2) = 0 ∧
      ZMod.castHom hE (ZMod E) (x.1 + x.2) = 0 := by
  rw [AddMonoidHom.mem_ker]
  simp [rectangleMap, Prod.ext_iff, ZMod.cast_sub hD]

theorem rectangle_card_exact {M D E : ℕ} [NeZero M] [NeZero D] [NeZero E]
    (hD : D ∣ M) (hE : E ∣ M) :
    Nat.card (rectangleMap hD hE).ker * (D*E) =
      (if 2 ∣ D ∧ 2 ∣ E then 2 else 1) * (M*M) := by
  split_ifs with h
  · exact rectangleMap_card_even hD hE h.1 h.2
  · rw [one_mul]
    apply rectangleMap_card_odd hD hE
    simp only [Nat.dvd_iff_mod_eq_zero] at h
    omega

end D5.S3.Arith.CyclotomicFields.SynchronizedTraceRectangles
