import NativeGrayFixed
namespace NativeGrayMinimal
open NativeGrayFixed NativePrimeGray Omega.Fractran
noncomputable section

def guards : Program → List ℕ
  | .nil => []
  | .cons r t => r.denominator :: guards t

theorem descend (P : Program) (n m : ℕ) (h : Step P n m) :
    ∃ d ∈ guards P, ∃ q, n = d*q ∧ ∀ p : ℕ, p ∣ q →
      ∃ y, Step P (n/p) y ∧ m = p*y ∨ p = 0 := by
  induction P with
  | nil => exact False.elim h
  | cons r t ih =>
    rcases h with ⟨q,a,b⟩ | ⟨no,h⟩
    · refine ⟨_,List.mem_cons_self,q,a.symm,?_⟩
      rintro p ⟨k,rfl⟩
      by_cases hp : p = 0
      · exact ⟨0,Or.inr hp⟩
      have e : n = p * (r.denominator*k) := by
        rw [← a]; exact mul_left_comm _ _ _
      rw [e,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp)]
      exact ⟨_,Or.inl ⟨Step.fire (q := k) rfl,by rw [← b]; exact Nat.mul_assoc p k r.numerator⟩⟩
    · obtain ⟨d,hd,q,e,u⟩ := ih h
      refine ⟨d,List.mem_cons_of_mem _ hd,q,e,?_⟩
      intro p hp
      obtain ⟨y,a⟩ := u p hp
      refine ⟨y,a.imp_left fun b => ⟨Step.skip ?_ b.1,b.2⟩⟩
      rintro ⟨k,hk⟩
      apply no
      refine ⟨k*p,?_⟩
      change r.denominator * k = n / p at hk
      change r.denominator * (k*p) = n
      rw [← mul_assoc,hk,Nat.div_mul_cancel (dvd_trans hp (show q ∣ n by rw [e]; exact dvd_mul_left _ _))]

def x (i : Fin 64) := code (gray i)
def idx (n : ℕ) : Fin 64 := back ⟨decode n % 64,Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
theorem separation : ∀ i : Fin 64, ∀ p ∈ ([2,3,5,7,11,13] : List ℕ),
    p ∣ x i → x (idx (x i/p)) = x i/p ∧ x (i+1) ≠ p*x (idx (x i/p)+1) := by
  decide

def realizes (P : Program) := ∀ i : Fin 64, Step P (x i) (x (i+1))

theorem necessary (P : Program) (h : realizes P) (i : Fin 64) : x i ∈ guards P := by
  obtain ⟨d,hd,q,e,u⟩ := descend _ _ _ (h i)
  by_cases one : q = 1
  · rw [e,one,mul_one]; exact hd
  obtain ⟨p,hp,hq⟩ := Nat.exists_prime_and_dvd one
  have a : x i ∣ 30030 := Nat.dvd_of_mod_eq_zero (edges i).2.1
  have b : p ∣ 30030 := dvd_trans hq (dvd_trans (by rw [e]; exact dvd_mul_left _ _) a)
  have mem : p ∈ ([2,3,5,7,11,13] : List ℕ) := by
    rw [show 30030 = 2*3*5*7*11*13 by decide] at b
    simp only [hp.dvd_mul] at b
    have t : ∀ k : ℕ, Nat.Prime k → p ∣ k → p = k :=
      fun k hk v => (Nat.prime_dvd_prime_iff_eq hp hk).mp v
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases b with ((((v|v)|v)|v)|v)|v <;> have := t _ (by first | exact Nat.prime_two | decide) v <;> aesop
  obtain ⟨y,r⟩ := u p hq
  obtain ⟨s,l⟩ := r.resolve_right hp.ne_zero
  obtain ⟨v,w⟩ := separation i p mem (dvd_trans hq (by rw [e]; exact dvd_mul_left _ _))
  have j := h (idx (x i/p))
  rw [v] at j
  exact False.elim (w (l.trans (congrArg (p * ·) (s.deterministic j))))

theorem minimal (P : Program) (h : realizes P) : 64 ≤ (guards P).length := by
  have inj : Function.Injective x := uniqueCode.comp cycle.injective
  have sub : Finset.univ.image x ⊆ (guards P).toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (necessary P h i)
  simpa [Finset.card_image_of_injective _ inj] using
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem attained : realizes machine ∧ (guards machine).length = 64 :=
  ⟨fun i => sound _ _ _ (certificate i),by decide⟩

#print axioms minimal
#print axioms attained
#print axioms descend
#print axioms separation
end
end NativeGrayMinimal
