import NativeGrayCompact
import NativeGrayMinimal
namespace NativeGraySharp
open NativePrimeGray NativeGrayCompact Omega.Fractran NativeGrayMinimal
noncomputable section
set_option maxHeartbeats 8000000

def small : List Rule :=
  ([(55,53),
    (54,55),
    (31,23),
    (29,28),
    (7,5),
    (14,15),
    (45,44),
    (13,29),
    (5,4),
    (12,8),
    (22,54),
    (6,7),
    (36,32),
    (20,16),
    (4,12),
    (59,43),
    (3,2),
    (25,27),
    (10,14),
    (50,58),
    (2,6),
    (41,33),
    (1,3),
    (8,9),
    (16,17),
    (32,0),
    (0,1)] : List (Fin 64 × Fin 64)).map
      fun e => ⟨code e.2 - 1, code e.1 - 1⟩

def prog := NativeGrayFixed.compile small
def X (i : Fin 64) := code (order i)
def follows (P : Program) := ∀ i : Fin 64, Step P (X i) (X (i+1))

theorem upper : follows prog ∧ (guards prog).length = 27 := by
  have a : ∀ i : Fin 64, verify (X i) (X (i+1)) small = true := by decide
  exact ⟨fun i => sound _ _ _ (a i),by decide⟩

def w (i : Fin 27) : Fin 64 :=
  (#[54,36,32,22,4,0,56,46,58,40,57,52,16,6,39,7,42,24,62,26,8,15,31,55,23,63,47] : Array (Fin 64))[i.val]'(by change i.val < 27; exact i.isLt)

def locate (n : ℕ) := inverse ⟨decode n % 64,Nat.mod_lt _ (by decide)⟩
abbrev conflict (i j : Fin 64) :=
  ∃ p ∈ ([2,3,5,7,11,13] : List ℕ), Nat.Prime p ∧ p ∣ X i ∧ ¬p ∣ X j ∧
    X (locate (X i/p)) = X i/p ∧ X (i+1) ≠ p*X (locate (X i/p)+1)

theorem pairs : ∀ i j : Fin 27, i ≠ j → conflict (w i) (w j) ∨ conflict (w j) (w i) := by
  decide

theorem lower (P : Program) (h : follows P) : 27 ≤ (guards P).length := by
  choose d hd rest using fun i : Fin 27 => descend _ _ _ (h (w i))
  have diff (i j : Fin 27) (a : conflict (w i) (w j)) : d i ≠ d j := by
    intro eq
    obtain ⟨p,_,hp,hi,hj,v,b⟩ := a
    obtain ⟨q,e,u⟩ := rest i
    obtain ⟨r,f,_⟩ := rest j
    rw [e] at hi
    have pq : p ∣ q := (hp.dvd_mul.mp hi).resolve_left fun pd =>
      hj (by rw [f,← eq]; exact dvd_mul_of_dvd_left pd _)
    obtain ⟨y,s⟩ := u p pq
    obtain ⟨t,l⟩ := s.resolve_right hp.ne_zero
    have z := h (locate (X (w i)/p))
    rw [v] at z
    exact b (l.trans (congrArg (p * ·) (t.deterministic z)))
  have inj : Function.Injective d := by
    intro i j e
    by_contra n
    exact (pairs i j n).elim (fun a => diff i j a e) (fun a => diff j i a e.symm)
  have sub : Finset.univ.image d ⊆ (guards P).toFinset := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mpr (hd i)
  simpa [Finset.card_image_of_injective _ inj] using
    (Finset.card_le_card sub).trans (List.toFinset_card_le _)

theorem same (n : ℕ) : run prog n 1 = run machine n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Omega.Fractran.advance prog (run prog n 1) =
      Omega.Fractran.advance machine (run machine n 1)
    rw [ih,trajectory,Omega.Fractran.advance,Omega.Fractran.advance,tick]
    let i : Fin 64 := ⟨n%64,Nat.mod_lt _ (by decide)⟩
    have e : step prog (position n) = step machine (position n) :=
      (upper.1 i).sound.trans (sound _ _ _ (certificate.2 i).2).sound.symm
    rw [e,tick]

#print axioms same
#print axioms lower
#print axioms pairs
#print axioms upper
end
end NativeGraySharp
