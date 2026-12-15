import NativeSlotQuadratic
namespace NativeSlotPairs
open NativeSlotQuadratic
noncomputable section
abbrev Slot := Fin 6
abbrev History := Slot → Bool

def delta (A B : History) (i : Slot) : ℤ := (if A i then 1 else 0) - (if B i then 1 else 0)
def lag (A B : History) := (∑ i, delta A B i).natAbs
def support (A B : History) := Finset.univ.filter fun i => A i ≠ B i
def cross (d : Slot → ℝ) := ∑ i, ∑ j, if i < j then d i*d j else 0

theorem algebra (d : Slot → ℝ) :
    2*cross d = (∑ i, d i)^2 - ∑ i, (d i)^2 := by
  unfold cross
  norm_num [Fin.sum_univ_succ]
  ring

theorem pairs (A B : History) :
    2*cross (fun i => delta A B i) = square (lag A B) - (support A B).card := by
  have h : (∑ i, (delta A B i : ℝ)^2) = ((support A B).card:ℝ) := by
    unfold support
    rw [← Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro i _
    unfold delta
    cases A i <;> cases B i <;> norm_num
  rw [algebra,h]
  unfold square lag
  rw [← Int.cast_sum]
  generalize (∑ i, delta A B i) = n
  cases n <;> simp
  ring

theorem thin (A B : History) (h : (support A B).card < 2) :
    cross (fun i => delta A B i) = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split
  next lt =>
    by_cases a : A i = B i
    · simp [delta,a]
    by_cases b : A j = B j
    · simp [delta,b]
    have s : ({i,j} : Finset Slot) ⊆ support A B := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp_all [support]
    have c := Finset.card_le_card s
    simp [lt.ne] at c
    omega
  next => rfl

def average (A B : History) (J s v : ℝ) :=
  J - 2*s/15 * v^((support A B).card-2) * cross (fun i => delta A B i)

theorem contribution (A B : History) (J s v g : ℝ) (hs : 0 < s) :
    let m := 30*g*v^2/s
    let h := (support A B).card
    m*average A B J s v = m*J - 2*g*(square (lag A B)-h)*v^h := by
  dsimp only [average]
  rw [← pairs]
  by_cases h : (support A B).card < 2
  · rw [thin A B h]
    ring
  have t : v^((support A B).card-2)*v^2 = v^(support A B).card := by
    rw [← pow_add,Nat.sub_add_cancel (by omega)]
  rw [← t]
  field_simp
  ring

theorem restored (A B : History) (J s v g z : ℝ) (hs : 0 < s) (hz : 0 < z)
    (F : ℕ → ℝ) :
    let m := 30*g*v^2/s
    let j := lag A B
    let h := (support A B).card
    adjusted z g F j/z*v^h - m*J + m*average A B J s v - 2*g*h*v^h = F j/z*v^h :=
  restore _ _ _ _ _ _ hz _ _ _ (contribution A B J s v g hs)

#print axioms contribution
#print axioms restored
#print axioms pairs
#print axioms thin
end
end NativeSlotPairs
