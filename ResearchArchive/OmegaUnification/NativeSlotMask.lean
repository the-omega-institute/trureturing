import NativeSlotSpectralGate
namespace NativeSlotMask
open NativeSlotPairs NativeSlotSpectralGate
noncomputable section
abbrev Mask := Finset Slot

def bit (H : Mask) (i : Slot) : ℝ := if i ∈ H then -1 else 1
def chi (H M : Mask) := ∏ i ∈ M, bit H i
def prob (p : Slot → ℝ) (M : Mask) :=
  (∏ i ∈ M, p i)*(∏ i ∈ Finset.univ \ M, (1-p i))
def readout (p : Slot → ℝ) (H : Mask) :=
  ∑ M ∈ Finset.univ.powerset, prob p M * chi H M

theorem product (p : Slot → ℝ) (H : Mask) :
    readout p H = ∏ i ∈ H, (1-2*p i) := by
  have e (i : Slot) : p i * bit H i + (1-p i) = if i ∈ H then 1-2*p i else 1 := by
    unfold bit
    split <;> ring
  have h := Finset.prod_add (s := (Finset.univ : Mask)) (fun i => p i * bit H i) (fun i => 1-p i)
  simp_rw [e] at h
  rw [← Finset.prod_filter] at h
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro M _
  unfold prob chi
  rw [Finset.prod_mul_distrib]
  ring

theorem total (p : Slot → ℝ) :
    (∑ M ∈ Finset.univ.powerset, prob p M) = 1 := by
  simpa [readout,chi,bit] using product p ∅

def fair (p : ℝ) (j i : Slot) := if i = j then (1:ℝ)/2 else p
def flip (M : Mask) (i : Slot) := if i ∈ M then M.erase i else insert i M

theorem toggle (H M : Mask) (i : Slot) : chi H (flip M i) = bit H i * chi H M := by
  unfold flip chi
  split
  next h =>
    have e := Finset.mul_prod_erase M (bit H) h
    have t : bit H i * bit H i = 1 := by unfold bit; split <;> norm_num
    rw [← e,← mul_assoc,t,one_mul]
  next h => rw [Finset.prod_insert h]

theorem late (A B : History) (p : ℝ) (i j : Slot) :
    readout (fair p j) (support A B) =
      outer (rest A B i j) p * base A B (1-2*p) i j := by
  rw [product,mean]
  unfold base rest
  by_cases h : A j = B j
  · have n : j ∉ support A B := by simp [support,h]
    have e : (∏ t ∈ support A B, (1-2*fair p j t)) =
        ∏ _t ∈ support A B, (1-2*p) := by
      apply Finset.prod_congr rfl
      intro t ht
      rw [fair,ite_eq_right (show t ≠ j by intro eq; subst t; contradiction)]
    rw [e,Finset.prod_const,ite_eq_left h,Finset.erase_eq_of_notMem
      (show j ∉ (support A B).erase i from fun a => n (Finset.mem_of_mem_erase a))]
    split
    next a => rw [Finset.erase_eq_of_notMem (by simp [support,a]),mul_one]
    next a =>
      have u : i ∈ support A B := by simp [support,a]
      rw [Finset.card_erase_of_mem u,← pow_succ,Nat.sub_add_cancel (Finset.card_pos.mpr ⟨i,u⟩)]
  · rw [ite_eq_right h,mul_zero]
    apply Finset.prod_eq_zero (show j ∈ support A B by simp [support,h])
    norm_num [fair]

def move (p g : ℝ) (H : Mask) :=
  g * ∑ i : Slot, ∑ M ∈ Finset.univ.powerset,
    prob (fun _ => p) M * (chi H (flip M i) - chi H M)

theorem translate (p g : ℝ) (H : Mask) :
    move p g H = -2*g*H.card*(1-2*p)^H.card := by
  have e (i : Slot) (M : Mask) :
      prob (fun _ => p) M * (chi H (flip M i) - chi H M) =
      (bit H i-1)*(prob (fun _ => p) M * chi H M) := by rw [toggle]; ring
  have t : (∑ i : Slot, (bit H i-1)) = -2*(H.card:ℝ) := by
    have u (i : Slot) : bit H i-1 = if i ∈ H then (-2:ℝ) else 0 := by
      unfold bit
      split <;> norm_num
    simp_rw [u]
    rw [← Finset.sum_filter]
    simp
    ring
  unfold move
  simp_rw [e,← Finset.mul_sum]
  rw [← Finset.sum_mul,t]
  change g * (_ * readout (fun _ => p) H) = _
  rw [product,Finset.prod_const]
  ring

theorem realized (A B : History) (x y p g z : ℝ) (h : x^2+y^2=1) (hp : y^2 = p)
    (hs : 0 < -(x*y)) (hz : 0 < z) (F : ℕ → ℝ) :
    let v := 1-2*p
    let m := 30*g*v^2/(-(x*y))
    let j := lag A B
    let H := support A B
    NativeSlotQuadratic.adjusted z g F j/z*v^H.card -
      m*avg (fun _ j => readout (fair p j) H) +
      m*observed A B x y p + move p g H = F j/z*v^H.card := by
  have r : avg (fun _ j => readout (fair p j) (support A B)) = reference A B p := by
    unfold reference
    apply congrArg avg
    funext i j
    exact late A B p i j
  dsimp only
  rw [r,translate]
  convert restoreGate A B x y p g z h hp hs hz F using 1
  ring

theorem nonneg (p : Slot → ℝ) (h : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (M : Mask) :
    0 ≤ prob p M :=
  mul_nonneg (Finset.prod_nonneg fun i _ => (h i).1)
    (Finset.prod_nonneg fun i _ => sub_nonneg.mpr (h i).2)

#print axioms nonneg
#print axioms realized
#print axioms translate
#print axioms late
#print axioms toggle
#print axioms product
#print axioms total
end
end NativeSlotMask
