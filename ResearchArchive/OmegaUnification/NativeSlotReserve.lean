import NativeSlotCost
namespace NativeSlotReserve
open NativeSlotCost NativeSlotAbsorb Filter Asymptotics
noncomputable section

def mass (p : ℝ) (k : ℕ) := p^k * (1-p)^(6-k)

theorem floorMass (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/2) (k m : ℕ) (le : k ≤ m) :
    p^m / 64 ≤ mass p k := by
  have a := pow_le_pow_of_le_one hp (by linarith : p ≤ 1) le
  have b := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (show 6-k ≤ 6 by omega)
  have t := b.trans (pow_le_pow_left₀ (by norm_num) (by linarith : (1:ℝ)/2 ≤ 1-p) _)
  unfold mass
  convert mul_le_mul a t (by positivity) (by positivity) using 1
  ring

theorem weighted (p : ℝ) (hp : 0 ≤ p) (hu : p ≤ 1/2) (k m : ℕ) (le : k ≤ m)
    (c D w : ℝ) (h : 0 ≤ c*D) (hw : c*D ≤ w) :
    c/64 * D * p^m ≤ w * mass p k := by
  have t := floorMass p hp hu k m le
  have e := mul_le_mul hw t (by positivity) (h.trans hw)
  linarith

theorem retained {p D L : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 0 ≤ p n ∧ p n ≤ 1/2)
    (hd : ∀ᶠ n in atTop, 0 ≤ D n) (hl : ∀ᶠ n in atTop, 0 ≤ L n)
    (hD : p =o[atTop] D) (hL : p =o[atTop] (fun n => D n * L n))
    (B c e : ℝ) (hb : 0 ≤ B) (hc : 0 < c) (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ (i j : ℕ) (w u shift : ℝ) (loss : Fin 22 → ℝ),
      i ≤ 2 → j ≤ 3 → c * D n ≤ w → e * (D n * L n) ≤ u →
      |shift| ≤ cost (p n) → (∀ a, loss a ≤ B * p n ^ 4) →
      w * mass (p n) i / 2 ≤ w * mass (p n) i + shift ∧
      u * mass (p n) j / 2 ≤ u * mass (p n) j - ∑ a, loss a := by
  have t := simultaneous (hp.mono fun _ h => h.1) hd hl hD hL 2376 B (c/64) (e/64)
    (by norm_num) hb (by positivity) (by positivity)
  filter_upwards [hp,hd,hl,t] with n a b l r
  intro i j w u shift loss hi hj hw hu hs h
  exact r _ _ shift loss
    (weighted _ a.1 a.2 _ _ hi c _ _ (by positivity) hw)
    (weighted _ a.1 a.2 _ _ hj e _ _ (by positivity) hu)
    (hs.trans (bound _ a.1 (by linarith [a.2]))) h

#print axioms retained
end
end NativeSlotReserve
