import NativeSlotFloors
import NativeSlotComplement
import NativeSlotRatio
namespace NativeSlotRetention
open Real Filter Asymptotics NativeSlotFloors NativeSlotTail NativeSlotWeights
open NativeSlotComplement NativeSlotCost NativeSlotReserve NativeSlotRatio
open scoped Topology
noncomputable section

def provisional (p g v β q w : ℝ) (r : Fin 22 → Fin 15 → ℝ)
    (a b : Fin 22 → Fin 15 → Bool) (k : Fin 22 → ℕ) (m : Fin 22) :=
  w + g*(k m*((1-p)/p)+(6-(k m:ℝ))*(p/(1-p))-6) -
    ∑ i, debit p g v β q (r m i) (a m i) (b m i)

theorem retain (T D p : ℕ → ℝ)
    (hd : ∀ᶠ n in atTop, 0 < D n)
    (hD : Tendsto D atTop (𝓝 0)) (hT : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => T n*D n / log (1/D n)) atTop (𝓝 (2/(π*coeff 6))))
    (hp : ∀ᶠ n in atTop, 0 < p n ∧ p n ≤ 1/2) (hs : p =o[atTop] D)
    (β C : ℝ) (hb : 0 < β) (hc : 0 ≤ C)
    (r : Fin 22 → Fin 15 → ℝ) (hr : ∀ m i, 0 < r m i) :
    ∀ᶠ n in atTop, ∀ (i j mode : ℕ) (g v q w shift : ℝ)
      (a b : Fin 22 → Fin 15 → Bool) (k : Fin 22 → ℕ) (site : Fin 22 → Option Bool),
      1 ≤ mode → mode ≤ 11 → mode ≠ 6 → i ≤ 2 → j ≤ 3 →
      0 ≤ g → g ≤ C*p n*√(p n) → v^2 ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ w →
      |shift| ≤ cost (p n) → (∀ m, 4 ≤ k m ∧ k m ≤ 6) →
      let u := W T D n mode
      u * mass (p n) i / 2 ≤ u * mass (p n) i + shift ∧
      u * mass (p n) j / 2 ≤ u * mass (p n) j -
        ∑ m, loss (p n) (k m) (provisional (p n) g v β q w r a b k m) mode (site m) := by
  have hz := NativeSlotSequence.positive
  have e : 0 < log (3/2)/(96*Z) := div_pos (log_pos (by norm_num)) (by positivity)
  have B : 0 ≤ NativeSlotRatio.budget C β r := by
    unfold NativeSlotRatio.budget
    refine add_nonneg (by positivity) (Finset.sum_nonneg fun m _ => Finset.sum_nonneg fun i _ => ?_)
    have := hr m i
    positivity
  have t := repaired (L := fun _ => 1) (hp.mono fun _ h => ⟨h.1.le,h.2⟩)
    (hd.mono fun _ h => h.le) (Eventually.of_forall fun _ => zero_le_one)
    hs (by simpa using hs) _ _ _ B e e
  have z := hs.trans_tendsto hD
  have small : ∀ᶠ n in atTop, ∀ m i, p n*(r m i)^2 ≤ 1/2 := by
    apply eventually_all.mpr
    intro m
    apply eventually_all.mpr
    intro i
    have l := z.mul_const ((r m i)^2)
    rw [zero_mul] at l
    exact (l.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))).mono fun _ h => le_of_lt h
  filter_upwards [hp,common T D hd hD hT hx,t,small] with n h f y s
  intro i j mode g v q w shift a b k site l d ne hi hj hg gc hv hq qu hw sh hk
  have u := (f mode (by exact_mod_cast l) (by exact_mod_cast d) (by exact_mod_cast ne)).2
  have R := (NativeSlotRatio.uniform _ _ _ _ _ _ _ r h.1 h.2 hr s hb hq qu hv hg gc hc hw).2
  exact y i j mode _ _ shift k (provisional (p n) g v β q w r a b k) site hi hj u
    (by simpa using u) sh (fun m => ⟨(hk m).1,R m (a m) (b m) (k m) (hk m).2⟩)

#print axioms retain
end
end NativeSlotRetention
