import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace NativeSlotCollision
abbrev V := Fin 18 → ℝ

def Reach (r : ℝ) (x z : V) :=
  ∃ (c : ℝ) (a b : V), |c| ≤ r ∧ ∀ i, |a i| ≤ r ∧ |b i| ≤ r ∧
    z i = x i + a i + b i - 2*c

def Close (r : ℝ) (x y : V) :=
  (∀ i, |x i-y i| ≤ 8*r) ∧
  ∀ i j, |(x i-y i)-(x j-y j)| ≤ 8*r

theorem centered (r : ℝ) (x y : V) (p : 0 ≤ r) (h : Close r x y) :
    ∃ c : ℝ, |c| ≤ 4*r ∧ ∀ i, |x i-y i-c| ≤ 4*r := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 18))
    (fun i => x i-y i) Finset.univ_nonempty
  refine ⟨max (-4*r) (x k-y k-4*r),?_,?_⟩
  · rw [abs_le]
    constructor
    · exact le_trans (by linarith) (le_max_left _ _)
    exact max_le (by linarith) (by linarith [abs_le.mp (h.1 k)])
  intro i
  have u := hk i (Finset.mem_univ _)
  rw [abs_le]
  constructor
  · rw [le_sub_comm]
    exact max_le (by linarith [abs_le.mp (h.1 i)]) (by linarith [abs_le.mp (h.2 k i)])
  linarith [le_max_right (-4*r) (x k-y k-4*r)]

theorem collision (r : ℝ) (x y : V) (p : 0 ≤ r) :
    (∃ z, Reach r x z ∧ Reach r y z) ↔ Close r x y := by
  constructor
  · rintro ⟨z,⟨c,a,b,hc,hx⟩,⟨d,u,v,hd,hy⟩⟩
    have l (i) : |x i-y i-2*(c-d)| ≤ 4*r := by
      obtain ⟨ha,hb,e⟩ := hx i
      obtain ⟨hu,hv,f⟩ := hy i
      rw [abs_le]
      constructor <;> linarith [abs_le.mp ha,abs_le.mp hb,abs_le.mp hu,abs_le.mp hv]
    constructor
    · intro i
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (l i),abs_le.mp hc,abs_le.mp hd]
    intro i j
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (l i),abs_le.mp (l j)]
  intro h
  obtain ⟨c,hc,l⟩ := centered r x y p h
  let a := fun i => (x i-y i-c)/4
  have b (i) : |a i| ≤ r := by
    unfold a
    rw [abs_le]
    constructor <;> linarith [abs_le.mp (l i)]
  refine ⟨fun i => (x i+y i)/2,⟨c/4,fun i => -a i,fun i => -a i,?_,?_⟩,
    ⟨-c/4,a,a,?_,?_⟩⟩
  · rw [abs_le]; constructor <;> linarith [abs_le.mp hc]
  · intro i
    refine ⟨by rw [abs_neg]; exact b i,by rw [abs_neg]; exact b i,?_⟩
    unfold a
    ring
  · rw [abs_le]; constructor <;> linarith [abs_le.mp hc]
  intro i
  refine ⟨b i,b i,?_⟩
  unfold a
  ring

theorem decoder {I : Type} (f : I → V) (hit : I → Fin 18 → Prop)
    (r : ℝ) (p : 0 ≤ r) :
    (∃ D : V → Fin 18 → Prop, ∀ u z, Reach r (f u) z → ∀ k, D z k ↔ hit u k) ↔
    ∀ u v, Close r (f u) (f v) → ∀ k, hit u k ↔ hit v k := by
  constructor
  · rintro ⟨D,h⟩ u v l k
    obtain ⟨z,a,b⟩ := (collision r _ _ p).mpr l
    exact (h u z a k).symm.trans (h v z b k)
  intro h
  refine ⟨fun z k => ∃ u, Reach r (f u) z ∧ hit u k,?_⟩
  intro u z a k
  constructor
  · rintro ⟨v,b,l⟩
    exact (h v u ((collision r _ _ p).mp ⟨z,b,a⟩) k).mp l
  exact fun l => ⟨u,a,l⟩

#print axioms collision
#print axioms decoder
end NativeSlotCollision
