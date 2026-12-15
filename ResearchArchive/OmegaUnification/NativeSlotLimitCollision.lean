import NativeSlotCollision
namespace NativeSlotLimitCollision
open NativeSlotCollision

variable {I : Type}

def Approaches (f : I → ℝ → V) (g : I → V) :=
  ∀ u ε, 0 < ε → ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d →
    ∀ i, |f u t i - g u i| ≤ ε

def Dynamic (f : I → ℝ → V) (hit : I → Fin 18 → Prop) (r : ℝ) :=
  ∃ D : ℝ → V → Fin 18 → Prop, ∀ u, ∃ d : ℝ, 0 < d ∧
    ∀ t : ℝ, 0 < t → t < d → ∀ z, Reach r (f u t) z → ∀ k, D t z k ↔ hit u k

def Static (g : I → V) (hit : I → Fin 18 → Prop) (r : ℝ) :=
  ∃ D : V → Fin 18 → Prop, ∀ u z, Reach r (g u) z → ∀ k, D z k ↔ hit u k

theorem absorb {x y z : V} {r s : ℝ} (rs : r < s)
    (h : ∀ i, |x i-y i| ≤ s-r) (a : Reach r x z) : Reach s y z := by
  obtain ⟨c,u,v,p,b⟩ := a
  refine ⟨c,fun i => u i+(x i-y i),v,p.trans rs.le,?_⟩
  intro i
  obtain ⟨l,m,n⟩ := b i
  exact ⟨(abs_add_le _ _).trans (by linarith [h i]),m.trans rs.le,by linarith⟩

theorem forward {f : I → ℝ → V} {g : I → V} {hit : I → Fin 18 → Prop}
    (a : Approaches f g) {r s : ℝ} (rs : r < s) (ok : Static g hit s) :
    Dynamic f hit r := by
  obtain ⟨D,h⟩ := ok
  refine ⟨fun _ => D,?_⟩
  intro u
  obtain ⟨d,p,b⟩ := a u (s-r) (sub_pos.mpr rs)
  exact ⟨d,p,fun t pt lt z w => h u z (absorb rs (b t pt lt) w)⟩

theorem reverse {f : I → ℝ → V} {g : I → V} {hit : I → Fin 18 → Prop}
    (a : Approaches f g) {r s : ℝ} (p : 0 ≤ r) (rs : r < s) (ok : Dynamic f hit s) :
    Static g hit r := by
  obtain ⟨D,h⟩ := ok
  apply (decoder g hit r p).mpr
  intro u v near k
  obtain ⟨z,l,m⟩ := (collision r _ _ p).mpr near
  have step (w : I) (hw : Reach r (g w) z) :
      ∃ d : ℝ, 0 < d ∧ ∀ t : ℝ, 0 < t → t < d → (D t z k ↔ hit w k) := by
    obtain ⟨d,pd,b⟩ := a w (s-r) (sub_pos.mpr rs)
    obtain ⟨e,pe,c⟩ := h w
    refine ⟨min d e,lt_min pd pe,?_⟩
    intro t pt lt
    obtain ⟨i,j⟩ := lt_min_iff.mp lt
    exact c t pt j z (absorb rs (fun n => by rw [abs_sub_comm]; exact b t pt i n) hw) k
  obtain ⟨d,pd,b⟩ := step u l
  obtain ⟨e,pe,c⟩ := step v m
  obtain ⟨t,pt,ht⟩ := exists_between (lt_min pd pe)
  obtain ⟨i,j⟩ := lt_min_iff.mp ht
  exact (b t pt i).symm.trans (c t pt j)

theorem sameBounds {f : I → ℝ → V} {g : I → V} (hit : I → Fin 18 → Prop)
    (a : Approaches f g) (R : ℝ) (p : 0 ≤ R) :
    (∀ s, 0 ≤ s → Dynamic f hit s → s ≤ R) ↔
    (∀ s, 0 ≤ s → Static g hit s → s ≤ R) := by
  constructor
  · intro h s _ ok
    by_contra! lt
    obtain ⟨r,l,u⟩ := exists_between lt
    exact l.not_ge (h r (p.trans l.le) (forward a u ok))
  intro h s _ ok
  by_contra! lt
  obtain ⟨r,l,u⟩ := exists_between lt
  exact l.not_ge (h r (p.trans l.le) (reverse a (p.trans l.le) u ok))

theorem limitCriterion {f : I → ℝ → V} {g : I → V} (hit : I → Fin 18 → Prop)
    (a : Approaches f g) (R : ℝ) (p : 0 ≤ R) :
    (∀ s, 0 ≤ s → Dynamic f hit s → s ≤ R) ↔
    ∀ s > R, ∃ u v, Close s (g u) (g v) ∧ ∃ k, ¬(hit u k ↔ hit v k) := by
  rw [sameBounds hit a R p]
  constructor
  · intro h s l
    by_contra! bad
    apply l.not_ge
    apply h s (p.trans l.le)
    exact (decoder g hit s (p.trans l.le)).mpr bad
  intro h s q ok
  by_contra! l
  obtain ⟨u,v,c,k,n⟩ := h s l
  exact n ((decoder g hit s q).mp ok u v c k)

#print axioms limitCriterion
#print axioms forward
#print axioms reverse
end NativeSlotLimitCollision
