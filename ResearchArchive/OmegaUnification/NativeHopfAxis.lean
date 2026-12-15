import NativeHopfTime
namespace NativeHopfAxis
open Quaternion NativeHopfStability NativeHopfFrame
local notation "Q" => Quaternion ℝ
noncomputable section

def cross (a b : Q) : Q := ⟨0,a.imJ*b.imK-a.imK*b.imJ,
  a.imK*b.imI-a.imI*b.imK,a.imI*b.imJ-a.imJ*b.imI⟩

theorem triple (a b v : Q) :
    dot (star a*b) v = a.re*dot b v - b.re*dot a v - dot b (cross v a) := by
  simp [dot,cross]; ring

theorem lagrange (v a b c : Q) :
    dot (cross v a) (cross b c) = dot v b*dot a c-dot v c*dot a b := by
  simp [dot,cross]; ring

theorem sym (u v : Q) : dot u v = dot v u := by unfold dot; ring

theorem unitParallel {a b : Q} (ha : a.re = 0) (hb : b.re = 0)
    (ua : dot a a = 1) (ub : dot b b = 1) (e : dot a b ^ 2 = 1) :
    a = b ∨ a = -b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show dot a b ^ 2 = (1:ℝ)^2 by linarith) with h|h
  · left
    apply sub_eq_zero.mp
    rw [← normSq_eq_zero,normSq_def']
    simp [ha,hb]
    unfold dot at *
    linarith
  · right
    apply sub_eq_zero.mp
    rw [← normSq_eq_zero,normSq_def']
    simp [ha,hb]
    unfold dot at *
    linarith

theorem gram (v a u : Q) :
    dot u (cross v a)^2 = dot v v*dot a a*dot u u + 2*dot v a*dot a u*dot v u
      - dot v v*dot a u^2 - dot a a*dot v u^2 - dot u u*dot v a^2 := by
  simp [dot,cross]; ring

def preserves {ι : Type} (p : ι → Q) (v : Q) :=
  ∀ i j, loss (p i) (p j) v = 4*drift (p i) (p j)

theorem criterion {ι : Type} (p : ι → Q) (h : ∀ i, normSq (p i) = 1)
    (v : Q) (hv : dot v v = 1) :
    preserves p v ↔ ∀ i j, dot (star (p i)*p j) v = 0 := by
  unfold preserves
  simp only [loss_eq (h _) (h _) hv]
  constructor
  · intro a i j
    nlinarith [a i j]
  · intro a i j
    rw [a i j]
    ring

theorem rigid {ι : Type} (p : ι → Q) (h : ∀ i, normSq (p i) = 1)
    (v : Q) (hv : dot v v = 1) (hp : preserves p v)
    (o k : ι) (hn : 0 < drift (p o) (p k)) :
    ∃ w : Q, w.re = 0 ∧ dot w w = 1 ∧ dot v w = 0 ∧ preserves p w ∧
      ∀ u : Q, u.re = 0 → dot u u = 1 → dot v u = 0 → preserves p u → u = w ∨ u = -w := by
  let z := fun i => star (p o)*p i
  have e (i j : ι) : star (z i)*z j = star (p i)*p j := by
    have t : p o * star (p o) = 1 := by rw [self_mul_star,h o,coe_one]
    unfold z
    rw [star_mul,star_star,mul_assoc,← mul_assoc (p o),t,one_mul]
  have a := (criterion p h v hv).mp hp
  have b (i : ι) : dot (z i) v = 0 := a o i
  have c (i : ι) : dot v (z i) = 0 := (sym _ _).trans (b i)
  let d := cross v (z k)
  have orth (i : ι) : dot (z i) d = 0 := by
    have t := a k i
    rw [← e,triple,b,b] at t
    unfold d
    linarith
  have dz : dot (z k) (z k) = drift (p o) (p k) := by
    have t : normSq (z k) = 1 := by unfold z; rw [map_mul,normSq_star,h,h,mul_one]
    rw [normSq_def'] at t
    change dot (z k) (z k) = 1 - (z k).re^2
    unfold dot
    linarith
  let r := Real.sqrt (drift (p o) (p k))
  have rp : 0 < r := Real.sqrt_pos.mpr hn
  have sr : r^2 = drift (p o) (p k) := Real.sq_sqrt hn.le
  let w : Q := ⟨0,d.imI/r,d.imJ/r,d.imK/r⟩
  have scale (x : Q) : dot x w = dot x d / r := by simp [dot,w]; ring
  have wd : dot w w = 1 := by
    rw [scale,sym,scale]
    have t : dot d d = r^2 := by
      unfold d
      rw [lagrange,hv,c,dz,sr]; ring
    rw [t]
    field_simp
  refine ⟨w,rfl,wd,?_,?_,?_⟩
  · rw [scale]
    rw [show dot v d = 0 by simp [d,cross,dot]; ring,zero_div]
  · apply (criterion p h w wd).mpr
    intro i j
    rw [scale,← e,triple,orth,orth,sym (z j) (cross d (z i))]
    have t : dot (z j) (cross d (z i)) = dot d (cross (z i) (z j)) := by
      simp [dot,cross]; ring
    rw [sym (cross d (z i)),t]
    unfold d
    rw [lagrange,c,c]; ring
  · intro u hu uu vu pu
    apply unitParallel hu rfl uu wd
    have t : dot (z k) u = 0 := (criterion p h u uu).mp pu o k
    rw [scale,div_pow,sr]
    unfold d
    rw [gram,hv,c,vu,t,uu,dz]
    field_simp
    ring

#print axioms rigid
end
end NativeHopfAxis
