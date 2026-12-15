import NativeHopfAxis
namespace NativeHopfExchange
open Quaternion NativeHopfRigidity NativeHopfStability NativeHopfFrame NativeHopfTime NativeHopfAxis
local notation "Q" => Quaternion ℝ
noncomputable section

theorem swap (v w : Q) (pv : v.re = 0) (pw : w.re = 0)
    (hv : dot v v = 1) (hw : dot w w = 1) (d : dot v w = 0) :
    ∃ r : Q, normSq r = 1 ∧ H r v = w ∧ H r w = v := by
  let a := (Real.sqrt 2)⁻¹
  let r := bis v w a
  have ha : a^2*2 = 1 := by
    unfold a
    rw [inv_pow,Real.sq_sqrt (by norm_num),inv_mul_cancel₀ (by norm_num)]
  have hr : normSq r = 1 := by
    calc
      _ = a^2*(dot v v+dot w w+2*dot v w) := by simp [r,normSq_def',bis,dot]; ring
      _ = 1 := by rw [hv,hw,d]; linarith
  have t : r * star r = 1 := by rw [self_mul_star,hr,coe_one]
  have eq (u z : Q) (pu : u.re = 0) (pz : z.re = 0)
      (hu : dot u u = 1) (hz : dot z z = 1) :
      bis u z a * u = z * bis u z a := by
    ext <;> simp [bis,pu,pz]
    · unfold dot at hu hz
      linarith only [congrArg (fun x : ℝ => a*x) hu,congrArg (fun x : ℝ => a*x) hz]
    all_goals ring
  have e : r*w = v*r := by
    have b : r = bis w v a := by simp [r,bis,add_comm]
    rw [b,eq w v pw pv hw hv]
  refine ⟨r,hr,?_,?_⟩
  · have f : r*v = w*r := eq v w pv pw hv hw
    rw [H,f,mul_assoc,t,mul_one]
  · rw [H,e,mul_assoc,t,mul_one]

theorem exchange {ι : Type} (p : ι → Q) (h : ∀ i, normSq (p i) = 1)
    (v : Q) (pv : v.re = 0) (hv : dot v v = 1) (hp : preserves p v)
    (o k : ι) (hn : 0 < drift (p o) (p k)) :
    ∃ w r : Q, w.re = 0 ∧ dot w w = 1 ∧ dot v w = 0 ∧ normSq r = 1 ∧
      ∀ l : Q, normSq l = 1 →
        (∀ q : Q, H (star l) (H (l*q*r) v) = H q w ∧
          H (star l) (H (l*q*r) w) = H q v) ∧
        (∀ i j, delay l r v (p i) (p j) = 2*loss (p i) (p j) v) ∧
        (∀ x y : Q, normSq x = 1 → normSq y = 1 → 4*drift x y ≤ delay l r v x y) := by
  obtain ⟨w,pw,hw,d,b,_⟩ := rigid p h v hv hp o k hn
  obtain ⟨r,hr,f,g⟩ := swap v w pv pw hv hw d
  refine ⟨w,r,pw,hw,d,hr,fun l hl => ⟨?_,?_,?_⟩⟩
  · intro q
    rw [recover hl,recover hl,f,g]
    exact ⟨rfl,rfl⟩
  · intro i j
    rw [delay,transport hl,f,b i j,hp i j]
    ring
  · apply (best hl hr pv hv).mpr
    rwa [f]

#print axioms exchange
#print axioms swap
end
end NativeHopfExchange
