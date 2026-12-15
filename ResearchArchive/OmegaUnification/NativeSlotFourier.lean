import NativeSlotCycle
namespace NativeSlotFourier
open Real Finset NativeSlotFirst NativeSlotOffset NativeSlotAllAngles NativeSlotAxisPhase NativeSlotCycle
noncomputable section

theorem mixed (x y : ℝ) (j m : ℕ) (b : j ≤ 9)
    (c : 1 ≤ m) (d : m ≤ 8) :
    ∑ k ∈ range 18, cos (j*(θ k+x))*cos (m*(θ k+y)) =
      if j=m then 9*cos (j*(x-y)) else 0 := by
  have e (k : ℕ) : cos (j*(θ k+x))*cos (m*(θ k+y)) =
      (cos ((j*x+m*y)+↑(j+m)*θ k) + cos (j*(θ k+x)-m*(θ k+y)))/2 := by
    rw [Nat.cast_add,show j*x+m*y+(j+m:ℝ)*θ k = j*(θ k+x)+m*(θ k+y) by ring,
      cos_add (j*(θ k+x)),cos_sub]
    ring
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,vanishAt _ _ (by omega) (by omega)]
  split
  · subst m
    simp_rw [show ∀ k, j*(θ k+x)-j*(θ k+y) = j*(x-y) by intro k; ring]
    norm_num
    ring
  · rcases lt_or_gt_of_ne (by assumption : j ≠ m) with l|l
    · simp_rw [show ∀ k, cos (j*(θ k+x)-m*(θ k+y)) =
        cos ((m*y-j*x)+↑(m-j)*θ k) by
          intro k
          rw [← cos_neg, Nat.cast_sub l.le]
          congr 1
          ring]
      rw [vanishAt _ _ (by omega) (by omega)]
      norm_num
    · simp_rw [show ∀ k, j*(θ k+x)-m*(θ k+y) = (j*x-m*y)+↑(j-m)*θ k by
          intro k
          rw [Nat.cast_sub l.le]
          ring]
      rw [vanishAt _ _ (by omega) (by omega)]
      norm_num

abbrev Idx := Bool ⊕ (Fin 8 × Bool)
def wave (j : ℕ) (x : ℝ) : V := fun i => cos (j*(θ i.val+x))
def phase (j : Fin 8) (b : Bool) : ℝ := if b then π/2/(j.val+1 : ℕ) else 0
def vec : Idx → V
  | .inl false => fun _ => 1
  | .inl true => alt
  | .inr (j,b) => wave (j.val+1) (phase j b)

theorem cross (j : ℕ) (m : Fin 8) (h : j ≤ 9) (x y : ℝ) :
    dot (wave j x) (wave (m.val+1) y) =
    if j=m.val+1 then 9*cos (j*(x-y)) else 0 := by
  have e := mixed x y j (m.val+1) h (by omega) (by omega)
  rw [← Fin.sum_univ_eq_sum_range] at e
  exact e

theorem edge (b : Bool) (m : Fin 8) (y : ℝ) :
    dot (vec (.inl b)) (wave (m.val+1) y) = 0 := by
  cases b
  · have h : vec (.inl false) = wave 0 0 := by funext i; simp [vec,wave]
    rw [h,cross _ _ (by decide),ite_eq_right (by omega)]
  · have h : vec (.inl true) = wave 9 0 := by
      funext i
      simp only [vec,alt,wave,θ,Nat.cast_ofNat]
      rw [show (9:ℝ)*(i.val*π/9+0) = i.val*π by ring,Real.cos_nat_mul_pi]
    rw [h,cross _ _ (by decide),ite_eq_right (by omega)]

def weight : Idx → ℝ := Sum.elim (fun _ => 18) (fun _ => 9)

theorem gram (i k : Idx) : dot (vec i) (vec k) = if i=k then weight i else 0 := by
  rcases i with b|⟨j,b⟩ <;> rcases k with c|⟨m,c⟩
  · cases b <;> cases c <;> norm_num [vec,weight,dot,alt,Fin.sum_univ_succ]
  · simp only [reduceCtorEq,↓reduceIte]
    exact edge _ _ _
  · rw [show ∀ u v, dot u v = dot v u by intro u v; unfold dot; simp [mul_comm]]
    simp only [reduceCtorEq,↓reduceIte]
    exact edge _ _ _
  · simp only [vec,cross (j.val+1) m (by omega),Nat.add_right_cancel_iff,Fin.val_inj,
      Sum.inr.injEq,Prod.mk.injEq]
    by_cases h : j=m
    · subst m
      have a : (↑(j.val+1 : ℕ) : ℝ) ≠ 0 := by positivity
      cases b <;> cases c <;> simp only [phase,weight,Sum.elim_inr,↓reduceIte,Bool.false_eq_true,sub_self,zero_sub,mul_neg,mul_div_cancel₀ _ a,cos_neg,cos_pi_div_two,sub_zero] <;> simp
    · simp [h]


theorem extract (g : Idx → ℝ) (k : Idx) :
    dot (∑ i, g i • vec i) (vec k) = g k * weight k := by
  unfold dot
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum]
  change (∑ i, g i * dot (vec i) (vec k)) = _
  simp [gram]

theorem independent : LinearIndependent ℝ vec := by
  apply Fintype.linearIndependent_iff.mpr
  intro g h k
  have a := extract g k
  rw [h] at a
  have w : weight k ≠ 0 := by cases k <;> norm_num [weight]
  exact (mul_eq_zero.mp (by simpa [dot] using a.symm : g k * weight k = 0)).resolve_right w

theorem complete : Submodule.span ℝ (Set.range vec) = ⊤ := by
  apply independent.span_eq_top_of_card_eq_finrank'
  simp [Idx,V]

def coeff (v : V) (i : Idx) := dot v (vec i) / weight i

theorem recover (v : V) : ∑ i, coeff v i • vec i = v := by
  have h : v ∈ Submodule.span ℝ (Set.range vec) := by rw [complete]; trivial
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨j,rfl⟩ := hv
    have w : weight j ≠ 0 := by cases j <;> norm_num [weight]
    rw [sum_eq_single j]
    · simp [coeff,gram,w]
    · intro i _ hi
      simp [coeff,gram,Ne.symm hi]
    · simp
  | zero => simp [coeff,dot]
  | add u v _ _ a b =>
    have e (i : Idx) : coeff (u+v) i = coeff u i + coeff v i := by
      simp [coeff,dot,add_mul,sum_add_distrib,add_div]
    simp only [e,add_smul,sum_add_distrib,a,b]
  | smul r v _ a =>
    have e (i : Idx) : coeff (r • v) i = r * coeff v i := by
      simp [coeff,dot,mul_assoc,← mul_sum,mul_div_assoc]
    simp only [e,mul_smul,← smul_sum,a]

theorem waveStep (j : ℕ) (x : ℝ) : wave j (x+π/9) = step (wave j x) := by
  funext i
  unfold step wave
  by_cases h : i.val+1 < 18
  · rw [show θ (nextSlot i).val + x = θ i.val + (x+π/9) by
          unfold θ nextSlot
          simp only [Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
          ring]
  · have a : i.val = 17 := by omega
    have b : (nextSlot i).val = 0 := by simp [nextSlot,a]
    rw [a,b,show θ 17 + (x+π/9) = θ 0 + x + 2*π by norm_num [θ]; ring,
      mul_add, Real.cos_add_nat_mul_two_pi]

abbrev Space := (Idx → ℝ) × ℝ

def turn (x a b : ℝ) := cos x * a - sin x * b
def rot (t : ℝ) (z : Space) : Space :=
  (fun i => match i with
    | .inl false => z.1 (.inl false)
    | .inl true => turn (9*t) (z.1 (.inl true)) z.2
    | .inr (j,false) => turn (↑(j.val+1 : ℕ)*t) (z.1 (.inr (j,false))) (z.1 (.inr (j,true)))
    | .inr (j,true) => turn (↑(j.val+1 : ℕ)*t) (z.1 (.inr (j,true))) (-z.1 (.inr (j,false))),
   turn (9*t) z.2 (-z.1 (.inl true)))

theorem groupLaw (s t : ℝ) (z : Space) : rot s (rot t z) = rot (s+t) z := by
  apply Prod.ext
  · funext i
    rcases i with (_|_)|⟨j,(_|_)⟩ <;> simp [rot,turn,mul_add,cos_add,sin_add] <;> ring
  · simp [rot,turn,mul_add,cos_add,sin_add]
    ring

theorem unitRot (z : Space) : rot 0 z = z := by
  apply Prod.ext
  · funext i
    rcases i with (_|_)|⟨j,(_|_)⟩ <;> simp [rot,turn]
  · simp [rot,turn]

theorem jointRot : Continuous (fun p : ℝ × Space => rot p.1 p.2) := by
  apply Continuous.prodMk
  · apply continuous_pi
    intro i
    rcases i with (_|_)|⟨j,(_|_)⟩ <;> simp only [turn] <;> fun_prop
  · simp only [turn]
    fun_prop

def decode (z : Space) : V := ∑ i, z.1 i • vec i

theorem splitSum (z : Space) :
    decode z = z.1 (.inl true) • alt + z.1 (.inl false) • vec (.inl false) +
    ∑ j : Fin 8, (z.1 (.inr (j,true)) • vec (.inr (j,true)) +
      z.1 (.inr (j,false)) • vec (.inr (j,false))) := by
  unfold decode
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  rfl

def action (t : ℝ) : Space →ₗ[ℝ] Space where
  toFun := rot t
  map_add' z w := by
    apply Prod.ext
    · funext i
      rcases i with (_|_)|⟨j,(_|_)⟩ <;> simp [rot,turn] <;> ring
    · simp [rot,turn]; ring
  map_smul' a z := by
    apply Prod.ext
    · funext i
      rcases i with (_|_)|⟨j,(_|_)⟩ <;> simp [rot,turn] <;> ring
    · simp [rot,turn]; ring

theorem pairStep (j : Fin 8) (a b : ℝ) :
    turn (↑(j.val+1 : ℕ)*(π/9)) b (-a) • vec (.inr (j,true)) +
    turn (↑(j.val+1 : ℕ)*(π/9)) a b • vec (.inr (j,false)) =
    S (b • vec (.inr (j,true)) + a • vec (.inr (j,false))) := by
  rw [map_add,map_smul,map_smul]
  change _ = b • step (wave (j.val+1) (phase j true)) +
    a • step (wave (j.val+1) (phase j false))
  rw [← waveStep,← waveStep]
  funext i
  have a0 : (↑(j.val+1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [vec,wave,phase,↓reduceIte,Bool.false_eq_true,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,turn,mul_add,mul_div_cancel₀ _ a0,mul_zero,zero_add,add_zero,cos_add,
    cos_pi_div_two,sin_pi_div_two,sin_add]
  ring

theorem fullStep (z : Space) :
    decode (rot (π/9) z) = step (decode z) ∧ (rot (π/9) z).2 = -z.2 := by
  have h : 9*(π/9) = π := by ring
  constructor
  · change decode _ = S (decode z)
    rw [splitSum,splitSum,map_add,map_sum,map_add,map_smul,map_smul]
    have f : S alt = -alt := flip
    have g : S (vec (.inl false)) = vec (.inl false) := rfl
    rw [f,g]
    congr 1
    · simp [rot,turn,h]
    · apply sum_congr rfl
      intro j _
      exact pairStep j _ _
  · simp [rot,turn,h]

theorem allSlots (v : V) (r : ℝ) :
    decode (rot (π/9) (coeff v,r)) = step v := by
  rw [(fullStep _).1]
  exact congrArg step (recover v)

#print axioms action
#print axioms groupLaw
#print axioms jointRot
#print axioms fullStep
#print axioms allSlots
#print axioms recover
#print axioms waveStep
#print axioms complete
end
end NativeSlotFourier
