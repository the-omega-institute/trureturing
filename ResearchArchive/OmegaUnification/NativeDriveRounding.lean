import NativeDriveInterval

namespace NativeDrive
open NativeWords Filter
open scoped Topology
noncomputable section

def quotient (up : Bool) (a : ℤ) : ℤ := if up then -((-a)/45) else a/45

def normalized (p : ℕ) (a : ℤ) : ℝ := (a:ℝ)/2^p

def roundError (up : Bool) (p : ℕ) (a : ℤ) : ℝ :=
  normalized p (quotient up a) - normalized p a / 45

theorem sided (p : ℕ) (a : ℤ) :
    -(1/(2:ℝ)^p) < roundError false p a ∧ roundError false p a ≤ 0 ∧
    0 ≤ roundError true p a ∧ roundError true p a < 1/(2:ℝ)^p := by
  have h (z : ℤ) : (45:ℝ)*((z/45:ℤ):ℝ) ≤ z ∧ (z:ℝ) < 45*((z/45:ℤ):ℝ)+45 := by
    exact_mod_cast (show 45*(z/45) ≤ z ∧ z < 45*(z/45)+45 by omega)
  have h1 := h a
  have h2 := h (-a)
  rw [Int.cast_neg] at h2
  simp only [roundError,normalized,quotient,Bool.false_eq_true,↓reduceIte,Int.cast_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp <;> linarith

theorem round_limit (up : Bool) (a : ℕ → ℤ) :
    Tendsto (fun p => roundError up p (a p)) atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℕ => 1/(2:ℝ)^p) atTop (𝓝 0) := by
    simp only [one_div,← inv_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hn := h.neg
  rw [neg_zero] at hn
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hn h
  · intro p
    have t := sided p (a p)
    cases up
    · exact t.1.le
    · exact (neg_nonpos.mpr (by positivity)).trans t.2.2.1
  · intro p
    have t := sided p (a p)
    cases up
    · exact t.2.1.trans (by positivity)
    · exact t.2.2.2.le

abbrev ZStream := ℕ → ℕ → ℤ

def scaled (u : ZStream) : Stream := fun p i => normalized p (u p i)

def zState (u : ZStream) (p i : ℕ) : ℤ :=
  if i = 0 then 0 else u p i - (if 0 ≤ u p i then 1 else -1)*2^p

def num (u v : ZStream) (p j : ℕ) :=
  64*zState u p (j-1) - 20*zState v p (j-4) + zState u p (j-16)

theorem state_cast (u : ZStream) (p i : ℕ) :
    state (scaled u p) i = normalized p (zState u p i) := by
  by_cases hi : i = 0
  · simp [state,zState,hi,normalized]
  have he : 0 ≤ scaled u p i ↔ 0 ≤ u p i := by
    unfold scaled normalized
    rw [le_div_iff₀ (by positivity),zero_mul]
    norm_cast
  simp only [state,zState,hi,↓reduceIte,bitSign,he]
  unfold scaled normalized
  split <;> push_cast <;> field_simp

def effective (up : Bool) (x u v : ZStream) : Stream :=
  fun p j => scaled x p j + roundError up p (num u v p j)

theorem step_cast (up : Bool) (x u v : ZStream) (p j : ℕ)
    (h : u p j = x p j + quotient up (num u v p j)) :
    scaled u p j = mix (effective up x u v p j)
      (state (scaled u p) (j-1)) (state (scaled v p) (j-4)) (state (scaled u p) (j-16)) := by
  rw [state_cast,state_cast,state_cast]
  unfold effective scaled mix roundError normalized
  rw [h]
  unfold num
  push_cast
  ring

theorem effective_limit (up : Bool) (x u v : ZStream) (j : ℕ) (a : ℝ)
    (h : Tendsto (fun p => scaled x p j) atTop (𝓝 a)) :
    Tendsto (fun p => effective up x u v p j) atTop (𝓝 a) := by
  simpa only [effective,add_zero] using h.add (round_limit up (fun p => num u v p j))

theorem rounded_prefix (S : Finset ℕ) (x y u v : ZStream)
    (hx : ∀ j, 0 < j → Tendsto (fun p => scaled x p j) atTop (𝓝 (primeInput S j)))
    (hy : ∀ j, 0 < j → Tendsto (fun p => scaled y p j) atTop (𝓝 (primeInput S j)))
    (h0 : ∀ p, 0 ≤ x p 1 ∧ 0 ≤ y p 1)
    (hu : ∀ p j, 0 < j → u p j = x p j + quotient false (num u v p j))
    (hv : ∀ p j, 0 < j → v p j = y p j + quotient true (num v u p j))
    (n : ℕ) : ∀ᶠ p in atTop, ∀ j, 0 < j → j ≤ n →
      resolved (signal S j) (scaled u p j) (scaled v p j) := by
  apply finite_prefix
  refine ⟨effective false x u v, effective true y v u,
    fun j hj => effective_limit _ _ _ _ _ _ (hx j hj),
    fun j hj => effective_limit _ _ _ _ _ _ (hy j hj),?_,?_,
    fun p j hj => step_cast _ _ _ _ _ _ (hu p j hj),
    fun p j hj => step_cast _ _ _ _ _ _ (hv p j hj)⟩
  · intro p
    unfold scaled normalized
    rw [hu p 1 (by decide)]
    simp [num,zState,quotient]
    exact div_nonneg (by exact_mod_cast (h0 p).1) (by positivity)
  · intro p
    unfold scaled normalized
    rw [hv p 1 (by decide)]
    simp [num,zState,quotient]
    exact div_nonneg (by exact_mod_cast (h0 p).2) (by positivity)

#print axioms rounded_prefix
#print axioms round_limit
end
end NativeDrive
