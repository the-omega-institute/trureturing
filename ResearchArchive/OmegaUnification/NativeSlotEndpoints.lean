import NativeSlotInterior
namespace NativeSlotEndpoints
open NativeSlotEighteen NativeSlotRawProbe NativeSlotFiniteProbe NativeSlotDirect
open NativeSlotRobustHit NativeSlotIntegerGain NativeSlotIsolatedHit NativeSlotHeightLaw
open NativeSlotInterior
noncomputable section

def radius (k : Fin 18) (r : ℝ) :=
  if k.val = 0 ∨ k.val = 17 then 72*r/17 else 8*r

theorem allSlots (B y h t r : ℝ) (pt : 0 < t) (q : 0 ≤ r) (k : Fin 18) :
    Safe B y h t r k ↔ ∀ s : ℝ, |s| ≤ radius k r →
      (level B/18 < |test k (probe y h t)+s| ↔ Hit y h k) := by
  unfold radius
  split
  next edge =>
    have stencilEdge : ∃ i j : Fin 18, i ≠ k ∧ j ≠ k ∧ ∀ v : Vec,
        test k v = v j + (v i - 16*v k)/17 := by
      rcases edge with e|e
      · rw [show k = 0 from Fin.ext e]
        refine ⟨17,1,by decide,by decide,?_⟩
        intro v
        norm_num [test,delta,extend]
        ring
      rw [show k = 17 from Fin.ext e]
      refine ⟨0,16,by decide,by decide,?_⟩
      intro v
      norm_num [test,delta,extend]
      ring
    obtain ⟨i,j,hi,hj,e⟩ := stencilEdge
    constructor
    · intro ok s hs
      let d := 17*s*t/72
      have dl : |d| ≤ r*t := by
        unfold d
        rw [abs_le]
        obtain ⟨l,u⟩ := abs_le.mp hs
        constructor <;> nlinarith
      let w (a : ℝ) : Vec := fun m => traceAt y h m a + if m = k then -d else d
      have l (a : ℝ) (m : Fin 18) : |w a m-traceAt y h m a| ≤ r*t := by
        unfold w
        split <;> simpa using dl
      have f := ok (full y h-d) (w t) (w (-t))
        (by rw [show full y h-d-full y h = -d by ring,abs_neg]; exact dl) (l t) (l (-t))
      have g : test k (raw t (full y h-d) (w t) (w (-t))) = test k (probe y h t)+s := by
        rw [e,e]
        simp only [raw,w,hi,hj,ite_false,ite_true,NativeSlotRawProbe.identity,d]
        field_simp
        ring
      rw [← g]
      exact f
    intro ok c u v hc hu hv
    let w := fun m => u m - traceAt y h m t + (v m - traceAt y h m (-t))
    have l (m) : |w m| ≤ 2*(r*t) := by
      unfold w
      rw [abs_le]
      constructor <;> linarith [abs_le.mp (hu m),abs_le.mp (hv m)]
    have g : test k (raw t c u v) - test k (probe y h t) =
        (17*w j + w i - 16*w k - 4*(c-full y h))/17/t := by
      rw [e,e]
      simp only [raw,NativeSlotRawProbe.identity,w]
      ring
    have z := ok (test k (raw t c u v) - test k (probe y h t)) (by
      rw [g,abs_div,abs_of_pos pt,div_le_iff₀ pt,abs_le]
      constructor <;> linarith [abs_le.mp (l i),abs_le.mp (l k),abs_le.mp (l j),abs_le.mp hc])
    rw [add_sub_cancel] at z
    exact z
  next inner => exact NativeSlotInterior.interval B y h t r pt q k (by omega) (by omega)

theorem decision (P : Prop) (d R T : ℝ) (r : 0 ≤ R) (p : 0 ≤ T) :
    (∀ s : ℝ, |s| ≤ R → (T < |d+s| ↔ P)) ↔
      (P → T+R < |d|) ∧ (¬P → |d|+R ≤ T) := by
  constructor
  · intro ok
    have a := ok R (abs_of_nonneg r).le
    have b := ok (-R) (by rw [abs_neg,abs_of_nonneg r])
    constructor
    · intro h
      have l : R < |d| := by
        by_contra! f
        have z := (ok (-d) (by rwa [abs_neg])).mpr h
        simp at z
        linarith
      rw [lt_abs] at l ⊢
      rcases l with x|x
      · left
        rcases lt_abs.mp (b.mpr h) with e|e <;> linarith
      right
      rcases lt_abs.mp (a.mpr h) with e|e <;> linarith
    intro h
    rw [← le_sub_iff_add_le,abs_le]
    constructor <;> linarith [abs_le.mp (le_of_not_gt (mt a.mp h)),
      abs_le.mp (le_of_not_gt (mt b.mp h))]
  rintro ⟨yes,no⟩ s hs
  constructor
  · intro h
    by_contra z
    linarith [abs_add_le d s,no z]
  intro h
  have l := abs_sub_abs_le_abs_sub d (d+s)
  rw [show d-(d+s) = -s by ring,abs_neg] at l
  linarith [yes h]

theorem criterion (B y h t r : ℝ) (pt : 0 < t) (q : 0 ≤ r) (p : 0 < B) :
    (∀ k, Safe B y h t r k) ↔ ∀ k,
      (Hit y h k → level B/18 + radius k r < |test k (probe y h t)|) ∧
      (¬Hit y h k → |test k (probe y h t)| + radius k r ≤ level B/18) := by
  apply forall_congr'
  intro k
  rw [allSlots B y h t r pt q k]
  have f : 0 < floorSignal B := by unfold floorSignal; positivity
  exact decision _ _ _ _ (by unfold radius; split <;> positivity)
    (by linarith [(better B p).1])

#print axioms allSlots
#print axioms criterion
end
end NativeSlotEndpoints
