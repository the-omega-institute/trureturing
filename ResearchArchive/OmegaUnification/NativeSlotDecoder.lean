import NativeSlotScanRate
namespace NativeSlotDecoder
open Real NativeSlotScanRate NativeSlotScalarCode NativeSlotEighteen
open NativeSlotIsolatedHit NativeSlotRobustHit
noncomputable section

def Valid (B y h : ℝ) := 0 < y ∧ 0 < h ∧ y+17*h ≤ B

def Reliable (B e : ℝ) := ∃ D : Vec → Fin 18 → Prop,
  ∀ y h, Valid B y h → ∀ x : Vec, ‖x-readings y h‖ ≤ e →
    ∀ k, D x k ↔ Hit y h k

theorem criterion (B e : ℝ) : Reliable B e ↔
    ∀ y h z g, Valid B y h → Valid B z g → ∀ k,
      ¬(Hit y h k ↔ Hit z g k) → 2*e < ‖readings y h-readings z g‖ := by
  constructor
  · rintro ⟨D,d⟩ y h z g a b k ne
    by_contra! l
    let x := (1/2:ℝ) • (readings y h + readings z g)
    have r (u v : Vec) (p : ‖u-v‖ ≤ 2*e) :
        ‖(1/2:ℝ) • (u+v)-u‖ ≤ e := by
      rw [show (1/2:ℝ) • (u+v)-u = (1/2:ℝ) • (v-u) by module,
        norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num),norm_sub_rev]
      linarith
    apply ne
    exact (d y h a x (r _ _ l) k).symm.trans
      (d z g b x (by unfold x; rw [add_comm]; exact r _ _ (by rw [norm_sub_rev]; exact l)) k)
  intro sep
  refine ⟨fun x k => ∃ y h, Valid B y h ∧ ‖x-readings y h‖ ≤ e ∧ Hit y h k,?_⟩
  intro y h a x l k
  constructor
  · rintro ⟨z,g,b,r,t⟩
    by_contra n
    have w := sep y h z g a b k (fun f => n (f.mpr t))
    have u := dist_triangle (readings y h) x (readings z g)
    simp only [dist_eq_norm] at u
    rw [norm_sub_rev (readings y h) x] at u
    linarith
  exact fun t => ⟨y,h,a,l,t⟩

theorem possible (B e : ℝ) (p : 144*e < floorSignal B) : Reliable B e := by
  apply (criterion B e).mpr
  rintro y h z g ⟨_,q,a⟩ ⟨_,r,b⟩ k ne
  linarith [separation y h z g B q.le r.le a b k ne]

theorem impossible (B e : ℝ) (cap : 18*log 2 ≤ B)
    (p : NativeSlotScanRate.C * exp (-B/2) ≤ 2*e) : ¬Reliable B e := by
  obtain ⟨_,y,h,z,g,a,b,c,d,f,i,j,k,l⟩ := NativeSlotScanRate.close B cap
  intro R
  exact (not_lt_of_ge (l.trans p)) ((criterion B e).mp R y h z g
    ⟨a,b,f⟩ ⟨c,d,i⟩ 0 (fun t => k (t.mp j)))

#print axioms criterion
#print axioms possible
#print axioms impossible
end
end NativeSlotDecoder
