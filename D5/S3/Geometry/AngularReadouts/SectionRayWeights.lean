/- GID: D5/S3/Geometry/AngularReadouts/SectionRayWeights
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayWeights
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For one shared slot table, the weighted sum on a residue progression inside an observation interval is a homogeneous geometric sum with a division-free doubling rule. -/
import D5.S3.Geometry.AngularReadouts.SectionRayDecision

namespace D5.S3.Geometry.AngularReadouts.SectionRayWeights
open WidthTwoFrames WidthTwoDecision IntervalSlotReader IntervalTape SparseSlotOrientations
set_option autoImplicit false
variable {R : Type*} [CommSemiring R]

/-- One shared table can contain independent variables, signed constants or zeros. -/
def product (row : Slot → R) (gs : List Gate) := (gs.map fun g => row (slot g)).prod

private theorem term_eq (row : Slot → R) (gs : List Gate) :
    SlotWeightFilter.term (List.replicate gs.length row) (gs.map slot)=product row gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.length_cons,List.replicate_succ,List.map_cons,SlotWeightFilter.term,ih]
    rfl

theorem tape_weight (row : Slot → R) (n k : ℕ) (h : Gate) (mid : List Gate)
    (fit : k+mid.length≤n) :
    SlotWeightFilter.term (List.replicate n row) ((tape n k h mid).map slot)=
      (row (slot h))^k * product row mid * (row (slot 63))^(n-k-mid.length) := by
  have len : (tape n k h mid).length=n := by simp [tape]; omega
  have term := term_eq row (tape n k h mid)
  rw [len] at term
  rw [term]
  simp [tape,product,mul_assoc]

def geometric (U V : R) (m : ℕ) := ∑ i ∈ Finset.range m, U^i*V^(m-1-i)

theorem geometric_add (U V : R) (a b : ℕ) :
    geometric U V (a+b)=V^b * geometric U V a + U^a * geometric U V b := by
  simp only [geometric,Finset.sum_range_add,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [show a+b-1-i=(a-1-i)+b by omega,pow_add]
    ac_rfl
  · apply Finset.sum_congr rfl
    intro i _
    rw [show a+b-1-(a+i)=b-1-i by omega,pow_add]
    ac_rfl

theorem double (U V : R) (a : ℕ) :
    geometric U V (2*a)=(U^a+V^a)*geometric U V a := by
  rw [two_mul,geometric_add,add_mul,add_comm]

theorem next (U V : R) (a : ℕ) :
    geometric U V (a+1)=V*geometric U V a+U^a := by
  rw [geometric_add]
  simp [geometric]

/-- The two cached powers let every binary digit use a bounded number of scalar gates. -/
def binary (U V : R) (m : ℕ) : R × R × R :=
  if _hz : m=0 then (1,1,0) else
    let (u,v,g) := binary U V (m/2)
    let a := u*u
    let b := v*v
    let t := (u+v)*g
    if m%2=0 then (a,b,t) else (a*U,b*V,V*t+a)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _hz) (by decide)

theorem binary_exact (U V : R) (m : ℕ) :
    binary U V m=(U^m,V^m,geometric U V m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    rw [binary]
    split
    · rename_i zero
      simp [zero,geometric]
    · rename_i nz
      rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero nz) (by decide))]
      let a := m/2
      change (if m%2=0 then _ else _) = _
      have square (x : R) : x^(2*a)=x^a*x^a := by rw [two_mul,pow_add]
      split
      · rename_i even
        have eq : m=2*a := by dsimp [a]; omega
        conv_rhs => rw [eq,double,square,square]
      · rename_i odd
        have eq : m=2*a+1 := by dsimp [a]; omega
        conv_rhs => rw [eq,next,double,pow_succ,pow_succ,square,square]

/-- On a progression with the same endpoint comparisons, all tests have the first verdict.
    Each member still contributes its own native slot product. -/
theorem progression {n : ℕ} (row : Slot → R) (ps : Pins n) (ws : List Window)
    (b m : ℕ) (h : Gate) (mid : List Gate)
    (fit : b+9*(m-1)+mid.length≤n)
    (same : ∀ j∈shifted (max 1 mid.length) ps ws,
      (j<b ↔ j<b+9*(m-1)) ∧ (j≤b ↔ j≤b+9*(m-1))) :
    (∑ i ∈ Finset.range m, if observed ps ws (b+9*i) h mid then
      SlotWeightFilter.term (List.replicate n row) ((tape n (b+9*i) h mid).map slot) else 0)=
    if observed ps ws b h mid then
      (row (slot h))^b * product row mid * (row (slot 63))^(n-(b+9*(m-1))-mid.length) *
      geometric ((row (slot h))^9) ((row (slot 63))^9) m else 0 := by
  have agree (i : ℕ) (hi : i∈Finset.range m) :
      observed ps ws b h mid=observed ps ws (b+9*i) h mid := by
    have lt := Finset.mem_range.mp hi
    apply observed_agrees (max 1 mid.length) (by omega) _ _ _ _ (by omega) (by omega) _ _ _ (le_max_right ..)
    intro j hj
    have cut := same j hj
    omega
  by_cases ok : observed ps ws b h mid=true
  · simp only [ok,ite_true,geometric,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [←agree i hi,ite_eq_left ok,tape_weight _ _ _ _ _ (by omega),pow_add,←pow_mul,←pow_mul,
      show n-(b+9*i)-mid.length=(n-(b+9*(m-1))-mid.length)+9*(m-1-i) by omega,pow_add]
    ac_rfl
  · rw [ite_eq_right ok]
    apply Finset.sum_eq_zero
    intro i hi
    rw [←agree i hi,ite_eq_right ok]

end D5.S3.Geometry.AngularReadouts.SectionRayWeights
