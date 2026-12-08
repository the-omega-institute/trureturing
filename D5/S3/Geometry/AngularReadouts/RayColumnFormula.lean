/- GID: D5/S3/Geometry/AngularReadouts/RayColumnFormula
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RayColumnFormula
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A bounded-degree division-free product of eight-bit truth tables enforces one full binary coordinate addition with unique carries. -/
import D5.S3.Geometry.AngularReadouts.RayBinaryColumns
import D5.S3.Geometry.AngularReadouts.BooleanLookupFormula

namespace D5.S3.Geometry.AngularReadouts.RayColumnFormula
open BooleanLookupFormula RayBinaryColumns
set_option autoImplicit false
variable {σ R : Type*} [CommRing R]

private def two (b c : Bool) := b.toNat+2*c.toNat
private theorem two_bits : ∀ a : Fin 3, two (a.val.testBit 0) (a.val.testBit 1)=a.val := by decide

def sample {w : ℕ} (a b c out : ℕ) (t : Carries w) (i : Fin w) : Fin 8 → Bool :=
  ![a.testBit i,b.testBit i,c.testBit i,out.testBit i,
    (t i.castSucc).val.testBit 0,(t i.castSucc).val.testBit 1,
    (t i.succ).val.testBit 0,(t i.succ).val.testBit 1]

private def test {w : ℕ} (i : Fin w) (x : Fin 8 → Bool) :=
  let cin := two (x 4) (x 5)
  let cout := two (x 6) (x 7)
  decide ((i.val=0 → cin=0) ∧ (i.val+1=w → cout=0) ∧ cin<3 ∧ cout<3 ∧
    (x 0).toNat+(x 1).toNat+(x 2).toNat+cin=(x 3).toNat+2*cout)

private theorem bit_nat (x i : ℕ) : (x.testBit i).toNat=bit x i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold bit
  by_cases h : x/2^i%2=1 <;> simp [h]
  omega

private theorem at_column {w : ℕ} (a b c out : ℕ) (t : Carries w) (i : Fin w) :
    test i (sample a b c out t i)=true ↔
      (i.val=0 → t i.castSucc=0) ∧ (i.val+1=w → t i.succ=0) ∧
      bit a i+bit b i+bit c i+(t i.castSucc).val=bit out i+2*(t i.succ).val := by
  let u := t i.castSucc
  let v := t i.succ
  change decide ((i.val=0 → two (u.val.testBit 0) (u.val.testBit 1)=0) ∧
    (i.val+1=w → two (v.val.testBit 0) (v.val.testBit 1)=0) ∧
    two (u.val.testBit 0) (u.val.testBit 1)<3 ∧ two (v.val.testBit 0) (v.val.testBit 1)<3 ∧
    (a.testBit i).toNat+(b.testBit i).toNat+(c.testBit i).toNat+two (u.val.testBit 0) (u.val.testBit 1)=
    (out.testBit i).toNat+2*two (v.val.testBit 0) (v.val.testBit 1))=true ↔ _
  simp only [decide_eq_true_eq,two_bits,bit_nat,u.isLt,v.isLt,true_and,Fin.ext_iff]
  rfl

private theorem all_columns (m a b c out : ℕ) (t : Carries (m+1)) :
    (∀ i, test i (sample a b c out t i)=true) ↔ Columns (m+1) a b c out t := by
  simp only [at_column]
  constructor
  · intro h
    exact ⟨(h 0).1 rfl,(h (Fin.last m)).2.1 rfl,fun i => (h i).2.2⟩
  · rintro ⟨start,stop,rows⟩ i
    refine ⟨fun hi => ?_,fun hi => ?_,rows i⟩
    · exact (show i.castSucc=0 from Fin.ext hi) ▸ start
    · exact (show i.succ=Fin.last (m+1) from Fin.ext hi) ▸ stop

private def table {w : ℕ} (i : Fin w) (z : Fin 8 → Formula σ) :=
  Formula.lookup 8 z (fun x => if test i x then .scalar 1 else .scalar 0)

/-- The columns of a lift use a field of width m+1 so the high overflow bit is checked. -/
def addCheck (m : ℕ) (z : Fin (m+1) → Fin 8 → Formula σ) :=
  Formula.product (List.ofFn fun i => table i (z i))

theorem bounds (m : ℕ) (z : Fin (m+1) → Fin 8 → Formula σ)
    (leaves : ∀ i j, (z i j).gates=0 ∧ (z i j).degree≤1) :
    (addCheck m z).gates≤1021*(m+1) ∧ (addCheck m z).degree≤8*(m+1) := by
  have h (i : Fin (m+1)) := Formula.lookup_bounds 8 (z i)
    (fun x => if test i x then .scalar 1 else .scalar 0) 0 0 (leaves i)
    (fun x => by split <;> simp [Formula.gates,Formula.degree])
  apply (by simpa only [List.length_ofFn] using
    (Formula.product_bounds (List.ofFn fun i => table i (z i)) 1020 8))
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  dsimp only [table]
  exact ⟨by have := (h i).1; omega,(h i).2⟩

open scoped Classical in
theorem correct (m a b c out : ℕ) (t : Carries (m+1)) (z : Fin (m+1) → Fin 8 → Formula σ)
    (coeff : ℚ →+* R) (v : σ → R) (inputs : ∀ i j,
      (z i j).eval coeff v=if sample a b c out t i j then 1 else 0) :
    (addCheck m z).eval coeff v=if Columns (m+1) a b c out t then 1 else 0 := by
  have entry (i) : (table i (z i)).eval coeff v=if test i (sample a b c out t i) then 1 else 0 := by
    rw [table,Formula.eval_lookup _ _ _ _ _ _ (inputs i)]
    split <;> simp [Formula.eval]
  rw [addCheck,Formula.eval_product,List.map_ofFn,List.prod_ofFn]
  by_cases valid : Columns (m+1) a b c out t
  · rw [ite_eq_left valid]
    exact Finset.prod_eq_one fun i _ => by simp [entry,(all_columns ..).mpr valid i]
  · rw [ite_eq_right valid]
    obtain ⟨i,bad⟩ := not_forall.mp (fun h => valid ((all_columns ..).mp h))
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [entry,bad])

end D5.S3.Geometry.AngularReadouts.RayColumnFormula
