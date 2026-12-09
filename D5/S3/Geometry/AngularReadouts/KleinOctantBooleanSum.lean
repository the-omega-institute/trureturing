/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantBooleanSum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantBooleanSum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The cubic clause indicator and two root weights per variable give an explicit division-free Boolean sum for the polynomial of the compiled chart network. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantFormulaReduction

namespace D5.S3.Geometry.AngularReadouts.KleinOctantBooleanSum
open ExactOneRookBlocks KleinOctantFormulaSignals KleinOctantFormulaReduction
set_option autoImplicit false
variable {v m : ℕ} {R : Type*} [CommRing R]

def bit (b : Bool) : R := if b then 1 else 0

def indicator (x y z : R) := x*(1-y)*(1-z)+(1-x)*y*(1-z)+(1-x)*(1-y)*z

private def test (x y z : Bool) := (x && !y && !z) || (!x && y && !z) || (!x && !y && z)

open scoped Classical in
private theorem bool_test (b : Fin 3 → Bool) :
    indicator (bit (b 0)) (bit (b 1)) (bit (b 2))=(if ∃! i, b i=true then (1:R) else 0) := by
  have e : test (b 0) (b 1) (b 2)=true ↔ ∃! i, b i=true := by
    unfold ExistsUnique
    revert b
    decide +kernel
  rw [←e]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> simp [bit,test,indicator]

def term (F : Formula v m) (W : Fin v → Bool → R) (Y : Fin v → R) :=
  (∏ c, indicator (Y (F c 0)) (Y (F c 1)) (Y (F c 2))) *
  ∏ x, ((1-Y x)*W x false+Y x*W x true)

open scoped Classical in
theorem eval_bits (F : Formula v m) (W : Fin v → Bool → R) (a : Fin v → Bool) :
    term F W (bit ∘ a)=(if Satisfies F a then ∏ x, W x (a x) else 0) := by
  have gate (c) := bool_test (R:=R) (a ∘ F c)
  have readout (x) : (1-bit (a x))*W x false+bit (a x)*W x true=W x (a x) := by
    cases a x <;> simp [bit]
  unfold term
  simp only [Function.comp_apply] at gate ⊢
  simp_rw [gate,readout]
  split_ifs with h
  · have sat (c) : ∃! t, a (F c t)=true := h c
    simp [sat]
  · obtain ⟨c,hc⟩ := not_forall.mp h
    rw [Finset.prod_eq_zero (Finset.mem_univ c) (by simp [hc]), zero_mul]

noncomputable local instance assnType (F : Formula v m) : Fintype {a // Satisfies F a} := Fintype.ofFinite _
noncomputable local instance confType (F : Formula v m) : Fintype (Config F) :=
  Fintype.ofEquiv {a // Satisfies F a} (assignments F)

theorem boolean_sum (F : Formula v m) (W : Fin v → Bool → R) :
    (∑ z : Config F, ∏ x, W x (read F z.val.1 x))=∑ a : Fin v → Bool, term F W (bit ∘ a) := by
  classical
  rw [weighted]
  simp_rw [eval_bits]
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter (Satisfies F)) (p:=Satisfies F)
    (fun _ => by simp) (fun a => ∏ x, W x (a x))).symm

end D5.S3.Geometry.AngularReadouts.KleinOctantBooleanSum
