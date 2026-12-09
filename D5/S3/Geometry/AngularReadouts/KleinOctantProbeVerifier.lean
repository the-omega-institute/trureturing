/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantProbeVerifier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantProbeVerifier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decode four five-bit half-arc readings per chart and check the pin and seam bits. Valid tag tables and geometric configurations are equivalent. Canonical packets recover each witness once and preserve its root weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantProbePackets
import D5.S3.Geometry.AngularReadouts.KleinOctantUniformFormula

namespace D5.S3.Geometry.AngularReadouts.KleinOctantProbeVerifier
open KleinOctantProbePositions KleinOctantProbePackets KleinOctantUniformFormula
open KleinOctantFivePorts KleinOctantFormulaSignals KleinOctantFormulaPorts ExactOneRookBlocks
open TriangularPortCollar KleinOctantExactOne
set_option autoImplicit false
variable {v m : ℕ} (F : Formula v m)

abbrev Tags := Bool → Block F → Tag
abbrev Readings := Bool → Block F → Packet
def place (a : Tags F) : Placement F := fun n i => (word (a n i),fill n (word (a n i)))
def bit (a : Tags F) (n : Bool) (i : Block F) := word (a n i)

def Valid (a : Tags F) : Prop :=
  (∀ n c, bit F a n (.inl (.inl c)) (some spare)=false ∧ bit F a n (.inl (.inl c)) none=false) ∧
  (∀ n (s : Station F) t, bit F a n (.inr s) (some t)=false) ∧
  (∀ n (s : Station F), bit F a n (.inl (.inr s)) none=bit F a (!n) (.inr s) none) ∧
  ∀ p : Live F, let l := address F p; let r := address F (partner F p)
                bit F a false (.inl l.1) (some l.2)=bit F a true (.inl r.1) (some r.2)

theorem valid_iff (a : Tags F) : Valid F a ↔ Fits F (place F a) := by
  have ok (n i) : fits n ((place F a) n i).1 ((place F a) n i).2 :=
    (unique_fill ..).mpr ⟨allowed _,rfl⟩
  have opp (n : Bool) (s : Station F) :
      lid ((place F a) n (.inl (.inr s))).2 none = reverse (lid ((place F a) (!n) (.inr s)).2 none) ↔
      bit F a n (.inl (.inr s)) none = bit F a (!n) (.inr s) none := by
    rw [lid_read (ok ..),lid_read (ok ..)]
    change code (signed n (if bit F a n _ none then (1:ZMod 4) else 0)) =
      reverse (code (signed (!n) (if bit F a (!n) _ none then 1 else 0))) ↔ _
    cases n <;> split <;> split <;> simp_all <;> decide
  constructor
  · rintro ⟨pins,sourcePins,joins,seams⟩
    exact ⟨ok,fun n c => ⟨(pin (ok ..) _).mpr (pins n c).1,(pin (ok ..) _).mpr (pins n c).2⟩,
      fun n s t => (pin (ok ..) _).mpr (sourcePins n s t),fun n s => (opp n s).mpr (joins n s),
      fun p => (seam (ok ..) (ok ..) ..).mpr (seams p)⟩
  · rintro ⟨_,pins,sourcePins,joins,seams⟩
    exact ⟨fun n c => ⟨(pin (ok ..) _).mp (pins n c).1,(pin (ok ..) _).mp (pins n c).2⟩,
      fun n s t => (pin (ok ..) _).mp (sourcePins n s t),fun n s => (opp n s).mp (joins n s),
      fun p => (seam (ok ..) (ok ..) ..).mp (seams p)⟩

def extract (z : Placement F) : Tags F := fun n i => tag (z n i).1

theorem restore {z : Placement F} (h : Fits F z) : place F (extract F z)=z := by
  funext n i
  obtain ⟨w,c⟩ := (unique_fill ..).mp (h.1 n i)
  exact Prod.ext (word_tag w) ((congrArg (fill n) (word_tag w)).trans c.symm)

def configs : {a // Valid F a} ≃ Config F where
  toFun a := ⟨place F a.val,(valid_iff ..).mp a.property⟩
  invFun z := ⟨extract F z.val,(valid_iff ..).mpr (by rw [restore F z.property]; exact z.property)⟩
  left_inv a := Subtype.ext (funext fun n => funext fun i => tag_word (a.val n i))
  right_inv z := Subtype.ext (restore F z.property)

def canonical (a : Tags F) : Readings F := fun n i => clean n (a n i)
def readTags (p : Readings F) : Tags F := fun n i => (decode n (p n i)).getD 0
def Accepts (p : Readings F) := (∀ n i, (decode n (p n i)).isSome=true) ∧ Valid F (readTags F p)

theorem trace_iff (p : Readings F) : Accepts F p ↔ ∃ a : Tags F,
    Valid F a ∧ ∀ n i, decode n (p n i)=some (a n i) := by
  constructor
  · rintro ⟨present,valid⟩
    refine ⟨readTags F p,valid,fun n i => ?_⟩
    have hp := present n i
    cases h : decode n (p n i) <;> simp_all [readTags]
  · rintro ⟨a,valid,each⟩
    have eq : readTags F p=a := funext fun n => funext fun i => by simp [readTags,each]
    exact ⟨fun n i => by simp [each],eq ▸ valid⟩

theorem recover_canonical (a : Tags F) : readTags F (canonical F a)=a := by
  funext n i
  simp [readTags,canonical,decode_clean]

theorem feasible : (∃ p, Accepts F p) ↔ ∃ a, Satisfies F a := by
  rw [←KleinOctantUniformFormula.feasible F]
  constructor
  · rintro ⟨p,_,h⟩
    exact ⟨configs F ⟨_,h⟩⟩
  · rintro ⟨z⟩
    let a := (configs F).symm z
    exact ⟨canonical F a.val,(trace_iff ..).mpr ⟨a.val,a.property,fun n i => decode_clean ..⟩⟩

noncomputable local instance tagType : Fintype {a // Valid F a} := Fintype.ofFinite _

/-- Use each canonical packet table once in the witness sum. -/
theorem weighted {R : Type*} [CommSemiring R] (W : Fin v → Bool → R) :
    (∑ a : {a // Valid F a}, ∏ x, W x (read F (data F (place F (readTags F (canonical F a.val)))) x)) =
      value F W := by
  simp only [recover_canonical]
  let _ := KleinOctantUniformFormula.chartType F
  unfold value
  exact (configs F).sum_comp (fun z => ∏ x, W x (read F (data F z.val) x))

end D5.S3.Geometry.AngularReadouts.KleinOctantProbeVerifier
