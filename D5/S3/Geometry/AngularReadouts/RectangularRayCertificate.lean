/- GID: D5/S3/Geometry/AngularReadouts/RectangularRayCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RectangularRayCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every accepted point in a rectangular box has one Boolean tableau witness, preserving the full independent-slot polynomial coefficient by coefficient. -/
import D5.S3.Geometry.AngularReadouts.RayTableauBits
import D5.S3.Geometry.AngularReadouts.AxisFramePolynomial

namespace D5.S3.Geometry.AngularReadouts.RectangularRayCertificate
open BlueprintRayAddress ProjectiveRayTerminal BinaryLiftTrace RayTableauBits
open PrimitiveGateReduction IntervalBlueprintSlots SortedRayRecords IntervalSlotReader
open SparsePinnedRay SparseSlotOrientations IntervalTape RectangularRayQueries
open AxisRaySums FreeSlotPolynomial
set_option autoImplicit false
variable {n : ℕ}

def root (b : Index n → Bool) := ray (readState b 0)

def observations (ps : Pins n) (ws : List Window) (gs : List Gate) :=
  SlotCompletion.tests gs ws ∧ ∀ x ∈ ps.entries, (gs[x.1.val]?).map slot=some (readName x.2)

def Accept (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) (b : Index n → Bool) :=
  regular b ∧ Valid (digitsOf c (readGate b)) (readState b) (readCarries b) ∧
    root b≤box ∧ observations ps ws (List.ofFn (readGate b))

instance (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) (b : Index n → Bool) :
    Decidable (Accept ps ws c box b) := by
  unfold Accept regular Valid Rows RayBinaryColumns.Columns observations SlotCompletion.tests
  infer_instance

def certificate (c : Fin 3) (a : Fin n → Gate) :=
  write a (state (digitsOf c a)) (wires (digitsOf c a))

theorem gate_certificate (c : Fin 3) (a : Fin n → Gate) : readGate (certificate c a)=a :=
  (RayTableauBits.roundtrip a (state (digitsOf c a)) (wires (digitsOf c a))).1

theorem root_certificate (c : Fin 3) (a : Fin n → Gate) :
    root (certificate c a)=address c (List.ofFn a) := by
  simp only [root,certificate,(RayTableauBits.roundtrip a (state (digitsOf c a)) (wires (digitsOf c a))).2.1,initial,list_digits,address]

theorem native_certificate (c : Fin 3) (a : Fin n → Gate) :
    regular (certificate c a) ∧ Valid (digitsOf c (readGate (certificate c a)))
      (readState (certificate c a)) (readCarries (certificate c a)) := by
  obtain ⟨g,s,t,r⟩ := RayTableauBits.roundtrip a (state (digitsOf c a)) (wires (digitsOf c a))
  change regular (write a _ _) ∧ Valid (digitsOf c (readGate (write a _ _))) (readState (write a _ _)) (readCarries (write a _ _))
  rw [g,s,t]
  exact ⟨r,(valid_iff ..).mpr ⟨rfl,rfl⟩⟩

theorem determined (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) (b : Index n → Bool)
    (ok : Accept ps ws c box b) : b=certificate c (readGate b) := by
  obtain ⟨s,t⟩ := (valid_iff ..).mp ok.2.1
  conv_lhs => rw [← canonical_bits b ok.1,s,t]
  rfl

private theorem address_injective (c : Fin 3) :
    Function.Injective (fun a : Fin n → Gate => address c (List.ofFn a)) := by
  have inverse (a : Fin n → Gate) :
      (primitiveRead (3*n) (address c (List.ofFn a))).bind (unpack c)=some (List.ofFn a) := by
    let bs := blocksFor c (List.ofFn a)
    have read := (primitive_iff (3*n) (address c (List.ofFn a)) (word bs)).mpr
      ⟨by simp [bs,SortedRayRecords.size],rfl⟩
    simp [read,unpack,bs,parse_word,gates_blocksFor]
  intro a b eq
  have h := congrArg (fun p => (primitiveRead (3*n) p).bind (unpack c)) eq
  exact List.ofFn_injective (Option.some.inj ((inverse a).symm.trans (h.trans (inverse b))))

theorem root_injective (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    Set.InjOn root {b | Accept ps ws c box b} := by
  intro a ha b hb eq
  rw [determined _ _ _ _ _ ha,determined _ _ _ _ _ hb,root_certificate,root_certificate] at eq
  exact (determined _ _ _ _ _ ha).trans ((congrArg (certificate c) (address_injective c eq)).trans (determined _ _ _ _ _ hb).symm)

theorem accepted_iff (ps : Pins n) (ws : List Window) (c : Fin 3) (box p : Ray) :
    p≤box ∧ verify ps ws c p=true ↔ ∃ b, Accept ps ws c box b ∧ root b=p := by
  constructor
  · rintro ⟨le,yes⟩
    obtain ⟨gs,len,rfl,win,pins⟩ := (gate_witness ..).mp yes
    obtain ⟨a,rfl⟩ : ∃ a : Fin n → Gate, List.ofFn a=gs := by subst n; exact ⟨gs.get,List.ofFn_get gs⟩
    have h := native_certificate c a
    refine ⟨certificate c a,⟨h.1,h.2,root_certificate c a ▸ le,?_⟩,root_certificate c a⟩
    rw [gate_certificate]
    exact ⟨win,pins⟩
  · rintro ⟨b,ok,rfl⟩
    have eq := congrArg root (determined _ _ _ _ _ ok)
    rw [root_certificate] at eq
    exact ⟨ok.2.2.1,(gate_witness ..).mpr ⟨_,List.length_ofFn,eq,ok.2.2.2⟩⟩

open scoped Classical in
theorem sum_bits {R : Type*} [AddCommMonoid R] (weight : List Gate → R)
    (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    ∑ p ∈ Finset.Iic box, score weight ps ws c p =
      ∑ b : Index n → Bool, if Accept ps ws c box b then weight (List.ofFn (readGate b)) else 0 := by
  classical
  let good := Finset.univ.filter (Accept ps ws c box)
  have image_eq : good.image root=(Finset.Iic box).filter (fun p => verify ps ws c p=true) := by
    ext p
    simp only [good,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_Iic,accepted_iff]
  rw [← Finset.sum_filter]
  change _=∑ b ∈ good, _
  have keep : ∑ p ∈ Finset.Iic box, score weight ps ws c p =
      ∑ p ∈ good.image root, score weight ps ws c p := by
    rw [image_eq]
    apply (Finset.sum_subset (Finset.filter_subset ..) _).symm
    intro p hp hn
    have bad : ¬verify ps ws c p=true := fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [score,bad]
  rw [keep,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro b hb
    have ok := (Finset.mem_filter.mp hb).2
    have yes := ((accepted_iff ps ws c box (root b)).mpr ⟨b,ok,rfl⟩).2
    have eq := congrArg root (determined _ _ _ _ _ ok)
    rw [root_certificate] at eq
    rw [eq] at yes ⊢
    exact score_address _ _ _ _ _ List.length_ofFn yes
  · intro a ha b hb
    exact root_injective ps ws c box (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2

open scoped Classical in
theorem polynomial (ps : Pins n) (ws : List Window) (c : Fin 3) (box : Ray) :
    AxisFramePolynomial.polynomial ps ws c box=
      ∑ b : Index n → Bool, if Accept ps ws c box b then
        ∏ i, MvPolynomial.X (R:=ℚ) (i,name (slot (readGate b i))) else 0 := by
  rw [AxisFramePolynomial.polynomial,sum_bits]
  simp only [AxisFramePolynomial.term_on]

end D5.S3.Geometry.AngularReadouts.RectangularRayCertificate
