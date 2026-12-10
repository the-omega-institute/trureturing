/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedTable
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATFirstTrueSignedTable
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Number the original vertices and block markers in a single edge table. Keep each original edge and add exactly one incidence row for each original vertex; classify all independent sets of this table. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedBlocks

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedTable
open Complexity.SAT KleinOctantSATFirstTrueGraph KleinOctantSATFirstTrueSignedBlocks
open KleinOctantSATFirstTrueTable (width quota number)
open KleinOctantSATClauseFreeVariables (names)
open KleinOctantSATAxisTableWords (Table)
open KleinOctantSATPathGraphFiles (endpoints)
open scoped Classical
set_option autoImplicit false
variable (f : CNF)

private abbrev base := KleinOctantSATFirstTrueTable.table f
def groupNumber : Block f ≃ Fin (quota f) :=
  (Equiv.sumCongr ((names f).orderIsoOfFin rfl).toEquiv.symm (Equiv.refl _)).trans finSumFinEquiv
def label : Augmented f ≃ Fin (width f+quota f) :=
  (Equiv.sumCongr (number f) (groupNumber f)).trans finSumFinEquiv

def original (i : Fin (width f)) := label f (.inl ((number f).symm i))
def marker (b : Block f) := label f (.inr b)
def pair : Fin (base f).rows ⊕ Fin (width f) → Fin (width f+quota f) × Fin (width f+quota f)
  | .inl e => (original f ((base f).atIndex e 0),original f ((base f).atIndex e 1))
  | .inr i => (original f i,marker f (block f ((number f).symm i)))

def table : Table 2 := ⟨width f+quota f,(base f).rows+width f,fun e =>
  let p := pair f (finSumFinEquiv.symm e)
  ![p.1,p.2]⟩

theorem row (e : Fin (base f).rows ⊕ Fin (width f)) :
    endpoints (table f) (finSumFinEquiv e)=pair f e := by
  change ((pair f (finSumFinEquiv.symm (finSumFinEquiv e))).1,
    (pair f (finSumFinEquiv.symm (finSumFinEquiv e))).2)=_
  rw [Equiv.symm_apply_apply]

theorem bounds : (table f).vertices ≤ 4*(Complexity.SAT.encode f).length ∧
    (table f).rows ≤ 9*(Complexity.SAT.encode f).length^2+3*(Complexity.SAT.encode f).length := by
  obtain ⟨v,e,q⟩ := KleinOctantSATFirstTrueTable.graph_bounds f
  have h := KleinOctantSATClauseQuotaReduction.counts f
  let L := (Complexity.SAT.encode f).length
  have w : width f ≤ 3*L := by change width f ≤ _ at v; dsimp [L]; omega
  have sq := Nat.pow_le_pow_left w 2
  change width f+quota f≤4*L ∧ (base f).rows+width f≤9*L^2+3*L
  change quota f≤L at q
  change (base f).rows ≤ (width f)^2 at e
  constructor
  · omega
  · nlinarith only [e,sq,w]

abbrev FileSet := {z : Fin (table f).vertices → Bool //
  KleinOctantSATPathIndependentEncoding.Independent (endpoints (table f)) z}
def part (z : Fin (table f).vertices → Bool) (x : Vertex f) := z (label f (.inl x))
def markers (z : Fin (table f).vertices → Bool) := Finset.univ.filter (fun b : Block f => z (marker f b)=true)
def join (s : Vertex f → Bool) (m : Finset (Block f)) := select f s m ∘ (label f).symm

theorem views (z : Fin (table f).vertices → Bool) : join f (part f z) (markers f z) = z := by
  funext i
  obtain ⟨x,rfl⟩ := (label f).surjective i
  cases x with
  | inl x => simp [join,select,part]
  | inr b =>
    change select f (part f z) (markers f z) ((label f).symm (label f (.inr b))) = _
    rw [Equiv.symm_apply_apply]
    change decide (b∈markers f z)=z (marker f b)
    cases h : z (marker f b) <;> simp [markers,h]

theorem valid (z : Fin (table f).vertices → Bool) :
    KleinOctantSATPathIndependentEncoding.Independent (endpoints (table f)) z ↔
      KleinOctantSATFirstTrueBijection.Independent f (part f z) ∧ markers f z ∈ (free f (part f z)).powerset := by
  let old := z ∘ original f
  have restr : old ∘ number f = part f z := by
    funext x; change z (original f (number f x)) = _; simp [original,part]
  constructor
  · intro h
    have ho : KleinOctantSATPathIndependentEncoding.Independent (endpoints (base f)) old := by
      intro e
      have k := h (finSumFinEquiv (.inl e))
      rw [row] at k
      exact k
    refine ⟨restr ▸ (KleinOctantSATFirstTrueTable.independent_iff f old).mp ho,Finset.mem_powerset.mpr ?_⟩
    intro b hb
    have mark := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    intro x hx eq
    have k := h (finSumFinEquiv (.inr (number f x)))
    rw [row] at k
    apply k
    simpa only [pair,original,part,Equiv.symm_apply_apply,eq] using And.intro hx mark
  · rintro ⟨ind,good⟩ e
    obtain ⟨e,rfl⟩ := finSumFinEquiv.surjective e
    rw [row]
    cases e with
    | inl e =>
      exact ((KleinOctantSATFirstTrueTable.independent_iff f old).mpr (restr.symm ▸ ind)) e
    | inr i =>
      rintro ⟨hx,hb⟩
      let x := (number f).symm i
      have mem : block f x∈markers f z := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩
      exact (Finset.mem_filter.mp (Finset.mem_powerset.mp good mem)).2 x hx rfl

abbrev Choices := (s : BaseSet f) × {m : Finset (Block f) // m ∈ (free f s.val).powerset}

def split : FileSet f ≃ Choices f where
  toFun z := ⟨⟨part f z.val,((valid f z.val).mp z.property).1⟩,
    ⟨markers f z.val,((valid f z.val).mp z.property).2⟩⟩
  invFun := fun ⟨s,m⟩ => by
    refine ⟨join f s.val m.val,(valid f _).mpr ?_⟩
    have p : part f (join f s.val m.val)=s.val := by funext x; simp [part,join,select]
    have q : markers f (join f s.val m.val)=m.val := by ext b; simp [markers,join,marker,select]
    rw [p,q]
    exact ⟨s.property,m.property⟩
  left_inv z := Subtype.ext (views f z.val)
  right_inv := by
    rintro ⟨s,m⟩
    apply Sigma.ext
    · apply Subtype.ext
      funext x; simp [part,join,select]
    · apply (Subtype.heq_iff_coe_eq (fun a => by
        change (a ∈ (free f (part f (join f s.val m.val))).powerset) ↔ _
        have p : part f (join f s.val m.val)=s.val := by funext x; simp [part,join,select]
        rw [p])).mpr
      change markers f (join f s.val m.val) = m.val
      ext b; simp [markers,join,marker,select]

end D5.S3.Geometry.AngularReadouts.KleinOctantSATFirstTrueSignedTable
