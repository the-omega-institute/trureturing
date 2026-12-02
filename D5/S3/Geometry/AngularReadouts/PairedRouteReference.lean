/- GID: D5/S3/Geometry/AngularReadouts/PairedRouteReference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairedRouteReference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A proper difference span characterizes common blind references in every dimension. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
namespace D5.S3.Geometry.AngularReadouts.PairedRouteReference

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Pilot (d : ℕ) := {h : Space d // ‖h‖=1}

structure Design where
  dim : ℕ
  size : ℕ
  left : Fin size → Space dim
  right : Fin size → Space dim

def differences (D : Design) : Submodule ℝ (Space D.dim) :=
  Submodule.span ℝ (Set.range (fun i => D.left i-D.right i))

def signed (D : Design) (h : Pilot D.dim) (i : Fin D.size) : ℝ × ℝ :=
  (inner ℝ (D.left i) h.val,inner ℝ (D.right i) h.val)

def Blind (D : Design) (h : Pilot D.dim) : Prop :=
  ∀ i, (signed D h i).1=(signed D h i).2

private theorem orthogonal (D : Design) (h : Pilot D.dim) :
    Blind D h ↔ h.val ∈ (differences D)ᗮ := by
  constructor
  · intro blind x hx
    induction hx using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨i,rfl⟩ := hu
      rw [inner_sub_left,sub_eq_zero]
      exact blind i
    | zero => simp
    | add u v hu hv iu iv => rw [inner_add_left,iu,iv,add_zero]
    | smul a u hu ih => simp [real_inner_smul_left,ih]
  · intro orth i
    have m : D.left i-D.right i ∈ differences D :=
      Submodule.subset_span (Set.mem_range_self i)
    exact sub_eq_zero.mp (by simpa only [signed,inner_sub_left] using orth _ m)

private theorem blind_span (D : Design) :
    (∃ h, Blind D h) ↔ differences D ≠ ⊤ := by
  constructor
  · rintro ⟨h,blind⟩ top
    have z := (orthogonal D h).mp blind
    rw [top,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at z
    have n := h.property
    rw [z,norm_zero] at n
    norm_num at n
  · intro proper
    have nz : (differences D)ᗮ ≠ ⊥ := fun e => proper (Submodule.orthogonal_eq_bot_iff.mp e)
    obtain ⟨x,member,xne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot nz
    let h : Pilot D.dim := ⟨‖x‖⁻¹ • x,norm_smul_inv_norm xne⟩
    exact ⟨h,(orthogonal D h).mpr ((differences D)ᗮ.smul_mem _ member)⟩

private theorem too_few (D : Design) (few : D.size<D.dim) : ∃ h, Blind D h := by
  apply (blind_span D).mpr
  intro top
  have dim := finrank_le_of_span_eq_top (R:=ℝ) top
  have impossible : D.dim ≤ D.size := by simpa using dim
  exact (not_le.mpr few) impossible

def Compatible {n : ℕ} (f g e : Fin n → ℝ) : Prop :=
  ∃ report : Fin n → ℝ, ∀ i, |report i-f i|≤e i ∧ |report i-g i|≤e i

private theorem boxes {n : ℕ} (f g e : Fin n → ℝ) :
    Compatible f g e ↔ ∀ i, |f i-g i|≤2*e i := by
  constructor
  · rintro ⟨report,hr⟩ i
    obtain ⟨a,b⟩ := hr i
    obtain ⟨al,au⟩ := abs_le.mp a
    obtain ⟨bl,bu⟩ := abs_le.mp b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro h
    refine ⟨fun i => (f i+g i)/2,?_⟩
    intro i
    obtain ⟨lo,hi⟩ := abs_le.mp (h i)
    constructor <;> apply abs_le.mpr <;> constructor <;> linarith

/-- The mixed response at homogeneous signed overlap z and positive squared scale B.
The normalized overlap is z / (4√B), so its squared share is z² / (16B). -/
def meter (B z : ℝ) : ℝ :=
  let x := z^2 / (16*B)
  8*(1+3*x-4*x^2)/15

/-- At a single label the mixed meter identifies the two equal magnitudes and one complementary squared-share condition. -/
private theorem meter_eq (B z w : ℝ) (hB : 0 < B) :
    meter B z = meter B w ↔ z=w ∨ z= -w ∨ z^2+w^2=12*B := by
  have den : 120 * B^2 ≠ 0 := by positivity
  have factor : meter B z - meter B w =
      (z-w)*(z+w)*(12*B-z^2-w^2)/(120*B^2) := by
    unfold meter
    field_simp
    ring
  rw [← sub_eq_zero,factor,div_eq_zero_iff]
  simp only [den,or_false,mul_eq_zero]
  constructor
  · rintro ((a|b)|c)
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (by linarith))
  · rintro (a|b|c)
    · exact Or.inl (Or.inl (by linarith))
    · exact Or.inl (Or.inr (by linarith))
    · exact Or.inr (by linarith)

/-- The observed left and right route overlaps at each address for a common reference. -/
def readings (D : Design) (h : Pilot D.dim) : Fin D.size → ℝ × ℝ := signed D h

def ReferenceLaw (D : Design) (h : Pilot D.dim) (v : Fin D.size → ℝ × ℝ) : Prop :=
  v = readings D h ∧ (Blind D h ↔ ∀ i, (v i).1 = (v i).2)

/-- Properties that hold for a design before choosing a unit reference. -/
def DesignLaw (D : Design) : Prop :=
  ((∃ u, Blind D u) ↔ differences D ≠ ⊤) ∧
  (D.size<D.dim → ∃ u : Pilot D.dim, ∀ i (f : ℝ → ℝ),
    f (signed D u i).1=f (signed D u i).2) ∧
  (∀ (f g e : Fin D.size → ℝ), Compatible f g e ↔ ∀ i, |f i-g i|≤2*e i) ∧
  (∀ B z w : ℝ, 0 < B → (meter B z = meter B w ↔
    z = w ∨ z = -w ∨ z^2+w^2 = 12*B))

/-- Design-wide blind directions, coordinatewise report compatibility, the mixed-meter
collision alternatives, and signed readings for each chosen reference. -/
theorem blind_reference_law (D : Design) :
    DesignLaw D ∧ ∀ h : Pilot D.dim, ReferenceLaw D h (readings D h) := by
  refine ⟨?_, fun _ => ⟨rfl, Iff.rfl⟩⟩
  refine ⟨blind_span D,?_,boxes,meter_eq⟩
  intro few
  obtain ⟨u,blind⟩ := too_few D few
  exact ⟨u,fun i f => congrArg f (blind i)⟩

end D5.S3.Geometry.AngularReadouts.PairedRouteReference
