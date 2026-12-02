/- GID: D5/S3/Geometry/AngularReadouts/PairedRouteReference
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PairedRouteReference
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Common blind unit references are characterized by the span of paired route differences; independently fitted references can agree on all four labeled waist-route addresses. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.FinCases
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

private def vec (a b c d : ℝ) : Space 4 := WithLp.toLp 2 ![a,b,c,d]

/-- Hamilton multiplication in scalar-first coordinates. -/
private def product (p q : Space 4) : Space 4 := vec
  (p 0*q 0-p 1*q 1-p 2*q 2-p 3*q 3)
  (p 0*q 1+p 1*q 0+p 2*q 3-p 3*q 2)
  (p 0*q 2-p 1*q 3+p 2*q 0+p 3*q 1)
  (p 0*q 3+p 1*q 2-p 2*q 1+p 3*q 0)

private def transport (l q r : Space 4) : Space 4 :=
  product (product l q) (vec (r 0) (-r 1) (-r 2) (-r 3))

/-- Homogeneous route vectors for the native six-bit addresses 0, 1, 2 and 8, in that order. -/
private def placed (q : Space 4) : Fin 4 → Space 4 :=
  let a := vec 1 1 1 1
  let b := vec 1 1 1 (-1)
  let c := vec 1 1 (-1) 1
  ![transport a q a, transport a q b, transport a q c, transport b q a]

def waist : Design := ⟨4,4,placed (vec 745 144 0 0),placed (vec 756 65 0 0)⟩

/-- The final meter takes a squared unit overlap. The homogeneous route vectors have squared norm 16·575761. -/
def meter (z : ℝ) : ℝ :=
  let X := z^2/(16*575761)
  8*(1+3*X-4*X^2)/15

private def fixturePilot (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=1) : Pilot 4 :=
  ⟨vec a b c d, by
    have n:=EuclideanSpace.real_norm_sq_eq (vec a b c d)
    rw [Fin.sum_univ_four] at n
    change ‖vec a b c d‖^2=a^2+b^2+c^2+d^2 at n
    nlinarith [norm_nonneg (vec a b c d)]⟩

def firstPilot : Pilot 4 := fixturePilot 1 0 0 0 (by norm_num)
def secondPilot : Pilot 4 := fixturePilot (180/181) 0 (-19/181) 0 (by norm_num)

private theorem route_norms (i : Fin 4) : ‖waist.left i‖^2=16*575761 ∧ ‖waist.right i‖^2=16*575761 := by
  change ‖placed (vec 745 144 0 0) i‖^2 = _ ∧ ‖placed (vec 756 65 0 0) i‖^2 = _
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_four,Fin.sum_univ_four]
  fin_cases i <;> norm_num [placed,transport,product,vec]

private theorem paired_fixtures : firstPilot.val ≠ secondPilot.val ∧
    firstPilot.val ≠ -secondPilot.val ∧
    (∀ i, (signed waist firstPilot i).1=(signed waist secondPilot i).2) := by
  constructor
  · intro h
    have e := congrArg (fun v : Space 4 => v 0) h
    norm_num [firstPilot,secondPilot,fixturePilot,vec] at e
  constructor
  · intro h
    have e := congrArg (fun v : Space 4 => v 0) h
    norm_num [firstPilot,secondPilot,fixturePilot,vec] at e
  · intro i
    change Fin 4 at i
    change inner ℝ (placed (vec 745 144 0 0) i) firstPilot.val =
      inner ℝ (placed (vec 756 65 0 0) i) secondPilot.val
    rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
    fin_cases i <;> norm_num [placed,transport,product,firstPilot,secondPilot,fixturePilot,vec,dotProduct,Fin.sum_univ_four]


private def coordDot (x y : Space 4) : ℝ := x 0*y 0+x 1*y 1+x 2*y 2+x 3*y 3

private theorem dot4 (x y : Space 4) : inner ℝ x y = coordDot x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [coordDot,dotProduct,Fin.sum_univ_four,mul_comm]

private theorem full_rank : differences waist = ⊤ := by
  by_contra proper
  obtain ⟨h,blind⟩ := (blind_span waist).mpr proper
  have eq (i : Fin 4) :
      inner ℝ (placed (vec 745 144 0 0) i) h.val =
      inner ℝ (placed (vec 756 65 0 0) i) h.val := blind i
  have coords (i : Fin 4) : coordDot (placed (vec 745 144 0 0) i) h.val =
      coordDot (placed (vec 756 65 0 0) i) h.val :=
    (dot4 _ _).symm.trans ((eq i).trans (dot4 _ _))
  have a := coords 0
  have b := coords 1
  have c := coords 2
  have d := coords 3
  norm_num [coordDot,placed,transport,product,vec] at a b c d
  have zs : h.val.ofLp (0:Fin 4)=0 ∧ h.val.ofLp (1:Fin 4)=0 ∧
      h.val.ofLp (2:Fin 4)=0 ∧ h.val.ofLp (3:Fin 4)=0 := by
    refine ⟨?_,?_,?_,?_⟩ <;> linarith only [a,b,c,d]
  have zero : h.val=0 := by
    ext i
    change Fin 4 at i
    fin_cases i
    · exact zs.1
    · exact zs.2.1
    · exact zs.2.2.1
    · exact zs.2.2.2
  have n := h.property
  rw [zero,norm_zero] at n
  norm_num at n

/-- At a single label the mixed meter identifies the two equal magnitudes and one complementary squared-share condition. -/
private theorem meter_eq (z w : ℝ) :
    meter z=meter w ↔ z=w ∨ z= -w ∨ z^2+w^2=12*575761 := by
  have factor : meter z-meter w =
      (z-w)*(z+w)*(12*575761-z^2-w^2)/(120*575761^2) := by unfold meter; ring
  rw [← sub_eq_zero,factor,div_eq_zero_iff]
  norm_num [mul_eq_zero]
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
  (∀ i, ‖waist.left i‖^2=16*575761 ∧ ‖waist.right i‖^2=16*575761) ∧
  differences waist=⊤ ∧ firstPilot.val≠secondPilot.val ∧ firstPilot.val≠-secondPilot.val ∧
  (∀ i (f : ℝ → ℝ), f (signed waist firstPilot i).1=f (signed waist secondPilot i).2) ∧
  (∀ z w : ℝ, meter z=meter w ↔ z=w ∨ z= -w ∨ z^2+w^2=12*575761)

/-- The span criterion controls common signed blind references in every finite dimension.
The explicit waist pair spans all four directions at the selected addresses, while separately
fitted unit references agree at every label for every scalar postprocessing. -/
theorem blind_reference_law (D : Design) :
    DesignLaw D ∧ ∀ h : Pilot D.dim, ReferenceLaw D h (readings D h) := by
  refine ⟨?_, fun _ => ⟨rfl, Iff.rfl⟩⟩
  refine ⟨blind_span D,?_,boxes,route_norms,full_rank,
    paired_fixtures.1,paired_fixtures.2.1,?_,meter_eq⟩
  · intro few
    obtain ⟨u,blind⟩ := too_few D few
    exact ⟨u,fun i f => congrArg f (blind i)⟩
  · intro i f
    exact congrArg f (paired_fixtures.2.2 i)

end D5.S3.Geometry.AngularReadouts.PairedRouteReference
