/- GID: D5/S3/Geometry/AngularReadouts/ColorSumEdgeBridge
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorSumEdgeBridge
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Five ternary vertices and seven full same-color graph edges impose p₂+q₂=s₂. Each compatible boundary has a unique extension preserving every common denominator and Boolean specialization. -/
import D5.S3.Geometry.AngularReadouts.ColorFullEdgeWire
import D5.S3.Geometry.AngularReadouts.ColorSameLayerDoubling

namespace D5.S3.Geometry.AngularReadouts.ColorSumEdgeBridge
set_option autoImplicit false

open ColorSameLayerWire ColorSameLayerExpansion ColorFullEdgeWire
open ColorSameLayerDoubling (colors)
abbrev Aux := Row × (Bool → Bool → Row)
def input (p q : Row) (b : Bool) := if b then q 2 else p 2
def side (p q : Row) (b : Bool) := if b then q else p
def assemble (p q s : Row) : Aux :=
  (![p 2,q 2,1-s 2],fun b => fill (colors b) (input p q b))

def link (p q s : Row) (a : Aux) :=
  simplex a.1 ∧ fullEdge a.1 s ∧ a.1 2+s 2=1 ∧ ∀ b,
    fullWire (colors b) (side p q b) (a.2 b) ∧ fullEdge (a.2 b true) a.1 ∧
    a.2 b true (colors b 1)+a.1 (colors b 1)=1

private theorem incoming (p q : Row) (b : Bool) : side p q b (colors b 0)=input p q b := by
  cases b <;> rfl
private theorem outgoing (b : Bool) (x : A) : fill (colors b) x true (colors b 1)=1-x := by simp [fill]

theorem characterize (p q s : Row) (hp : simplex p) (hq : simplex q) (hs : simplex s) (a : Aux) :
    link p q s a ↔ p 2+q 2=s 2 ∧ a=assemble p q s := by
  have side_ok (b : Bool) : simplex (side p q b) := by cases b <;> first | exact hp | exact hq
  constructor
  · rintro ⟨center,_,pin,wires⟩
    have eq (b : Bool) : a.2 b=fill (colors b) (input p q b) := by
      rw [←incoming]; exact unique (wires b).1.1
    have center_at (b : Bool) : a.1 (colors b 1)=input p q b := by
      have hit := (wires b).2.2
      rw [eq,outgoing] at hit
      linear_combination hit
    have first : a.1 0=p 2 := center_at false
    have second : a.1 1=q 2 := center_at true
    have third : a.1 2=1-s 2 := by linear_combination pin
    have total : a.1 0+a.1 1+a.1 2=1 := by simpa [Fin.sum_univ_three] using center.2
    refine ⟨by linear_combination total-first-second-pin,Prod.ext ?_ (funext eq)⟩
    funext k; fin_cases k <;> first | exact first | exact second | exact third
  · rintro ⟨sum,rfl⟩
    let a := assemble p q s
    have center : simplex a.1 := by
      constructor
      · intro k; fin_cases k <;> first | exact hp.1 2 | exact hq.1 2 | exact complement_good hs 2
      · simp [a,assemble,Fin.sum_univ_three,sum]
    have pin : a.1 2+s 2=1 := by simp [a,assemble]
    refine ⟨center,full_of_tight center hs 2 pin,pin,?_⟩
    intro b
    have w : wire (colors b) (side p q b (colors b 0)) (a.2 b) := by
      rw [incoming]
      have ok := (side_ok b).1 (colors b 0)
      have co := complement_good (side_ok b) (colors b 0)
      rw [incoming] at ok co
      exact fill_wire _ ok co
    have hit : a.2 b true (colors b 1)+a.1 (colors b 1)=1 := by
      change fill (colors b) (input p q b) true (colors b 1)+_=1
      rw [outgoing]
      have val : a.1 (colors b 1)=input p q b := by cases b <;> rfl
      rw [val]; abel
    exact ⟨(wire_iff _ (side_ok b) _).mpr w,full_of_tight (w.1 _) center _ hit,hit⟩

def locally (P : A → Prop) (a : Aux) := (∀ k, P (a.1 k)) ∧ ∀ b d k, P (a.2 b d k)
theorem inherited_values {P : A → Prop} (hz : P 0) (hc : ∀ x, P x → P (1-x))
    {p q s : Row} (hp : P (p 2)) (hq : P (q 2)) (hs : P (s 2)) :
    locally P (assemble p q s) := by
  constructor
  · intro k; fin_cases k <;> first | exact hp | exact hq | exact hc _ hs
  · intro b d k
    have h : P (input p q b) := by cases b <;> first | exact hp | exact hq
    exact inherited _ _ h (hc _ h) hz d k


end D5.S3.Geometry.AngularReadouts.ColorSumEdgeBridge
