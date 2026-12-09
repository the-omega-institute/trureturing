/- GID: D5/S3/Geometry/AngularReadouts/ColorSameLayerWire
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorSameLayerWire
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two ternary rows and three same-color saturated edges copy a coordinate to another color. Both auxiliary rows are uniquely determined for rational and signed integer witnesses with shared zeros. -/
import D5.S3.Geometry.AngularReadouts.ColorConflictModel

namespace D5.S3.Geometry.AngularReadouts.ColorSameLayerWire
set_option autoImplicit false

abbrev C := Fin 3
abbrev A := ℚ × ℤ
abbrev Row := C → A

def good (x : A) := 0≤x.1 ∧ (x.1=0 → x.2=0)
def simplex (r : Row) := (∀ k, good (r k)) ∧ ∑ k, r k=1

theorem good_add {a b : A} (ha : good a) (hb : good b) : good (a+b) := by
  refine ⟨add_nonneg ha.1 hb.1,?_⟩
  change a.1+b.1=0 → a.2+b.2=0
  intro eq
  rw [ha.2 (by linarith only [eq,ha.1,hb.1]),hb.2 (by linarith only [eq,ha.1,hb.1]),add_zero]

theorem complement_good {r : Row} (h : simplex r) (k : C) : good (1-r k) := by
  have s : r 0+r 1+r 2=1 := by simpa [Fin.sum_univ_three,add_assoc] using h.2
  fin_cases k
  · change good (1-r 0)
    convert good_add (h.1 1) (h.1 2) using 1; linear_combination -s
  · change good (1-r 1)
    convert good_add (h.1 0) (h.1 2) using 1; linear_combination -s
  · change good (1-r 2)
    convert good_add (h.1 0) (h.1 1) using 1; linear_combination -s

-- σ 0 is the incoming physical color and σ 1 the outgoing physical color.
def fill (σ : Equiv.Perm C) (x : A) (b : Bool) (k : C) : A :=
  (if b then ![x,1-x,0] else ![1-x,x,0]) (σ.symm k)
def wire (σ : Equiv.Perm C) (x : A) (g : Bool → Row) :=
  (∀ b, simplex (g b)) ∧ x+g false (σ 0)=1 ∧
  g false (σ 0)+g true (σ 0)=1 ∧ g false (σ 1)+g true (σ 1)=1

private theorem total (σ : Equiv.Perm C) (r : Row) (h : simplex r) :
    r (σ 0)+r (σ 1)+r (σ 2)=1 := by
  have eq := (Equiv.sum_comp σ r).trans h.2
  simpa [Fin.sum_univ_three,add_assoc] using eq

theorem fill_wire (σ : Equiv.Perm C) {x : A} (ok : good x) (comp : good (1-x)) :
    wire σ x (fill σ x) := by
  refine ⟨?_,by simp [fill],by simp [fill],by simp [fill]⟩
  intro b
  constructor
  · intro k
    obtain ⟨i,rfl⟩ := σ.surjective k
    cases b <;> fin_cases i <;> simp [fill,good] at ok comp ⊢ <;> tauto
  · rw [←Equiv.sum_comp σ (fill σ x b)]
    cases b <;> simp [Fin.sum_univ_three,fill]

theorem unique {σ : Equiv.Perm C} {x : A} {g : Bool → Row} (ok : wire σ x g) :
    g=fill σ x := by
  obtain ⟨simplices,input,first,second⟩ := ok
  have a := total σ _ (simplices false)
  have b := total σ _ (simplices true)
  have vanish : g false (σ 2)+g true (σ 2)=0 := by linear_combination a+b-first-second
  have both_zero {s t : A} (hs : good s) (ht : good t) (eq : s+t=0) : s=0 ∧ t=0 := by
    have q : s.1+t.1=0 := congrArg Prod.fst eq
    have s0 : s.1=0 := by linarith only [q,hs.1,ht.1]
    have t0 : t.1=0 := by linarith only [q,hs.1,ht.1]
    exact ⟨Prod.ext s0 (hs.2 s0),Prod.ext t0 (ht.2 t0)⟩
  obtain ⟨az,bz⟩ := both_zero ((simplices false).1 _) ((simplices true).1 _) vanish
  funext side k
  obtain ⟨i,rfl⟩ := σ.surjective k
  cases side <;> fin_cases i <;> simp [fill]
  · linear_combination input
  · linear_combination a-input-az
  · exact az
  · linear_combination first-input
  · linear_combination second-a+input+az
  · exact bz

theorem output (σ : Equiv.Perm C) (x : A) : fill σ x false (σ 1)=x := by simp [fill]

theorem inherited {Q : A → Prop} (σ : Equiv.Perm C) (x : A) (hx : Q x) (hc : Q (1-x)) (hz : Q 0)
    (b : Bool) (k : C) : Q (fill σ x b k) := by
  obtain ⟨i,rfl⟩ := σ.surjective k
  cases b <;> fin_cases i <;> simp [fill,hx,hc,hz]


end D5.S3.Geometry.AngularReadouts.ColorSameLayerWire
