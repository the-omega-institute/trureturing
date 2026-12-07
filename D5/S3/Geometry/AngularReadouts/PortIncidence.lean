/- GID: D5/S3/Geometry/AngularReadouts/PortIncidence
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/PortIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gluing exported square-lattice ports at visible terminals yields a simple bipartite incidence graph with a unique edge for each data variable. -/
import D5.S3.Geometry.AngularReadouts.LatticePortExport

namespace D5.S3.Geometry.AngularReadouts.PortIncidence
open D5.S3.Geometry.AngularReadouts
open LatticePortExport RawBilinearPort EvenAngularWords
set_option autoImplicit false

variable {I S D : Type*}

/-- The two named ends of a port are distinct. Other ports may reuse either name. -/
structure Port (S : Type*) where
  matrix : Mat
  first : S
  second : S
  distinct : first ≠ second

def dark (b : Bond) := if color b.start = 0 then b.finish else b.start
def light (b : Bond) := if color b.start = 0 then b.start else b.finish

private theorem dark_ne_zero (b : Bond) : color (dark b) ≠ 0 := by
  unfold dark
  split_ifs with h
  · exact fun e => opposite b (h.trans e.symm)
  · assumption

theorem light_zero (b : Bond) : color (light b) = 0 := by
  unfold light
  split_ifs with h
  · exact h
  · have opp := opposite b
    unfold color at *
    omega

/-- A dark coordinate is always private. A light coordinate is shared only at the two terminals. -/
def name (P : I → Port S) (p : I) (x : Point) : S ⊕ (I × Point) :=
  if x = source (parameters (P p).matrix).1.length then .inl (P p).first
  else if x = sink then .inl (P p).second else .inr (p,x)

theorem name_dark (P : I → Port S) (p : I) (b : Bond) :
    name P p (dark b) = .inr (p,dark b) := by
  have h := dark_ne_zero b
  have hs := terminals_same_color (P p).matrix
  have hz : color sink = 0 := rfl
  have e : dark b ≠ source (parameters (P p).matrix).1.length := by
    intro eq
    exact h ((congrArg color eq).trans (hs.trans hz))
  have f : dark b ≠ sink := fun eq => h ((congrArg color eq).trans hz)
  simp [name,e,f]

private theorem name_injective (P : I → Port S) (p : I) : Function.Injective (name P p) := by
  classical
  let recover : S ⊕ (I × Point) → Point :=
    Sum.elim (fun s => if s = (P p).first then source (parameters (P p).matrix).1.length else sink) Prod.snd
  apply Function.LeftInverse.injective (g := recover)
  intro x
  unfold name
  split_ifs <;> simp_all [recover,Ne.symm (P p).distinct]

private theorem bond_injective {a b : Bond} (hd : dark a = dark b) (hl : light a = light b) : a = b := by
  let decode (x y : Point) : Bond :=
    ⟨(min x.1 y.1,min x.2 y.2),decide (x.1 ≠ y.1)⟩
  have read (v : Bond) : decode (dark v) (light v) = v := by
    rcases v with ⟨⟨x,y⟩,d⟩
    cases d <;> by_cases h : color (x,y) = 0 <;>
      simp [decode,dark,light,Bond.finish,h,Nat.min_def]
  rw [← read a,← read b,hd,hl]

abbrev FixedEdge (P : I → Port S) := (p : I) × Slot (parameters (P p).matrix).1.length
abbrev Edge (P : I → Port S) (D : Type*) := FixedEdge P ⊕ D
abbrev DarkSite (I D : Type*) := (I × Point) ⊕ D
abbrev LightSite (I S : Type*) := S ⊕ (I × Point)

/-- Incidence is oriented from dark to light solely for canonical storage.
Each data edge has a fresh degree-one dark endpoint. -/
def ends (P : I → Port S) (attach : D → S) :
    Edge P D → DarkSite I D × LightSite I S
  | .inl ⟨p,k⟩ =>
    let b := key _ k
    (.inl (p,dark b), name P p (light b))
  | .inr d => (.inr d,.inl (attach d))

/-- The last spine bond reaches the second terminal from a private neighbor. -/
theorem at_sink (P : I → Port S) (attach : D → S) (p : I) :
    ends P attach (.inl ⟨p,.inr 3⟩) = (.inl (p,(2,1)),.inl (P p).second) := by
  simp [ends,key,dark,light,color,Bond.finish,name,source,sink]

theorem ends_injective (P : I → Port S) (attach : D → S) : Function.Injective (ends P attach) := by
  rintro (⟨p,k⟩|d) (⟨q,l⟩|e) eq
  · have ids := congrArg Prod.fst eq
    simp only [ends,Sum.inl.injEq,Prod.mk.injEq] at ids
    obtain ⟨rfl,hd⟩ := ids
    have hl := name_injective P p (congrArg Prod.snd eq)
    have slots := unique_keys _ (bond_injective hd hl)
    cases slots
    rfl
  · simp [ends] at eq
  · simp [ends] at eq
  · have h := congrArg Prod.fst eq
    simpa [ends] using h

def parameter (P : I → Port S) : Edge P D → ℚ ⊕ D
  | .inl ⟨p,k⟩ => .inl (atSlot (parameters (P p).matrix).1 (parameters (P p).matrix).2 k)
  | .inr d => .inr d

/-- Even coincident attachment sites do not merge two input-variable edges. -/
theorem variable_iff (P : I → Port S) (d : D) (e : Edge P D) :
    parameter P e = .inr d ↔ e = .inr d := by
  rcases e with ⟨p,k⟩|v <;> simp [parameter]

end D5.S3.Geometry.AngularReadouts.PortIncidence
