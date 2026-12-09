/- GID: D5/S3/Geometry/AngularReadouts/ColorFaceFifths
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ColorFaceFifths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A compatible rational and integer assignment on ternary color rows can be rounded to fifths. On two-color faces the larger coordinate is selected, with parity breaking half ties. Fully supported rows use the fixed pattern (1,2,2)/5. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantIntegralLink

namespace D5.S3.Geometry.AngularReadouts.ColorFaceFifths
set_option autoImplicit false
abbrev Color := Fin 3
inductive Grade | absent | pick | light | heavy | unit deriving DecidableEq
open Grade

def weights : Grade → ℤ × ℤ
  | absent => (0,0)
  | pick => (1,1)
  | light => (2,0)
  | heavy => (3,1)
  | unit => (5,1)

def Box (n : ℤ) (p : ℤ × ℤ) :=
  0≤p.1 ∧ p.1≤n ∧ -1≤p.2 ∧ p.2≤1 ∧ (p.1=0 → p.2=0) ∧ (p.1=n → p.2=1)

def leads (a : ℚ) (z : ℤ) := 1/2<a ∨ (a=1/2 ∧ z%2=1)
def fits (a : ℚ) (z : ℤ) : Grade → Prop
  | absent => a=0
  | unit => a=1
  | heavy => 0<a ∧ a<1 ∧ leads a z
  | _ => 0<a ∧ a<1

inductive Face | full | point (i : Color) | side (missing : Color) (next : Bool) deriving DecidableEq
def grade : Face → Color → Grade
  | .full,k => if k=0 then pick else light
  | .point i,k => if k=i then unit else absent
  | .side i b,k => if k=i then absent else if k=(if b then i+1 else i+2) then heavy else light

theorem total (f : Face) : weights (grade f 0)+weights (grade f 1)+weights (grade f 2)=(5,1) := by
  cases f with
  | full => decide
  | point i => revert i; decide +kernel
  | side i b => revert i b; decide +kernel

theorem bounded (g : Grade) : Box 5 (weights g) := by unfold Box; cases g <;> decide

private theorem rotate {R : Type*} [AddCommMonoid R] (p : Color → R) (i : Color) :
    p i+p (i+1)+p (i+2)=p 0+p 1+p 2 := by
  fin_cases i
  · rfl
  · change p 1+p 2+p 0=_; ac_rfl
  · change p 2+p 0+p 1=_; ac_rfl

private theorem cycleCases : ∀ i k : Color, k=i ∨ k=i+1 ∨ k=i+2 := by decide +kernel
private theorem different : ∀ i : Color, i+1≠i ∧ i+2≠i ∧ i+1≠i+2 := by decide +kernel

theorem choose_face (p : Color → ℚ) (z : Color → ℤ) (pos : ∀ i, 0≤p i)
    (sum : p 0+p 1+p 2=1) (integral : z 0+z 1+z 2=1) (zero : ∀ i, p i=0 → z i=0) :
    ∃ f : Face, ∀ i, fits (p i) (z i) (grade f i) := by
  classical
  have s (i : Color) := (rotate p i).trans sum
  have t (i : Color) := (rotate z i).trans integral
  by_cases point : ∃ i, p i=1
  · obtain ⟨i,one⟩ := point
    refine ⟨.point i,fun k => ?_⟩
    have d := different i
    rcases cycleCases i k with rfl|rfl|rfl
    · simpa [grade,fits] using one
    · simp [grade,fits,d.1]; linarith only [s i,one,pos (i+1),pos (i+2)]
    · simp [grade,fits,d.2.1]; linarith only [s i,one,pos (i+1),pos (i+2)]
  have lt (i : Color) : p i<1 := lt_of_le_of_ne (by linarith only [s i,pos (i+1),pos (i+2)]) (fun e => point ⟨i,e⟩)
  by_cases face : ∃ i, p i=0
  · obtain ⟨i,off⟩ := face
    have s' : p (i+1)+p (i+2)=1 := by linarith only [s i,off]
    have z' : z (i+1)+z (i+2)=1 := by linarith only [t i,zero i off]
    have lo : 0<p (i+1) ∧ 0<p (i+2) := ⟨by linarith only [s',lt (i+2)],by linarith only [s',lt (i+1)]⟩
    have alt : leads (p (i+1)) (z (i+1)) ∨ leads (p (i+2)) (z (i+2)) := by
      unfold leads
      by_cases a : 1/2<p (i+1)
      · exact Or.inl (Or.inl a)
      by_cases b : 1/2<p (i+2)
      · exact Or.inr (Or.inl b)
      have h1 : p (i+1)=1/2 := by linarith only [s',a,b]
      have h2 : p (i+2)=1/2 := by linarith only [s',a,b]
      by_cases odd : z (i+1)%2=1
      · exact Or.inl (Or.inr ⟨h1,odd⟩)
      · exact Or.inr (Or.inr ⟨h2,by omega⟩)
    have d := different i
    rcases alt with left|right
    · refine ⟨.side i true,fun k => ?_⟩
      rcases cycleCases i k with rfl|rfl|rfl <;> simp [grade,fits,d.1,d.2.1,d.2.2.symm,off,lo,lt,left]
    · refine ⟨.side i false,fun k => ?_⟩
      rcases cycleCases i k with rfl|rfl|rfl <;> simp [grade,fits,d.1,d.2.1,d.2.2,off,lo,lt,right]
  · have positive (i : Color) := lt_of_le_of_ne (pos i) (fun h => face ⟨i,h.symm⟩)
    refine ⟨.full,fun k => ?_⟩
    by_cases e : k=0 <;> simp [grade,e,fits,positive,lt]

def admissible (g h : Grade) :=
  (g=unit → h=absent) ∧ (h=unit → g=absent) ∧ ¬(g=heavy ∧ h=heavy)

theorem clash {a b s : ℚ} {x y t : ℤ} {g h : Grade}
    (u : fits a x g) (v : fits b y h) (row : a+b+s=1) (pos : 0≤s)
    (eq : x+y+t=1) (zero : s=0 → t=0) : admissible g h := by
  have opposite {p q : ℚ} {i j : ℤ} {G H : Grade} (fp : fits p i G) (fq : fits q j H)
      (le : p+q≤1) (one : G=unit) : H=absent := by
    subst G
    change p=1 at fp
    cases H <;> simp [fits] at fq ⊢ <;> linarith
  refine ⟨opposite u v (by linarith only [row,pos]),opposite v u (by linarith only [row,pos]),?_⟩
  rintro ⟨rfl,rfl⟩
  obtain ⟨_,_,l⟩ := u
  obtain ⟨_,_,r⟩ := v
  rcases l with l|⟨l,hx⟩ <;> rcases r with r|⟨r,hy⟩
  · linarith
  · linarith
  · linarith
  · have zs : s=0 := by linarith
    have zt := zero zs
    omega

theorem edge_box (g h : Grade) (ok : admissible g h) : Box 5 ((5,1)-weights g-weights h) := by
  revert ok; unfold admissible Box; cases g <;> cases h <;> decide

theorem preserves_unit {a : ℚ} {x : ℤ} {g : Grade} (ok : fits a x g) (h : a=1) : g=unit := by
  cases g <;> simp [fits,h] at ok ⊢

end D5.S3.Geometry.AngularReadouts.ColorFaceFifths
