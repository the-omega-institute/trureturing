import NativeHopfTrigram
namespace NativeHopfRadius
open NativeHopfTrigram NativeHopfGlobal NativeHopfSign NativeHopfRigidity NativeHopfStability
noncomputable section

def snap (x : ℝ) : ℝ := if x < -1/2 then -1 else if 1/2 < x then 1 else 0
def clean (d : Data) : Data :=
  (snap d.1,snap d.2.1,snap d.2.2.1,snap d.2.2.2.1,snap d.2.2.2.2)
def near (ε : ℝ) (d t : Data) :=
  |d.1-t.1| ≤ ε ∧ |d.2.1-t.2.1| ≤ ε ∧ |d.2.2.1-t.2.2.1| ≤ ε ∧
  |d.2.2.2.1-t.2.2.2.1| ≤ ε ∧ |d.2.2.2.2-t.2.2.2.2| ≤ ε
def ternary (x : ℝ) := x = -1 ∨ x = 0 ∨ x = 1

theorem restore (ε : ℝ) (he : ε < 1/2) (a : Tri) (d : Data)
    (h : near ε d (five (u a))) : read (clean d) = a := by
  have one (x t : ℝ) (e : |x-t| ≤ ε) (ht : ternary t) : snap x = t := by
    rw [abs_le] at e
    unfold snap
    rcases ht with rfl|rfl|rfl <;> split_ifs <;> linarith
  let t := five (u a)
  have s : ternary t.1 ∧ ternary t.2.1 ∧ ternary t.2.2.1 ∧
      ternary t.2.2.2.1 ∧ ternary t.2.2.2.2 := by
    rcases a with ⟨i,j,k⟩
    cases i <;> cases j <;> cases k <;>
      norm_num [t,ternary,u,sign,five,NativeHopfCofactor.cross,H,axis]
  obtain ⟨b,c,e,f,g⟩ := h
  obtain ⟨i,j,k,l,m⟩ := s
  unfold clean
  rw [one _ _ b i,one _ _ c j,one _ _ e k,one _ _ f l,one _ _ g m]
  exact (exactTri a).2

def works (ε : ℝ) := ∃ dec : Data → Data → Tri × Tri,
  ∀ a b d e, near ε d (five (u a)) → near ε e (five (u b)) → dec d e = (a,b)

theorem sharp (ε : ℝ) : works ε ↔ ε < 1/2 := by
  constructor
  · rintro ⟨dec,h⟩
    by_contra! he
    let d : Data := (1/2,1/2,1/2,1/2,1/2)
    have a : near ε d (five (u (true,true,true))) := by
      norm_num [near,d,five,u,sign,NativeHopfCofactor.cross,H,axis]; exact he
    have b : near ε d (five (u (true,true,false))) := by
      norm_num [near,d,five,u,sign,NativeHopfCofactor.cross,H,axis]; exact he
    have e := (h _ _ _ _ a a).symm.trans (h _ _ _ _ b a)
    simp at e
  · intro he
    exact ⟨fun d e => (read (clean d),read (clean e)),fun a b d e h k =>
      Prod.ext (restore ε he a d h) (restore ε he b e k)⟩

#print axioms sharp
end
end NativeHopfRadius
