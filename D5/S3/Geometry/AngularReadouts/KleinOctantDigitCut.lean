/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantDigitCut
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantDigitCut
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: For any physical bit cut, each free vertex whose three marked low positions are split contributes a factor of two to rational cut rank. Higher bit selections are arbitrary. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantParityChain
import Mathlib.LinearAlgebra.Matrix.Rank

namespace D5.S3.Geometry.AngularReadouts.KleinOctantDigitCut
set_option autoImplicit false

open KleinOctantThirdsLink KleinOctantFoldedChain KleinOctantEndpointLifts
open KleinOctantParityProfiles KleinOctantParityChain
variable {m : ℕ}
abbrev Boundary (m : ℕ) := Fin (m+1) → Fin 107 → Fin 2 → Bool
abbrev Higher (m : ℕ) := Fin (m+1) → Fin 107 → ℤ → ℤ
def digit (b : Bool) : ℤ := if b then 1 else 0
def portion (B : Boundary m) (H : Higher m) (i : Fin (m+1)) (j : Fin 107) (n : ℤ) :=
  4*H i j n+digit (B i j 0)*(n%4%2)+2*digit (B i j 1)*(n%4/2)
def mix (G : ℕ) (B : Boundary m) (H : Higher m) (x y : Label m) (i : Fin (m+1)) (j : Fin 107) :=
  portion B H i j (data G x i j)+data G y i j-portion B H i j (data G y i j)
def weight (B : Boundary m) (i : Fin (m+1)) (v : Fin 4) :=
  digit (B i (coord (site v) 0) 0)+digit (B i (coord (site v) 1) 0)+2*digit (B i (coord (site v) 1) 1)
def active (B : Boundary m) (p : Fin (m+1) × Fin 4) := 0<weight B p.1 p.2 ∧ weight B p.1 p.2<4

private theorem residue (G : ℕ) (B : Boundary m) (H : Higher m) (x : Label m)
    (i : Fin (m+1)) (v : Fin 4) :
    let part := fun c => portion B H i (coord (site v) c) (data G x i (coord (site v) c))
    (part 0+part 1+part 2)%4=(if x i v then weight B i v else 0)%4 := by
  dsimp only
  unfold portion data
  simp only [residues]
  cases h : x i v <;> simp [weight]
  omega

private theorem necessary {G : ℕ} (pos : 0<G) {u : Fin (m+1) → Array107 ℤ}
    (ok : projects (scaled G u)) (i : Fin (m+1)) (v : Vertex) :
    u i (coord v 0)+u i (coord v 1)+u i (coord v 2)=12*G := by
  obtain ⟨f,hf,eq⟩ := ok
  have z := congrArg Prod.fst ((hf.1 i).2.1 (vertexRow v))
  change (f i (rows (vertexRow v) 0)).1+(f i (rows (vertexRow v) 1)).1+
    (f i (rows (vertexRow v) 2)).1=1 at z
  simp only [eq,scaled,rows,vertexRow,Equiv.symm_apply_apply,Sum.elim_inl] at z
  change (u i (coord v 0):ℚ)/_+(u i (coord v 1):ℚ)/_+(u i (coord v 2):ℚ)/_=1 at z
  rw [←add_div,←add_div,div_eq_one_iff_eq (by positivity)] at z
  exact_mod_cast z

theorem agrees {G : ℕ} (pos : 0<G) (B : Boundary m) (H : Higher m) (x y : Label m)
    (ok : projects (scaled G (mix G B H x y))) (i : Fin (m+1)) (v : Fin 4)
    (seen : active B (i,v)) : x i v=y i v := by
  let part (s : Label m) (c : Color) := portion B H i (coord (site v) c) (data G s i (coord (site v) c))
  have a := necessary pos ok i (site v)
  have b := vertex_sum G y i (site v)
  have eq : part x 0+part x 1+part x 2=part y 0+part y 1+part y 2 := by
    dsimp only [part]; unfold mix at a; omega
  have hx := residue G B H x i v
  have hy := residue G B H y i v
  change (part x 0+part x 1+part x 2)%4=_ at hx
  change (part y 0+part y 1+part y 2)%4=_ at hy
  rw [eq,hy] at hx
  obtain ⟨lo,hi⟩ := seen
  change 0<weight B i v at lo
  change weight B i v<4 at hi
  cases ex : x i v <;> cases ey : y i v <;> first | rfl | (rw [ex,ey] at hx; simp only [Bool.false_eq_true,ite_false,ite_true] at hx; omega)

abbrev Address (m : ℕ) := Fin (m+1) × Fin 4
def encode {S : Finset (Address m)} (x : S → Bool) : Label m :=
  fun i v => if h : (i,v) ∈ S then x ⟨(i,v),h⟩ else false

theorem identity_minor {G : ℕ} (size : 2*(4:ℤ)^m<G) (B : Boundary m) (H : Higher m)
    (S : Finset (Address m)) (seen : ∀ p∈S, active B p) (x y : S → Bool) :
    projects (scaled G (mix G B H (encode x) (encode y))) ↔ x=y := by
  constructor
  · intro h
    have pos : 0<G := by
      have p : (0:ℤ)<4^m := by positivity
      omega
    funext p
    have eq := agrees pos B H (encode x) (encode y) h p.val.1 p.val.2 (seen _ p.property)
    simpa only [encode,Prod.mk.eta,dite_eq_left p.property] using eq
  · rintro rfl
    have eq : mix G B H (encode x) (encode x)=data G (encode x) := by funext i j; simp [mix]
    rw [eq]
    obtain ⟨f,hf,_,ha,_⟩ := realize size (encode x)
    exact ⟨f,hf,ha⟩

open scoped Classical in
theorem cut_rank {G w : ℕ} (size : 2*(4:ℤ)^m<G) (B : Boundary m) (H : Higher m)
    (S : Finset (Address m)) (seen : ∀ p∈S, active B p)
    (L : Label m → Fin w → ℚ) (R : Fin w → Label m → ℚ)
    (fac : ∀ x y, (if projects (scaled G (mix G B H x y)) then (1:ℚ) else 0)=
      ∑ s, L x s*R s y) : 2^S.card≤w := by
  let l : Matrix (S → Bool) (Fin w) ℚ := Matrix.of fun x s => L (encode x) s
  let r : Matrix (Fin w) (S → Bool) ℚ := Matrix.of fun s y => R s (encode y)
  have eq : (1 : Matrix (S → Bool) (S → Bool) ℚ)=l*r := by
    ext x y
    simpa only [identity_minor size B H S seen,Matrix.one_apply,Matrix.mul_apply,l,r,Matrix.of_apply]
      using fac (encode x) (encode y)
  have h := (Matrix.rank_mul_le_left l r).trans l.rank_le_card_width
  simpa only [←eq,Matrix.rank_one,Fintype.card_fun,Fintype.card_bool,Fintype.card_coe,Fintype.card_fin] using h


end D5.S3.Geometry.AngularReadouts.KleinOctantDigitCut
