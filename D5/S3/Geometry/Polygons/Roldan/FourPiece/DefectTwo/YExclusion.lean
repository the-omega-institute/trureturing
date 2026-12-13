/- GID: D5/S3/Geometry/Polygons/Roldan/FourPiece/DefectTwo/YExclusion
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: The Y-junction case of the three-piece complement of a cap. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapChambers

/-! The Y-junction case of the three-piece complement of a cap. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.FourPiece

open D5.S3.Geometry.Polygons.Roldan.Lattice
open D5.S3.Geometry.Polygons.Roldan.Interfaces (Axis latticePoint)
open D5.S3.Geometry.Polygons.Roldan.TwoChord
  (Symmetry image_eq_of_mem)
open Finset

open private dev_parity from D5.S3.Geometry.Polygons.Roldan.FourPiece.DefectTwo.CapArithmetic

private theorem rest_sum {n : ℤ} {p : Pieces4} {i : Fin 4} (hn : 0 ≤ n)
    (hp : Partitions n p) (σ : Equiv.Perm (Fin 3)) :
    area p i + area p (i.succAbove (σ 0)) +
      area p (i.succAbove (σ 1)) + area p (i.succAbove (σ 2)) = 6*n^2 := by
  have ha := hp.area_sum hn
  rw [Fin.sum_univ_succAbove _ i] at ha
  have hσ : ∑ j : Fin 3, area p (i.succAbove (σ j)) =
      ∑ j : Fin 3, area p (i.succAbove j) :=
    Equiv.sum_comp σ (area p ∘ i.succAbove)
  rw [← hσ, Fin.sum_univ_three] at ha
  linarith only [ha]

private theorem complement_region (p : Pieces4) (i : Fin 4) (j : Fin 3) :
    Interfaces.piece (complementPieces p i) j =
      piece p (i.succAbove j) := by
  fin_cases j <;> rfl

private theorem y_left_region {n k u v : ℤ} (hu : u ≤ n) (hq : u+v ≤ n) :
    (capComplement n k).region ∩ Axis.lower .x u ∩ Axis.lower .sum (u+v) =
      (yLeft n k u v).region := by
  have hu' : (u : ℝ) ≤ n := by exact_mod_cast hu
  have hq' : ((u+v : ℤ) : ℝ) ≤ n := by exact_mod_cast hq
  ext z
  simp only [capComplement, hex, Bounds.region, between, yLeft, Axis.lower, Axis.coord,
    Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg]
  constructor
  · rintro ⟨⟨⟨hx,hy,hs⟩,hx'⟩,hs'⟩
    exact ⟨⟨hx.1,hx'⟩,hy,hs.1,hs'⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨⟨hx.1,hx.2.trans hu'⟩,hy,hs.1,hs.2.trans hq'⟩,hx.2⟩,hs.2⟩

private theorem y_right_region {n k u v : ℤ} (hu : -n ≤ u) (hv : v ≤ k) :
    (capComplement n k).region ∩ Axis.upper .x u ∩ Axis.lower .y v =
      (yRight n u v).region := by
  have hu' : -(n : ℝ) ≤ u := by exact_mod_cast hu
  have hv' : (v : ℝ) ≤ k := by exact_mod_cast hv
  ext z
  simp only [capComplement, hex, Bounds.region, between, yRight, Axis.lower, Axis.upper,
    Axis.coord, Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_neg]
  constructor
  · rintro ⟨⟨⟨hx,hy,hs⟩,hx'⟩,hy'⟩
    exact ⟨⟨hx',hx.2⟩,⟨hy.1,hy'⟩,hs⟩
  · rintro ⟨hx,hy,hs⟩
    exact ⟨⟨⟨⟨hu'.trans hx.1,hx.2⟩,⟨hy.1,hy.2.trans hv'⟩,hs⟩,hx.1⟩,hy.2⟩

private theorem no_normal_y {n k u v : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 8 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (hd' : 3*n^2-8*n*k+2*k^2 = -3 ∨ 3*n^2-8*n*k+2*k^2 = -2 ∨
        3*n^2-8*n*k+2*k^2 = 3)
    (σ : Equiv.Perm (Fin 3))
    (hapex : latticePoint u v ∈ (capComplement n k).strict)
    (hL : piece p (i.succAbove (σ 1)) =
      (capComplement n k).region ∩ Axis.lower .x u ∩ Axis.lower .sum (u+v))
    (hR : piece p (i.succAbove (σ 2)) =
      (capComplement n k).region ∩ Axis.upper .x u ∩ Axis.lower .y v) : False := by
  have ht : -n ≤ u ∧ u ≤ n ∧ -n ≤ v ∧ v ≤ k ∧ -n ≤ u+v ∧ u+v ≤ n := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hapex
    have h₁' : -(n:ℝ) < (u:ℝ) := by simpa [capComplement,hex,latticePoint] using h₁
    have h₂' : (u:ℝ) < n := h₂
    have h₃' : -(n:ℝ) < (v:ℝ) := by simpa [capComplement,hex,latticePoint] using h₃
    have h₄' : (v:ℝ) < k := h₄
    have h₅' : -(n:ℝ) < ((u+v : ℤ) : ℝ) := by simpa [capComplement,hex,latticePoint] using h₅
    have h₆' : ((u+v : ℤ) : ℝ) < n := by simpa [capComplement,hex,latticePoint] using h₆
    exact ⟨(by exact_mod_cast h₁'.le),(by exact_mod_cast h₂'.le),
      (by exact_mod_cast h₃'.le),(by exact_mod_cast h₄'.le),
      (by exact_mod_cast h₅'.le),(by exact_mod_cast h₆'.le)⟩
  let d := 3*n^2-8*n*k+2*k^2
  let dev := fun j : Fin 4 => 2*area p j-3*n^2
  have hc := (area_of_region hcap).trans (top_cap_area hk.le hkn.le)
  have hdc : d = dev i := by dsimp [d,dev]; rw [hc]; ring
  have hbd (j : Fin 4) : -3 ≤ dev j ∧ dev j ≤ 3 := by
    have hw := abs_le.mp (hp.area_mean_bound j)
    rw [hd] at hw
    dsimp [dev]
    omega
  let j := i.succAbove (σ 1)
  let r := i.succAbove (σ 2)
  let o := i.succAbove (σ 0)
  have aL : area p j = (yLeft n k u v).area :=
    area_of_region (hL.trans (y_left_region ht.2.1 ht.2.2.2.2.2))
  have aR : area p r = (yRight n u v).area :=
    area_of_region (hR.trans (y_right_region ht.1 ht.2.2.2.1))
  have hLo := hbd j
  have hRo := hbd r
  have hdLo := hd'
  change d = -3 ∨ d = -2 ∨ d = 3 at hdLo
  have kh := near_cap_level hn hk.le hkn.le (by rcases hd' with hh | hh | hh <;> omega)
  have ha := near_balanced_y_apex hn kh ⟨ht.1,ht.2.1⟩ ht.2.2.1 ht.2.2.2.2.1
    (by simpa only [dev,aL] using hLo) (by simpa only [dev,aR] using hRo)
  have eqL := yLeft_area (n := n) (k := k) (u := u) (v := v)
    hk.le ha.1.le ht.2.2.1 (by omega) (by omega) (by omega)
  have eqR := yRight_area (n := n) (u := u) (v := v) ha.1.le ht.2.1 ht.2.2.1 (by omega)
  have hsum := rest_sum (i := i) (show 0 ≤ n by omega) hp σ
  change area p i + area p o + area p j + area p r = 6*n^2 at hsum
  have ss : d+dev j+dev r+dev o = 0 := by rw [hdc]; dsimp [dev]; omega
  have par (t : Fin 4) : dev t % 2 = d % 2 := by
    rw [hdc]
    exact (dev_parity n _).trans (dev_parity n _).symm
  have close (t : Fin 4) : dev t ≤ d+4 ∧ d ≤ dev t+4 := by
    have h₁ := area_le_area_add_defect p t i
    have h₂ := area_le_area_add_defect p i t
    rw [hdc]
    dsimp [dev]
    omega
  exact no_near_balanced_y_areas (a := n-u) (b := n+v) (n := n) (k := k)
    hdLo (hbd j) (hbd r) (hbd o) ⟨par j,par r,par o⟩ ss
    ⟨(close j).1,(close j).2,(close r).1,(close r).2,(close o).1,(close o).2⟩
    rfl (by dsimp [dev]; rw [aL,eqL]; ring) (by dsimp [dev]; rw [aR,eqR]; ring)
    (by omega) (by omega)

/-- In either orientation, a genuine Y in a non-Pell cap complement is
impossible on sides at least eight. -/
theorem Partitions.pell_of_y_cap_complement {n k : ℤ} {p : Pieces4} {i : Fin 4}
    (hn : 8 ≤ n) (hk : 0 < k) (hkn : k < n)
    (hp : Partitions n p) (hd : defect p = 2)
    (hcap : piece p i = (top n (n-k)).region)
    (hy : ThreeBounds.YForm (capComplement n k) (complementPieces p i)) :
    ∃ m x : ℤ, 0 < m ∧ 0 < x ∧ n = 2*m ∧ x^2-10*m^2 = 1 := by
  rcases hp.cap_discrepancy_cases (by omega) hd hk hkn hcap with hh | hPell
  · obtain ⟨σ,u,v,b,hapex,hA,hB,hC⟩ := hy
    cases b
    all_goals simp only [complement_region, Bool.false_eq_true, ↓reduceIte] at hA hB hC
    · exact (no_normal_y hn hk hkn hp hd hcap hh σ hapex hB hC).elim
    · let g := Symmetry.mirror
      let q := D5.S3.Geometry.Polygons.Roldan.FourPiece.mapped g p
      let u' := -u-v
      have hMapped : g.plane '' (capComplement n k).region = (capComplement n k).region := by
        rw [capComplement_region hkn.le, Set.image_inter g.plane.injective,
          image_eq_of_mem _ (g.mem_hex n)]
        exact congrArg ((hex n).region ∩ ·)
          (image_eq_of_mem _ (g.mem_half .y k false))
      have capQ : piece q i = (top n (n-k)).region := by
        rw [show piece q i = g.plane '' piece p i from mapped_piece g p i, hcap,
          ← upper_cap_region (by omega), Set.image_inter g.plane.injective,
          image_eq_of_mem _ (g.mem_hex n)]
        exact congrArg ((hex n).region ∩ ·) (image_eq_of_mem _ (g.mem_half .y k true))
      have hapexQ : latticePoint u' v ∈ (capComplement n k).strict := by
        simp only [latticePoint, capComplement, Bounds.strict, hex, Set.mem_ofPred_eq,
          Int.cast_neg, Int.cast_sub, u'] at hapex ⊢
        obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hapex
        exact ⟨by linarith,by linarith,h₃,h₄,by linarith,by linarith⟩
      let τ : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans σ
      have e₁ : τ 1 = σ 1 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 2 1 = 1)
      have e₂ : τ 2 = σ 0 := congrArg σ (by decide : Equiv.swap (0 : Fin 3) 2 2 = 0)
      have BQ : piece q (i.succAbove (τ 1)) =
          (capComplement n k).region ∩ Axis.lower .x u' ∩ Axis.lower .sum (u'+v) := by
        rw [e₁, show piece q (i.succAbove (σ 1)) = g.plane '' piece p (i.succAbove (σ 1)) from
          mapped_piece g p _, show piece p (i.succAbove (σ 1)) =
            (capComplement n k).region ∩ Axis.upper .x u ∩ Axis.upper .sum (u+v) from hB,
          Set.image_inter g.plane.injective, Set.image_inter g.plane.injective,hMapped]
        rw [show u'+v = -u by dsimp [u']; ring, show u' = -(u+v) by dsimp [u']; ring]
        rw [show g.plane '' Axis.upper .x u = Axis.lower .sum (-u) from
            image_eq_of_mem _ (g.mem_half .x u true),
          show g.plane '' Axis.upper .sum (u+v) = Axis.lower .x (-(u+v)) from
            image_eq_of_mem _ (g.mem_half .sum (u+v) true)]
        rw [Set.inter_assoc, Set.inter_comm (Axis.lower .sum (-u)), ← Set.inter_assoc]
      have CQ : piece q (i.succAbove (τ 2)) =
          (capComplement n k).region ∩ Axis.upper .x u' ∩ Axis.lower .y v := by
        rw [e₂, show piece q (i.succAbove (σ 0)) = g.plane '' piece p (i.succAbove (σ 0)) from
          mapped_piece g p _, show piece p (i.succAbove (σ 0)) =
            (capComplement n k).region ∩ Axis.lower .y v ∩ Axis.lower .sum (u+v) from hA,
          Set.image_inter g.plane.injective, Set.image_inter g.plane.injective,hMapped]
        rw [show g.plane '' Axis.lower .y v = Axis.lower .y v from
            image_eq_of_mem _ (g.mem_half .y v false),
          show g.plane '' Axis.lower .sum (u+v) = Axis.upper .x (-(u+v)) from
            image_eq_of_mem _ (g.mem_half .sum (u+v) false)]
        rw [show u' = -(u+v) by dsimp [u']; ring, Set.inter_assoc,
          Set.inter_comm (Axis.lower .y v), ← Set.inter_assoc]
      exact (no_normal_y hn hk hkn (hp.mapped g) ((mapped_defect g p).trans hd)
        capQ hh τ hapexQ BQ CQ).elim
  · exact hPell

end D5.S3.Geometry.Polygons.Roldan.FourPiece
