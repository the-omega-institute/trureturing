/- GID: D5/S3/Quantum/Foundation/Tiling/FanKadirNonTile
   generality: I
   mirror-B: D5/B/S3/Quantum/Foundation/Tiling/FanKadirNonTile
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite no-tiling certificate for the Fan–Kadir group of order 512. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 500000
namespace D5.S3.Quantum.Foundation.Tiling.FanKadirNonTile
abbrev H := ZMod 4 × ZMod 4 × ZMod 4 × ZMod 4 × ZMod 2
def point (n : ℕ) : H :=
  ((n % 4 : ℕ), ((n / 4) % 4 : ℕ), ((n / 16) % 4 : ℕ), ((n / 64) % 4 : ℕ), ((n / 256) % 2 : ℕ))
def K (i : Fin 16) : H := point (![0,8,256,1,139,4,16,406,166,296,64,67,193,202,48,438] i)
def Covers (T : Set H) : Prop :=
  ∀ p : H, ∃ t : H, t ∈ T ∧ ∃ i : Fin 16, t + K i = p
def Unique (T : Set H) : Prop :=
  ∀ t u : H, t ∈ T → u ∈ T → ∀ i j : Fin 16, t + K i = u + K j → t = u
private theorem node22 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 359 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 403 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 72)
  have he : t = point 72 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 72 ∈ T := by rw [← show point 72 - K 0 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 64 ∈ T := by rw [← show point 72 - K 1 = point 64 by decide]; exact ht
    exact (by decide : point 64 ≠ point 0) (hu _ _ ht' h0 0 10 (by decide))
  · have ht' : point 328 ∈ T := by rw [← show point 72 - K 2 = point 328 by decide]; exact ht
    exact (by decide : point 328 ≠ point 359) (hu _ _ ht' h2 8 4 (by decide))
  · have ht' : point 75 ∈ T := by rw [← show point 72 - K 3 = point 75 by decide]; exact ht
    exact (by decide : point 75 ≠ point 0) (hu _ _ ht' h0 1 11 (by decide))
  · have ht' : point 193 ∈ T := by rw [← show point 72 - K 4 = point 193 by decide]; exact ht
    exact (by decide : point 193 ≠ point 0) (hu _ _ ht' h0 0 12 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 72 - K 5 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 134) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 120 ∈ T := by rw [← show point 72 - K 6 = point 120 by decide]; exact ht
    exact (by decide : point 120 ≠ point 403) (hu _ _ ht' h4 9 12 (by decide))
  · have ht' : point 502 ∈ T := by rw [← show point 72 - K 7 = point 502 by decide]; exact ht
    exact (by decide : point 502 ≠ point 403) (hu _ _ ht' h4 11 8 (by decide))
  · have ht' : point 230 ∈ T := by rw [← show point 72 - K 8 = point 230 by decide]; exact ht
    exact (by decide : point 230 ≠ point 403) (hu _ _ ht' h4 11 7 (by decide))
  · have ht' : point 352 ∈ T := by rw [← show point 72 - K 9 = point 352 by decide]; exact ht
    exact (by decide : point 352 ≠ point 481) (hu _ _ ht' h3 1 4 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 72 - K 10 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 9 ∈ T := by rw [← show point 72 - K 11 = point 9 by decide]; exact ht
    exact (by decide : point 9 ≠ point 0) (hu _ _ ht' h0 1 3 (by decide))
  · have ht' : point 139 ∈ T := by rw [← show point 72 - K 12 = point 139 by decide]; exact ht
    exact (by decide : point 139 ≠ point 0) (hu _ _ ht' h0 0 4 (by decide))
  · have ht' : point 130 ∈ T := by rw [← show point 72 - K 13 = point 130 by decide]; exact ht
    exact (by decide : point 130 ≠ point 134) (hu _ _ ht' h1 1 5 (by decide))
  · have ht' : point 88 ∈ T := by rw [← show point 72 - K 14 = point 88 by decide]; exact ht
    exact (by decide : point 88 ≠ point 359) (hu _ _ ht' h2 7 4 (by decide))
  · have ht' : point 470 ∈ T := by rw [← show point 72 - K 15 = point 470 by decide]; exact ht
    exact (by decide : point 470 ≠ point 403) (hu _ _ ht' h4 12 5 (by decide))
private theorem node21 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 359 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 163 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 37)
  have he : t = point 37 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 37 ∈ T := by rw [← show point 37 - K 0 = point 37 by decide]; exact ht
    exact (by decide : point 37 ≠ point 0) (hu _ _ ht' h0 8 4 (by decide))
  · have ht' : point 45 ∈ T := by rw [← show point 37 - K 1 = point 45 by decide]; exact ht
    exact (by decide : point 45 ≠ point 359) (hu _ _ ht' h2 2 13 (by decide))
  · have ht' : point 293 ∈ T := by rw [← show point 37 - K 2 = point 293 by decide]; exact ht
    exact (by decide : point 293 ≠ point 359) (hu _ _ ht' h2 1 13 (by decide))
  · have ht' : point 36 ∈ T := by rw [← show point 37 - K 3 = point 36 by decide]; exact ht
    exact (by decide : point 36 ≠ point 359) (hu _ _ ht' h2 2 12 (by decide))
  · have ht' : point 174 ∈ T := by rw [← show point 37 - K 4 = point 174 by decide]; exact ht
    exact (by decide : point 174 ≠ point 0) (hu _ _ ht' h0 1 8 (by decide))
  · have ht' : point 33 ∈ T := by rw [← show point 37 - K 5 = point 33 by decide]; exact ht
    exact (by decide : point 33 ≠ point 481) (hu _ _ ht' h3 2 10 (by decide))
  · have ht' : point 21 ∈ T := by rw [← show point 37 - K 6 = point 21 by decide]; exact ht
    exact (by decide : point 21 ≠ point 163) (hu _ _ ht' h4 2 15 (by decide))
  · have ht' : point 403 ∈ T := by rw [← show point 37 - K 7 = point 403 by decide]; exact ht
    exact (by decide : point 403 ≠ point 163) (hu _ _ ht' h4 2 14 (by decide))
  · have ht' : point 131 ∈ T := by rw [← show point 37 - K 8 = point 131 by decide]; exact ht
    exact (by decide : point 131 ≠ point 0) (hu _ _ ht' h0 1 4 (by decide))
  · have ht' : point 269 ∈ T := by rw [← show point 37 - K 9 = point 269 by decide]; exact ht
    exact (by decide : point 269 ≠ point 134) (hu _ _ ht' h1 2 4 (by decide))
  · have ht' : point 229 ∈ T := by rw [← show point 37 - K 10 = point 229 by decide]; exact ht
    exact (by decide : point 229 ≠ point 481) (hu _ _ ht' h3 2 5 (by decide))
  · have ht' : point 230 ∈ T := by rw [← show point 37 - K 11 = point 230 by decide]; exact ht
    exact (by decide : point 230 ≠ point 163) (hu _ _ ht' h4 12 5 (by decide))
  · have ht' : point 100 ∈ T := by rw [← show point 37 - K 12 = point 100 by decide]; exact ht
    exact (by decide : point 100 ≠ point 359) (hu _ _ ht' h2 2 3 (by decide))
  · have ht' : point 111 ∈ T := by rw [← show point 37 - K 13 = point 111 by decide]; exact ht
    exact (by decide : point 111 ≠ point 359) (hu _ _ ht' h2 1 2 (by decide))
  · have ht' : point 53 ∈ T := by rw [← show point 37 - K 14 = point 53 by decide]; exact ht
    exact (by decide : point 53 ≠ point 163) (hu _ _ ht' h4 2 7 (by decide))
  · have ht' : point 435 ∈ T := by rw [← show point 37 - K 15 = point 435 by decide]; exact ht
    exact (by decide : point 435 ≠ point 163) (hu _ _ ht' h4 2 6 (by decide))
private theorem node20 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 359 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 435 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 72)
  have he : t = point 72 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 72 ∈ T := by rw [← show point 72 - K 0 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 64 ∈ T := by rw [← show point 72 - K 1 = point 64 by decide]; exact ht
    exact (by decide : point 64 ≠ point 0) (hu _ _ ht' h0 0 10 (by decide))
  · have ht' : point 328 ∈ T := by rw [← show point 72 - K 2 = point 328 by decide]; exact ht
    exact (by decide : point 328 ≠ point 359) (hu _ _ ht' h2 8 4 (by decide))
  · have ht' : point 75 ∈ T := by rw [← show point 72 - K 3 = point 75 by decide]; exact ht
    exact (by decide : point 75 ≠ point 0) (hu _ _ ht' h0 1 11 (by decide))
  · have ht' : point 193 ∈ T := by rw [← show point 72 - K 4 = point 193 by decide]; exact ht
    exact (by decide : point 193 ≠ point 0) (hu _ _ ht' h0 0 12 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 72 - K 5 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 134) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 120 ∈ T := by rw [← show point 72 - K 6 = point 120 by decide]; exact ht
    exact (by decide : point 120 ≠ point 359) (hu _ _ ht' h2 15 4 (by decide))
  · have ht' : point 502 ∈ T := by rw [← show point 72 - K 7 = point 502 by decide]; exact ht
    exact (by decide : point 502 ≠ point 435) (hu _ _ ht' h4 12 5 (by decide))
  · have ht' : point 230 ∈ T := by rw [← show point 72 - K 8 = point 230 by decide]; exact ht
    exact (by decide : point 230 ≠ point 435) (hu _ _ ht' h4 11 15 (by decide))
  · have ht' : point 352 ∈ T := by rw [← show point 72 - K 9 = point 352 by decide]; exact ht
    exact (by decide : point 352 ≠ point 481) (hu _ _ ht' h3 1 4 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 72 - K 10 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 9 ∈ T := by rw [← show point 72 - K 11 = point 9 by decide]; exact ht
    exact (by decide : point 9 ≠ point 0) (hu _ _ ht' h0 1 3 (by decide))
  · have ht' : point 139 ∈ T := by rw [← show point 72 - K 12 = point 139 by decide]; exact ht
    exact (by decide : point 139 ≠ point 0) (hu _ _ ht' h0 0 4 (by decide))
  · have ht' : point 130 ∈ T := by rw [← show point 72 - K 13 = point 130 by decide]; exact ht
    exact (by decide : point 130 ≠ point 134) (hu _ _ ht' h1 1 5 (by decide))
  · have ht' : point 88 ∈ T := by rw [← show point 72 - K 14 = point 88 by decide]; exact ht
    exact (by decide : point 88 ≠ point 359) (hu _ _ ht' h2 7 4 (by decide))
  · have ht' : point 470 ∈ T := by rw [← show point 72 - K 15 = point 470 by decide]; exact ht
    exact (by decide : point 470 ≠ point 435) (hu _ _ ht' h4 11 8 (by decide))
private theorem node19 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 359 ∈ T)
    (h3 : point 481 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 5)
  have he : t = point 5 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 5 ∈ T := by rw [← show point 5 - K 0 = point 5 by decide]; exact ht
    exact (by decide : point 5 ≠ point 134) (hu _ _ ht' h1 1 4 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 5 - K 1 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 134) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 261 ∈ T := by rw [← show point 5 - K 2 = point 261 by decide]; exact ht
    exact (by decide : point 261 ≠ point 481) (hu _ _ ht' h3 8 13 (by decide))
  · have ht' : point 4 ∈ T := by rw [← show point 5 - K 3 = point 4 by decide]; exact ht
    exact (by decide : point 4 ≠ point 0) (hu _ _ ht' h0 0 5 (by decide))
  · have ht' : point 142 ∈ T := by rw [← show point 5 - K 4 = point 142 by decide]; exact ht
    exact (by decide : point 142 ≠ point 134) (hu _ _ ht' h1 0 1 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 5 - K 5 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 53 ∈ T := by rw [← show point 5 - K 6 = point 53 by decide]; exact ht
    exact (by decide : point 53 ≠ point 481) (hu _ _ ht' h3 15 13 (by decide))
  · have ht' : point 435 ∈ T := by rw [← show point 5 - K 7 = point 435 by decide]; exact ht
    exact node20 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 163 ∈ T := by rw [← show point 5 - K 8 = point 163 by decide]; exact ht
    exact node21 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 301 ∈ T := by rw [← show point 5 - K 9 = point 301 by decide]; exact ht
    exact (by decide : point 301 ≠ point 359) (hu _ _ ht' h2 0 13 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 5 - K 10 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 134) (hu _ _ ht' h1 0 11 (by decide))
  · have ht' : point 198 ∈ T := by rw [← show point 5 - K 11 = point 198 by decide]; exact ht
    exact (by decide : point 198 ≠ point 134) (hu _ _ ht' h1 0 10 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 5 - K 12 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 134) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 79 ∈ T := by rw [← show point 5 - K 13 = point 79 by decide]; exact ht
    exact (by decide : point 79 ≠ point 359) (hu _ _ ht' h2 0 9 (by decide))
  · have ht' : point 21 ∈ T := by rw [← show point 5 - K 14 = point 21 by decide]; exact ht
    exact (by decide : point 21 ≠ point 481) (hu _ _ ht' h3 7 13 (by decide))
  · have ht' : point 403 ∈ T := by rw [← show point 5 - K 15 = point 403 by decide]; exact ht
    exact node22 T hc hu h0 h1 h2 h3 ht'
private theorem node18 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T)
    (h2 : point 359 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 201)
  have he : t = point 201 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 201 ∈ T := by rw [← show point 201 - K 0 = point 201 by decide]; exact ht
    exact (by decide : point 201 ≠ point 0) (hu _ _ ht' h0 1 12 (by decide))
  · have ht' : point 193 ∈ T := by rw [← show point 201 - K 1 = point 193 by decide]; exact ht
    exact (by decide : point 193 ≠ point 0) (hu _ _ ht' h0 0 12 (by decide))
  · have ht' : point 457 ∈ T := by rw [← show point 201 - K 2 = point 457 by decide]; exact ht
    exact (by decide : point 457 ≠ point 359) (hu _ _ ht' h2 0 8 (by decide))
  · have ht' : point 200 ∈ T := by rw [← show point 201 - K 3 = point 200 by decide]; exact ht
    exact (by decide : point 200 ≠ point 0) (hu _ _ ht' h0 4 11 (by decide))
  · have ht' : point 66 ∈ T := by rw [← show point 201 - K 4 = point 66 by decide]; exact ht
    exact (by decide : point 66 ≠ point 0) (hu _ _ ht' h0 3 11 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 201 - K 5 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 134) (hu _ _ ht' h1 0 11 (by decide))
  · have ht' : point 249 ∈ T := by rw [← show point 201 - K 6 = point 249 by decide]; exact ht
    exact (by decide : point 249 ≠ point 359) (hu _ _ ht' h2 0 7 (by decide))
  · have ht' : point 375 ∈ T := by rw [← show point 201 - K 7 = point 375 by decide]; exact ht
    exact (by decide : point 375 ≠ point 359) (hu _ _ ht' h2 0 6 (by decide))
  · have ht' : point 103 ∈ T := by rw [← show point 201 - K 8 = point 103 by decide]; exact ht
    exact (by decide : point 103 ≠ point 359) (hu _ _ ht' h2 0 2 (by decide))
  · have ht' : point 481 ∈ T := by rw [← show point 201 - K 9 = point 481 by decide]; exact ht
    exact node19 T hc hu h0 h1 h2 ht'
  · have ht' : point 137 ∈ T := by rw [← show point 201 - K 10 = point 137 by decide]; exact ht
    exact (by decide : point 137 ≠ point 134) (hu _ _ ht' h1 3 5 (by decide))
  · have ht' : point 138 ∈ T := by rw [← show point 201 - K 11 = point 138 by decide]; exact ht
    exact (by decide : point 138 ≠ point 134) (hu _ _ ht' h1 0 5 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 201 - K 12 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 3 ∈ T := by rw [← show point 201 - K 13 = point 3 by decide]; exact ht
    exact (by decide : point 3 ≠ point 0) (hu _ _ ht' h0 3 0 (by decide))
  · have ht' : point 217 ∈ T := by rw [← show point 201 - K 14 = point 217 by decide]; exact ht
    exact (by decide : point 217 ≠ point 359) (hu _ _ ht' h2 0 15 (by decide))
  · have ht' : point 343 ∈ T := by rw [← show point 201 - K 15 = point 343 by decide]; exact ht
    exact (by decide : point 343 ≠ point 359) (hu _ _ ht' h2 0 14 (by decide))
private theorem node17 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 485 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 21 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 61)
  have he : t = point 61 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 61 ∈ T := by rw [← show point 61 - K 0 = point 61 by decide]; exact ht
    exact (by decide : point 61 ≠ point 21) (hu _ _ ht' h4 2 9 (by decide))
  · have ht' : point 53 ∈ T := by rw [← show point 61 - K 1 = point 53 by decide]; exact ht
    exact (by decide : point 53 ≠ point 21) (hu _ _ ht' h4 6 14 (by decide))
  · have ht' : point 317 ∈ T := by rw [← show point 61 - K 2 = point 317 by decide]; exact ht
    exact (by decide : point 317 ≠ point 21) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 60 ∈ T := by rw [← show point 61 - K 3 = point 60 by decide]; exact ht
    exact (by decide : point 60 ≠ point 0) (hu _ _ ht' h0 5 14 (by decide))
  · have ht' : point 182 ∈ T := by rw [← show point 61 - K 4 = point 182 by decide]; exact ht
    exact (by decide : point 182 ≠ point 134) (hu _ _ ht' h1 0 14 (by decide))
  · have ht' : point 57 ∈ T := by rw [← show point 61 - K 5 = point 57 by decide]; exact ht
    exact (by decide : point 57 ≠ point 485) (hu _ _ ht' h2 15 13 (by decide))
  · have ht' : point 45 ∈ T := by rw [← show point 61 - K 6 = point 45 by decide]; exact ht
    exact (by decide : point 45 ≠ point 21) (hu _ _ ht' h4 1 6 (by decide))
  · have ht' : point 427 ∈ T := by rw [← show point 61 - K 7 = point 427 by decide]; exact ht
    exact (by decide : point 427 ≠ point 21) (hu _ _ ht' h4 0 7 (by decide))
  · have ht' : point 155 ∈ T := by rw [← show point 61 - K 8 = point 155 by decide]; exact ht
    exact (by decide : point 155 ≠ point 0) (hu _ _ ht' h0 14 4 (by decide))
  · have ht' : point 277 ∈ T := by rw [← show point 61 - K 9 = point 277 by decide]; exact ht
    exact (by decide : point 277 ≠ point 21) (hu _ _ ht' h4 0 2 (by decide))
  · have ht' : point 253 ∈ T := by rw [← show point 61 - K 10 = point 253 by decide]; exact ht
    exact (by decide : point 253 ≠ point 355) (hu _ _ ht' h3 1 7 (by decide))
  · have ht' : point 254 ∈ T := by rw [← show point 61 - K 11 = point 254 by decide]; exact ht
    exact (by decide : point 254 ≠ point 355) (hu _ _ ht' h3 15 3 (by decide))
  · have ht' : point 124 ∈ T := by rw [← show point 61 - K 12 = point 124 by decide]; exact ht
    exact (by decide : point 124 ≠ point 134) (hu _ _ ht' h1 6 13 (by decide))
  · have ht' : point 119 ∈ T := by rw [← show point 61 - K 13 = point 119 by decide]; exact ht
    exact (by decide : point 119 ≠ point 485) (hu _ _ ht' h2 5 7 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 61 - K 14 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 134) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 395 ∈ T := by rw [← show point 61 - K 15 = point 395 by decide]; exact ht
    exact (by decide : point 395 ≠ point 21) (hu _ _ ht' h4 0 15 (by decide))
private theorem node16 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 485 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 53 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 29)
  have he : t = point 29 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 29 ∈ T := by rw [← show point 29 - K 0 = point 29 by decide]; exact ht
    exact (by decide : point 29 ≠ point 53) (hu _ _ ht' h4 2 9 (by decide))
  · have ht' : point 21 ∈ T := by rw [← show point 29 - K 1 = point 21 by decide]; exact ht
    exact (by decide : point 21 ≠ point 53) (hu _ _ ht' h4 6 14 (by decide))
  · have ht' : point 285 ∈ T := by rw [← show point 29 - K 2 = point 285 by decide]; exact ht
    exact (by decide : point 285 ≠ point 53) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 28 ∈ T := by rw [← show point 29 - K 3 = point 28 by decide]; exact ht
    exact (by decide : point 28 ≠ point 0) (hu _ _ ht' h0 5 6 (by decide))
  · have ht' : point 150 ∈ T := by rw [← show point 29 - K 4 = point 150 by decide]; exact ht
    exact (by decide : point 150 ≠ point 134) (hu _ _ ht' h1 0 6 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 29 - K 5 = point 25 by decide]; exact ht
    exact (by decide : point 25 ≠ point 485) (hu _ _ ht' h2 7 13 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 29 - K 6 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 134) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 395 ∈ T := by rw [← show point 29 - K 7 = point 395 by decide]; exact ht
    exact (by decide : point 395 ≠ point 53) (hu _ _ ht' h4 0 7 (by decide))
  · have ht' : point 187 ∈ T := by rw [← show point 29 - K 8 = point 187 by decide]; exact ht
    exact (by decide : point 187 ≠ point 0) (hu _ _ ht' h0 6 4 (by decide))
  · have ht' : point 309 ∈ T := by rw [← show point 29 - K 9 = point 309 by decide]; exact ht
    exact (by decide : point 309 ≠ point 53) (hu _ _ ht' h4 0 2 (by decide))
  · have ht' : point 221 ∈ T := by rw [← show point 29 - K 10 = point 221 by decide]; exact ht
    exact (by decide : point 221 ≠ point 355) (hu _ _ ht' h3 1 15 (by decide))
  · have ht' : point 222 ∈ T := by rw [← show point 29 - K 11 = point 222 by decide]; exact ht
    exact (by decide : point 222 ≠ point 355) (hu _ _ ht' h3 7 3 (by decide))
  · have ht' : point 92 ∈ T := by rw [← show point 29 - K 12 = point 92 by decide]; exact ht
    exact (by decide : point 92 ≠ point 134) (hu _ _ ht' h1 14 13 (by decide))
  · have ht' : point 87 ∈ T := by rw [← show point 29 - K 13 = point 87 by decide]; exact ht
    exact (by decide : point 87 ≠ point 485) (hu _ _ ht' h2 5 15 (by decide))
  · have ht' : point 45 ∈ T := by rw [← show point 29 - K 14 = point 45 by decide]; exact ht
    exact (by decide : point 45 ≠ point 53) (hu _ _ ht' h4 1 14 (by decide))
  · have ht' : point 427 ∈ T := by rw [← show point 29 - K 15 = point 427 by decide]; exact ht
    exact (by decide : point 427 ≠ point 53) (hu _ _ ht' h4 0 15 (by decide))
private theorem node15 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 485 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 261 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 29)
  have he : t = point 29 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 29 ∈ T := by rw [← show point 29 - K 0 = point 29 by decide]; exact ht
    exact (by decide : point 29 ≠ point 261) (hu _ _ ht' h4 6 9 (by decide))
  · have ht' : point 21 ∈ T := by rw [← show point 29 - K 1 = point 21 by decide]; exact ht
    exact (by decide : point 21 ≠ point 261) (hu _ _ ht' h4 2 6 (by decide))
  · have ht' : point 285 ∈ T := by rw [← show point 29 - K 2 = point 285 by decide]; exact ht
    exact (by decide : point 285 ≠ point 261) (hu _ _ ht' h4 1 6 (by decide))
  · have ht' : point 28 ∈ T := by rw [← show point 29 - K 3 = point 28 by decide]; exact ht
    exact (by decide : point 28 ≠ point 0) (hu _ _ ht' h0 5 6 (by decide))
  · have ht' : point 150 ∈ T := by rw [← show point 29 - K 4 = point 150 by decide]; exact ht
    exact (by decide : point 150 ≠ point 134) (hu _ _ ht' h1 0 6 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 29 - K 5 = point 25 by decide]; exact ht
    exact (by decide : point 25 ≠ point 485) (hu _ _ ht' h2 7 13 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 29 - K 6 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 134) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 395 ∈ T := by rw [← show point 29 - K 7 = point 395 by decide]; exact ht
    exact (by decide : point 395 ≠ point 0) (hu _ _ ht' h0 2 4 (by decide))
  · have ht' : point 187 ∈ T := by rw [← show point 29 - K 8 = point 187 by decide]; exact ht
    exact (by decide : point 187 ≠ point 261) (hu _ _ ht' h4 0 15 (by decide))
  · have ht' : point 309 ∈ T := by rw [← show point 29 - K 9 = point 309 by decide]; exact ht
    exact (by decide : point 309 ≠ point 261) (hu _ _ ht' h4 0 14 (by decide))
  · have ht' : point 221 ∈ T := by rw [← show point 29 - K 10 = point 221 by decide]; exact ht
    exact (by decide : point 221 ≠ point 355) (hu _ _ ht' h3 1 15 (by decide))
  · have ht' : point 222 ∈ T := by rw [← show point 29 - K 11 = point 222 by decide]; exact ht
    exact (by decide : point 222 ≠ point 355) (hu _ _ ht' h3 7 3 (by decide))
  · have ht' : point 92 ∈ T := by rw [← show point 29 - K 12 = point 92 by decide]; exact ht
    exact (by decide : point 92 ≠ point 134) (hu _ _ ht' h1 14 13 (by decide))
  · have ht' : point 87 ∈ T := by rw [← show point 29 - K 13 = point 87 by decide]; exact ht
    exact (by decide : point 87 ≠ point 485) (hu _ _ ht' h2 5 15 (by decide))
  · have ht' : point 45 ∈ T := by rw [← show point 29 - K 14 = point 45 by decide]; exact ht
    exact (by decide : point 45 ≠ point 261) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 427 ∈ T := by rw [← show point 29 - K 15 = point 427 by decide]; exact ht
    exact (by decide : point 427 ≠ point 261) (hu _ _ ht' h4 0 8 (by decide))
private theorem node14 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T) (h2 : point 485 ∈ T)
    (h3 : point 355 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 5)
  have he : t = point 5 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 5 ∈ T := by rw [← show point 5 - K 0 = point 5 by decide]; exact ht
    exact (by decide : point 5 ≠ point 134) (hu _ _ ht' h1 1 4 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 5 - K 1 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 134) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 261 ∈ T := by rw [← show point 5 - K 2 = point 261 by decide]; exact ht
    exact node15 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 4 ∈ T := by rw [← show point 5 - K 3 = point 4 by decide]; exact ht
    exact (by decide : point 4 ≠ point 0) (hu _ _ ht' h0 0 5 (by decide))
  · have ht' : point 142 ∈ T := by rw [← show point 5 - K 4 = point 142 by decide]; exact ht
    exact (by decide : point 142 ≠ point 134) (hu _ _ ht' h1 0 1 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 5 - K 5 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 53 ∈ T := by rw [← show point 5 - K 6 = point 53 by decide]; exact ht
    exact node16 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 435 ∈ T := by rw [← show point 5 - K 7 = point 435 by decide]; exact ht
    exact (by decide : point 435 ≠ point 355) (hu _ _ ht' h3 14 10 (by decide))
  · have ht' : point 163 ∈ T := by rw [← show point 5 - K 8 = point 163 by decide]; exact ht
    exact (by decide : point 163 ≠ point 355) (hu _ _ ht' h3 2 10 (by decide))
  · have ht' : point 301 ∈ T := by rw [← show point 5 - K 9 = point 301 by decide]; exact ht
    exact (by decide : point 301 ≠ point 485) (hu _ _ ht' h2 1 10 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 5 - K 10 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 134) (hu _ _ ht' h1 0 11 (by decide))
  · have ht' : point 198 ∈ T := by rw [← show point 5 - K 11 = point 198 by decide]; exact ht
    exact (by decide : point 198 ≠ point 134) (hu _ _ ht' h1 0 10 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 5 - K 12 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 134) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 79 ∈ T := by rw [← show point 5 - K 13 = point 79 by decide]; exact ht
    exact (by decide : point 79 ≠ point 134) (hu _ _ ht' h1 1 12 (by decide))
  · have ht' : point 21 ∈ T := by rw [← show point 5 - K 14 = point 21 by decide]; exact ht
    exact node17 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 403 ∈ T := by rw [← show point 5 - K 15 = point 403 by decide]; exact ht
    exact (by decide : point 403 ≠ point 355) (hu _ _ ht' h3 6 10 (by decide))
private theorem node13 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 134 ∈ T)
    (h2 : point 485 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 75)
  have he : t = point 75 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 75 ∈ T := by rw [← show point 75 - K 0 = point 75 by decide]; exact ht
    exact (by decide : point 75 ≠ point 0) (hu _ _ ht' h0 1 11 (by decide))
  · have ht' : point 67 ∈ T := by rw [← show point 75 - K 1 = point 67 by decide]; exact ht
    exact (by decide : point 67 ≠ point 0) (hu _ _ ht' h0 0 11 (by decide))
  · have ht' : point 331 ∈ T := by rw [← show point 75 - K 2 = point 331 by decide]; exact ht
    exact (by decide : point 331 ≠ point 485) (hu _ _ ht' h2 0 8 (by decide))
  · have ht' : point 74 ∈ T := by rw [← show point 75 - K 3 = point 74 by decide]; exact ht
    exact (by decide : point 74 ≠ point 0) (hu _ _ ht' h0 4 12 (by decide))
  · have ht' : point 192 ∈ T := by rw [← show point 75 - K 4 = point 192 by decide]; exact ht
    exact (by decide : point 192 ≠ point 0) (hu _ _ ht' h0 3 12 (by decide))
  · have ht' : point 71 ∈ T := by rw [← show point 75 - K 5 = point 71 by decide]; exact ht
    exact (by decide : point 71 ≠ point 134) (hu _ _ ht' h1 0 12 (by decide))
  · have ht' : point 123 ∈ T := by rw [← show point 75 - K 6 = point 123 by decide]; exact ht
    exact (by decide : point 123 ≠ point 485) (hu _ _ ht' h2 0 7 (by decide))
  · have ht' : point 501 ∈ T := by rw [← show point 75 - K 7 = point 501 by decide]; exact ht
    exact (by decide : point 501 ≠ point 485) (hu _ _ ht' h2 0 6 (by decide))
  · have ht' : point 229 ∈ T := by rw [← show point 75 - K 8 = point 229 by decide]; exact ht
    exact (by decide : point 229 ≠ point 485) (hu _ _ ht' h2 0 2 (by decide))
  · have ht' : point 355 ∈ T := by rw [← show point 75 - K 9 = point 355 by decide]; exact ht
    exact node14 T hc hu h0 h1 h2 ht'
  · have ht' : point 11 ∈ T := by rw [← show point 75 - K 10 = point 11 by decide]; exact ht
    exact (by decide : point 11 ≠ point 0) (hu _ _ ht' h0 3 1 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 75 - K 11 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 138 ∈ T := by rw [← show point 75 - K 12 = point 138 by decide]; exact ht
    exact (by decide : point 138 ≠ point 134) (hu _ _ ht' h1 0 5 (by decide))
  · have ht' : point 129 ∈ T := by rw [← show point 75 - K 13 = point 129 by decide]; exact ht
    exact (by decide : point 129 ≠ point 0) (hu _ _ ht' h0 4 1 (by decide))
  · have ht' : point 91 ∈ T := by rw [← show point 75 - K 14 = point 91 by decide]; exact ht
    exact (by decide : point 91 ≠ point 485) (hu _ _ ht' h2 0 15 (by decide))
  · have ht' : point 469 ∈ T := by rw [← show point 75 - K 15 = point 469 by decide]; exact ht
    exact (by decide : point 469 ≠ point 485) (hu _ _ ht' h2 0 14 (by decide))
private theorem node12 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T)
    (h1 : point 134 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 292)
  have he : t = point 292 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 292 ∈ T := by rw [← show point 292 - K 0 = point 292 by decide]; exact ht
    exact (by decide : point 292 ≠ point 0) (hu _ _ ht' h0 5 9 (by decide))
  · have ht' : point 300 ∈ T := by rw [← show point 292 - K 1 = point 300 by decide]; exact ht
    exact (by decide : point 300 ≠ point 0) (hu _ _ ht' h0 9 5 (by decide))
  · have ht' : point 36 ∈ T := by rw [← show point 292 - K 2 = point 36 by decide]; exact ht
    exact (by decide : point 36 ≠ point 134) (hu _ _ ht' h1 5 8 (by decide))
  · have ht' : point 295 ∈ T := by rw [← show point 292 - K 3 = point 295 by decide]; exact ht
    exact (by decide : point 295 ≠ point 134) (hu _ _ ht' h1 4 9 (by decide))
  · have ht' : point 429 ∈ T := by rw [← show point 292 - K 4 = point 429 by decide]; exact ht
    exact (by decide : point 429 ≠ point 134) (hu _ _ ht' h1 3 9 (by decide))
  · have ht' : point 288 ∈ T := by rw [← show point 292 - K 5 = point 288 by decide]; exact ht
    exact (by decide : point 288 ≠ point 0) (hu _ _ ht' h0 1 9 (by decide))
  · have ht' : point 276 ∈ T := by rw [← show point 292 - K 6 = point 276 by decide]; exact ht
    exact (by decide : point 276 ≠ point 134) (hu _ _ ht' h1 5 7 (by decide))
  · have ht' : point 146 ∈ T := by rw [← show point 292 - K 7 = point 146 by decide]; exact ht
    exact (by decide : point 146 ≠ point 134) (hu _ _ ht' h1 5 6 (by decide))
  · have ht' : point 386 ∈ T := by rw [← show point 292 - K 8 = point 386 by decide]; exact ht
    exact (by decide : point 386 ≠ point 134) (hu _ _ ht' h1 5 2 (by decide))
  · have ht' : point 12 ∈ T := by rw [← show point 292 - K 9 = point 12 by decide]; exact ht
    exact (by decide : point 12 ≠ point 0) (hu _ _ ht' h0 1 5 (by decide))
  · have ht' : point 484 ∈ T := by rw [← show point 292 - K 10 = point 484 by decide]; exact ht
    exact (by decide : point 484 ≠ point 134) (hu _ _ ht' h1 13 9 (by decide))
  · have ht' : point 485 ∈ T := by rw [← show point 292 - K 11 = point 485 by decide]; exact ht
    exact node13 T hc hu h0 h1 ht'
  · have ht' : point 359 ∈ T := by rw [← show point 292 - K 12 = point 359 by decide]; exact ht
    exact node18 T hc hu h0 h1 ht'
  · have ht' : point 366 ∈ T := by rw [← show point 292 - K 13 = point 366 by decide]; exact ht
    exact (by decide : point 366 ≠ point 134) (hu _ _ ht' h1 10 9 (by decide))
  · have ht' : point 308 ∈ T := by rw [← show point 292 - K 14 = point 308 by decide]; exact ht
    exact (by decide : point 308 ≠ point 134) (hu _ _ ht' h1 5 15 (by decide))
  · have ht' : point 178 ∈ T := by rw [← show point 292 - K 15 = point 178 by decide]; exact ht
    exact (by decide : point 178 ≠ point 134) (hu _ _ ht' h1 5 14 (by decide))
private theorem node11 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 367 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 407 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 76)
  have he : t = point 76 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 76 ∈ T := by rw [← show point 76 - K 0 = point 76 by decide]; exact ht
    exact (by decide : point 76 ≠ point 142) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 76 - K 1 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 142) (hu _ _ ht' h1 0 13 (by decide))
  · have ht' : point 332 ∈ T := by rw [← show point 76 - K 2 = point 332 by decide]; exact ht
    exact (by decide : point 332 ≠ point 481) (hu _ _ ht' h3 8 3 (by decide))
  · have ht' : point 79 ∈ T := by rw [← show point 76 - K 3 = point 79 by decide]; exact ht
    exact (by decide : point 79 ≠ point 142) (hu _ _ ht' h1 0 12 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 76 - K 4 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 142) (hu _ _ ht' h1 1 11 (by decide))
  · have ht' : point 72 ∈ T := by rw [← show point 76 - K 5 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 124 ∈ T := by rw [← show point 76 - K 6 = point 124 by decide]; exact ht
    exact (by decide : point 124 ≠ point 407) (hu _ _ ht' h4 9 12 (by decide))
  · have ht' : point 506 ∈ T := by rw [← show point 76 - K 7 = point 506 by decide]; exact ht
    exact (by decide : point 506 ≠ point 407) (hu _ _ ht' h4 11 8 (by decide))
  · have ht' : point 234 ∈ T := by rw [← show point 76 - K 8 = point 234 by decide]; exact ht
    exact (by decide : point 234 ≠ point 407) (hu _ _ ht' h4 11 7 (by decide))
  · have ht' : point 356 ∈ T := by rw [← show point 76 - K 9 = point 356 by decide]; exact ht
    exact (by decide : point 356 ≠ point 367) (hu _ _ ht' h2 1 3 (by decide))
  · have ht' : point 12 ∈ T := by rw [← show point 76 - K 10 = point 12 by decide]; exact ht
    exact (by decide : point 12 ≠ point 0) (hu _ _ ht' h0 1 5 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 76 - K 11 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 142) (hu _ _ ht' h1 1 4 (by decide))
  · have ht' : point 143 ∈ T := by rw [← show point 76 - K 12 = point 143 by decide]; exact ht
    exact (by decide : point 143 ≠ point 142) (hu _ _ ht' h1 0 3 (by decide))
  · have ht' : point 134 ∈ T := by rw [← show point 76 - K 13 = point 134 by decide]; exact ht
    exact (by decide : point 134 ≠ point 142) (hu _ _ ht' h1 0 1 (by decide))
  · have ht' : point 92 ∈ T := by rw [← show point 76 - K 14 = point 92 by decide]; exact ht
    exact (by decide : point 92 ≠ point 481) (hu _ _ ht' h3 7 3 (by decide))
  · have ht' : point 474 ∈ T := by rw [← show point 76 - K 15 = point 474 by decide]; exact ht
    exact (by decide : point 474 ≠ point 407) (hu _ _ ht' h4 12 5 (by decide))
private theorem node10 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 367 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 167 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 33)
  have he : t = point 33 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 33 ∈ T := by rw [← show point 33 - K 0 = point 33 by decide]; exact ht
    exact (by decide : point 33 ≠ point 481) (hu _ _ ht' h3 2 10 (by decide))
  · have ht' : point 41 ∈ T := by rw [← show point 33 - K 1 = point 41 by decide]; exact ht
    exact (by decide : point 41 ≠ point 142) (hu _ _ ht' h1 8 3 (by decide))
  · have ht' : point 289 ∈ T := by rw [← show point 33 - K 2 = point 289 by decide]; exact ht
    exact (by decide : point 289 ≠ point 481) (hu _ _ ht' h3 0 10 (by decide))
  · have ht' : point 32 ∈ T := by rw [← show point 33 - K 3 = point 32 by decide]; exact ht
    exact (by decide : point 32 ≠ point 142) (hu _ _ ht' h1 0 8 (by decide))
  · have ht' : point 170 ∈ T := by rw [← show point 33 - K 4 = point 170 by decide]; exact ht
    exact (by decide : point 170 ≠ point 167) (hu _ _ ht' h4 3 5 (by decide))
  · have ht' : point 45 ∈ T := by rw [← show point 33 - K 5 = point 45 by decide]; exact ht
    exact (by decide : point 45 ≠ point 167) (hu _ _ ht' h4 3 4 (by decide))
  · have ht' : point 17 ∈ T := by rw [← show point 33 - K 6 = point 17 by decide]; exact ht
    exact (by decide : point 17 ≠ point 167) (hu _ _ ht' h4 7 2 (by decide))
  · have ht' : point 415 ∈ T := by rw [← show point 33 - K 7 = point 415 by decide]; exact ht
    exact (by decide : point 415 ≠ point 367) (hu _ _ ht' h2 6 10 (by decide))
  · have ht' : point 143 ∈ T := by rw [← show point 33 - K 8 = point 143 by decide]; exact ht
    exact (by decide : point 143 ≠ point 142) (hu _ _ ht' h1 0 3 (by decide))
  · have ht' : point 265 ∈ T := by rw [← show point 33 - K 9 = point 265 by decide]; exact ht
    exact (by decide : point 265 ≠ point 167) (hu _ _ ht' h4 2 8 (by decide))
  · have ht' : point 225 ∈ T := by rw [← show point 33 - K 10 = point 225 by decide]; exact ht
    exact (by decide : point 225 ≠ point 481) (hu _ _ ht' h3 0 2 (by decide))
  · have ht' : point 226 ∈ T := by rw [← show point 33 - K 11 = point 226 by decide]; exact ht
    exact (by decide : point 226 ≠ point 481) (hu _ _ ht' h3 2 3 (by decide))
  · have ht' : point 96 ∈ T := by rw [← show point 33 - K 12 = point 96 by decide]; exact ht
    exact (by decide : point 96 ≠ point 167) (hu _ _ ht' h4 5 12 (by decide))
  · have ht' : point 107 ∈ T := by rw [← show point 33 - K 13 = point 107 by decide]; exact ht
    exact (by decide : point 107 ≠ point 367) (hu _ _ ht' h2 5 2 (by decide))
  · have ht' : point 49 ∈ T := by rw [← show point 33 - K 14 = point 49 by decide]; exact ht
    exact (by decide : point 49 ≠ point 0) (hu _ _ ht' h0 6 3 (by decide))
  · have ht' : point 447 ∈ T := by rw [← show point 33 - K 15 = point 447 by decide]; exact ht
    exact (by decide : point 447 ≠ point 167) (hu _ _ ht' h4 6 9 (by decide))
private theorem node9 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 367 ∈ T) (h3 : point 481 ∈ T)
    (h4 : point 439 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 76)
  have he : t = point 76 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 76 ∈ T := by rw [← show point 76 - K 0 = point 76 by decide]; exact ht
    exact (by decide : point 76 ≠ point 142) (hu _ _ ht' h1 1 13 (by decide))
  · have ht' : point 68 ∈ T := by rw [← show point 76 - K 1 = point 68 by decide]; exact ht
    exact (by decide : point 68 ≠ point 142) (hu _ _ ht' h1 0 13 (by decide))
  · have ht' : point 332 ∈ T := by rw [← show point 76 - K 2 = point 332 by decide]; exact ht
    exact (by decide : point 332 ≠ point 481) (hu _ _ ht' h3 8 3 (by decide))
  · have ht' : point 79 ∈ T := by rw [← show point 76 - K 3 = point 79 by decide]; exact ht
    exact (by decide : point 79 ≠ point 142) (hu _ _ ht' h1 0 12 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 76 - K 4 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 142) (hu _ _ ht' h1 1 11 (by decide))
  · have ht' : point 72 ∈ T := by rw [← show point 76 - K 5 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 124 ∈ T := by rw [← show point 76 - K 6 = point 124 by decide]; exact ht
    exact (by decide : point 124 ≠ point 481) (hu _ _ ht' h3 15 3 (by decide))
  · have ht' : point 506 ∈ T := by rw [← show point 76 - K 7 = point 506 by decide]; exact ht
    exact (by decide : point 506 ≠ point 439) (hu _ _ ht' h4 12 5 (by decide))
  · have ht' : point 234 ∈ T := by rw [← show point 76 - K 8 = point 234 by decide]; exact ht
    exact (by decide : point 234 ≠ point 439) (hu _ _ ht' h4 11 15 (by decide))
  · have ht' : point 356 ∈ T := by rw [← show point 76 - K 9 = point 356 by decide]; exact ht
    exact (by decide : point 356 ≠ point 367) (hu _ _ ht' h2 1 3 (by decide))
  · have ht' : point 12 ∈ T := by rw [← show point 76 - K 10 = point 12 by decide]; exact ht
    exact (by decide : point 12 ≠ point 0) (hu _ _ ht' h0 1 5 (by decide))
  · have ht' : point 13 ∈ T := by rw [← show point 76 - K 11 = point 13 by decide]; exact ht
    exact (by decide : point 13 ≠ point 142) (hu _ _ ht' h1 1 4 (by decide))
  · have ht' : point 143 ∈ T := by rw [← show point 76 - K 12 = point 143 by decide]; exact ht
    exact (by decide : point 143 ≠ point 142) (hu _ _ ht' h1 0 3 (by decide))
  · have ht' : point 134 ∈ T := by rw [← show point 76 - K 13 = point 134 by decide]; exact ht
    exact (by decide : point 134 ≠ point 142) (hu _ _ ht' h1 0 1 (by decide))
  · have ht' : point 92 ∈ T := by rw [← show point 76 - K 14 = point 92 by decide]; exact ht
    exact (by decide : point 92 ≠ point 481) (hu _ _ ht' h3 7 3 (by decide))
  · have ht' : point 474 ∈ T := by rw [← show point 76 - K 15 = point 474 by decide]; exact ht
    exact (by decide : point 474 ≠ point 439) (hu _ _ ht' h4 11 8 (by decide))
private theorem node8 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 367 ∈ T)
    (h3 : point 481 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 9)
  have he : t = point 9 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 9 ∈ T := by rw [← show point 9 - K 0 = point 9 by decide]; exact ht
    exact (by decide : point 9 ≠ point 0) (hu _ _ ht' h0 1 3 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 9 - K 1 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 265 ∈ T := by rw [← show point 9 - K 2 = point 265 by decide]; exact ht
    exact (by decide : point 265 ≠ point 367) (hu _ _ ht' h2 8 10 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 9 - K 3 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 130 ∈ T := by rw [← show point 9 - K 4 = point 130 by decide]; exact ht
    exact (by decide : point 130 ≠ point 142) (hu _ _ ht' h1 0 5 (by decide))
  · have ht' : point 5 ∈ T := by rw [← show point 9 - K 5 = point 5 by decide]; exact ht
    exact (by decide : point 5 ≠ point 142) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 57 ∈ T := by rw [← show point 9 - K 6 = point 57 by decide]; exact ht
    exact (by decide : point 57 ≠ point 367) (hu _ _ ht' h2 15 10 (by decide))
  · have ht' : point 439 ∈ T := by rw [← show point 9 - K 7 = point 439 by decide]; exact ht
    exact node9 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 167 ∈ T := by rw [← show point 9 - K 8 = point 167 by decide]; exact ht
    exact node10 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 289 ∈ T := by rw [← show point 9 - K 9 = point 289 by decide]; exact ht
    exact (by decide : point 289 ≠ point 481) (hu _ _ ht' h3 0 10 (by decide))
  · have ht' : point 201 ∈ T := by rw [← show point 9 - K 10 = point 201 by decide]; exact ht
    exact (by decide : point 201 ≠ point 481) (hu _ _ ht' h3 0 9 (by decide))
  · have ht' : point 202 ∈ T := by rw [← show point 9 - K 11 = point 202 by decide]; exact ht
    exact (by decide : point 202 ≠ point 0) (hu _ _ ht' h0 0 13 (by decide))
  · have ht' : point 72 ∈ T := by rw [← show point 9 - K 12 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 67 ∈ T := by rw [← show point 9 - K 13 = point 67 by decide]; exact ht
    exact (by decide : point 67 ≠ point 0) (hu _ _ ht' h0 0 11 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 9 - K 14 = point 25 by decide]; exact ht
    exact (by decide : point 25 ≠ point 367) (hu _ _ ht' h2 7 10 (by decide))
  · have ht' : point 407 ∈ T := by rw [← show point 9 - K 15 = point 407 by decide]; exact ht
    exact node11 T hc hu h0 h1 h2 h3 ht'
private theorem node7 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T)
    (h2 : point 367 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 201)
  have he : t = point 201 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 201 ∈ T := by rw [← show point 201 - K 0 = point 201 by decide]; exact ht
    exact (by decide : point 201 ≠ point 0) (hu _ _ ht' h0 1 12 (by decide))
  · have ht' : point 193 ∈ T := by rw [← show point 201 - K 1 = point 193 by decide]; exact ht
    exact (by decide : point 193 ≠ point 0) (hu _ _ ht' h0 0 12 (by decide))
  · have ht' : point 457 ∈ T := by rw [← show point 201 - K 2 = point 457 by decide]; exact ht
    exact (by decide : point 457 ≠ point 367) (hu _ _ ht' h2 1 8 (by decide))
  · have ht' : point 200 ∈ T := by rw [← show point 201 - K 3 = point 200 by decide]; exact ht
    exact (by decide : point 200 ≠ point 0) (hu _ _ ht' h0 4 11 (by decide))
  · have ht' : point 66 ∈ T := by rw [← show point 201 - K 4 = point 66 by decide]; exact ht
    exact (by decide : point 66 ≠ point 0) (hu _ _ ht' h0 3 11 (by decide))
  · have ht' : point 197 ∈ T := by rw [← show point 201 - K 5 = point 197 by decide]; exact ht
    exact (by decide : point 197 ≠ point 142) (hu _ _ ht' h1 1 11 (by decide))
  · have ht' : point 249 ∈ T := by rw [← show point 201 - K 6 = point 249 by decide]; exact ht
    exact (by decide : point 249 ≠ point 367) (hu _ _ ht' h2 1 7 (by decide))
  · have ht' : point 375 ∈ T := by rw [← show point 201 - K 7 = point 375 by decide]; exact ht
    exact (by decide : point 375 ≠ point 367) (hu _ _ ht' h2 1 6 (by decide))
  · have ht' : point 103 ∈ T := by rw [← show point 201 - K 8 = point 103 by decide]; exact ht
    exact (by decide : point 103 ≠ point 367) (hu _ _ ht' h2 1 2 (by decide))
  · have ht' : point 481 ∈ T := by rw [← show point 201 - K 9 = point 481 by decide]; exact ht
    exact node8 T hc hu h0 h1 h2 ht'
  · have ht' : point 137 ∈ T := by rw [← show point 201 - K 10 = point 137 by decide]; exact ht
    exact (by decide : point 137 ≠ point 0) (hu _ _ ht' h0 4 0 (by decide))
  · have ht' : point 138 ∈ T := by rw [← show point 201 - K 11 = point 138 by decide]; exact ht
    exact (by decide : point 138 ≠ point 142) (hu _ _ ht' h1 1 5 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 201 - K 12 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 3 ∈ T := by rw [← show point 201 - K 13 = point 3 by decide]; exact ht
    exact (by decide : point 3 ≠ point 0) (hu _ _ ht' h0 3 0 (by decide))
  · have ht' : point 217 ∈ T := by rw [← show point 201 - K 14 = point 217 by decide]; exact ht
    exact (by decide : point 217 ≠ point 367) (hu _ _ ht' h2 1 15 (by decide))
  · have ht' : point 343 ∈ T := by rw [← show point 201 - K 15 = point 343 by decide]; exact ht
    exact (by decide : point 343 ≠ point 367) (hu _ _ ht' h2 1 14 (by decide))
private theorem node6 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 493 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 25 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 49)
  have he : t = point 49 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 49 ∈ T := by rw [← show point 49 - K 0 = point 49 by decide]; exact ht
    exact (by decide : point 49 ≠ point 25) (hu _ _ ht' h4 2 9 (by decide))
  · have ht' : point 57 ∈ T := by rw [← show point 49 - K 1 = point 57 by decide]; exact ht
    exact (by decide : point 57 ≠ point 25) (hu _ _ ht' h4 6 14 (by decide))
  · have ht' : point 305 ∈ T := by rw [← show point 49 - K 2 = point 305 by decide]; exact ht
    exact (by decide : point 305 ≠ point 25) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 48 ∈ T := by rw [← show point 49 - K 3 = point 48 by decide]; exact ht
    exact (by decide : point 48 ≠ point 0) (hu _ _ ht' h0 0 14 (by decide))
  · have ht' : point 186 ∈ T := by rw [← show point 49 - K 4 = point 186 by decide]; exact ht
    exact (by decide : point 186 ≠ point 142) (hu _ _ ht' h1 5 14 (by decide))
  · have ht' : point 61 ∈ T := by rw [← show point 49 - K 5 = point 61 by decide]; exact ht
    exact (by decide : point 61 ≠ point 355) (hu _ _ ht' h3 15 10 (by decide))
  · have ht' : point 33 ∈ T := by rw [← show point 49 - K 6 = point 33 by decide]; exact ht
    exact (by decide : point 33 ≠ point 25) (hu _ _ ht' h4 1 6 (by decide))
  · have ht' : point 431 ∈ T := by rw [← show point 49 - K 7 = point 431 by decide]; exact ht
    exact (by decide : point 431 ≠ point 25) (hu _ _ ht' h4 0 7 (by decide))
  · have ht' : point 159 ∈ T := by rw [← show point 49 - K 8 = point 159 by decide]; exact ht
    exact (by decide : point 159 ≠ point 142) (hu _ _ ht' h1 14 3 (by decide))
  · have ht' : point 281 ∈ T := by rw [← show point 49 - K 9 = point 281 by decide]; exact ht
    exact (by decide : point 281 ≠ point 25) (hu _ _ ht' h4 0 2 (by decide))
  · have ht' : point 241 ∈ T := by rw [← show point 49 - K 10 = point 241 by decide]; exact ht
    exact (by decide : point 241 ≠ point 355) (hu _ _ ht' h3 5 7 (by decide))
  · have ht' : point 242 ∈ T := by rw [← show point 49 - K 11 = point 242 by decide]; exact ht
    exact (by decide : point 242 ≠ point 493) (hu _ _ ht' h2 15 4 (by decide))
  · have ht' : point 112 ∈ T := by rw [← show point 49 - K 12 = point 112 by decide]; exact ht
    exact (by decide : point 112 ≠ point 0) (hu _ _ ht' h0 6 10 (by decide))
  · have ht' : point 123 ∈ T := by rw [← show point 49 - K 13 = point 123 by decide]; exact ht
    exact (by decide : point 123 ≠ point 493) (hu _ _ ht' h2 1 7 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 49 - K 14 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 399 ∈ T := by rw [← show point 49 - K 15 = point 399 by decide]; exact ht
    exact (by decide : point 399 ≠ point 25) (hu _ _ ht' h4 0 15 (by decide))
private theorem node5 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 493 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 57 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 17)
  have he : t = point 17 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 17 ∈ T := by rw [← show point 17 - K 0 = point 17 by decide]; exact ht
    exact (by decide : point 17 ≠ point 57) (hu _ _ ht' h4 2 9 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 17 - K 1 = point 25 by decide]; exact ht
    exact (by decide : point 25 ≠ point 57) (hu _ _ ht' h4 6 14 (by decide))
  · have ht' : point 273 ∈ T := by rw [← show point 17 - K 2 = point 273 by decide]; exact ht
    exact (by decide : point 273 ≠ point 57) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 16 ∈ T := by rw [← show point 17 - K 3 = point 16 by decide]; exact ht
    exact (by decide : point 16 ≠ point 0) (hu _ _ ht' h0 0 6 (by decide))
  · have ht' : point 154 ∈ T := by rw [← show point 17 - K 4 = point 154 by decide]; exact ht
    exact (by decide : point 154 ≠ point 142) (hu _ _ ht' h1 5 6 (by decide))
  · have ht' : point 29 ∈ T := by rw [← show point 17 - K 5 = point 29 by decide]; exact ht
    exact (by decide : point 29 ≠ point 355) (hu _ _ ht' h3 7 10 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 17 - K 6 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 399 ∈ T := by rw [← show point 17 - K 7 = point 399 by decide]; exact ht
    exact (by decide : point 399 ≠ point 57) (hu _ _ ht' h4 0 7 (by decide))
  · have ht' : point 191 ∈ T := by rw [← show point 17 - K 8 = point 191 by decide]; exact ht
    exact (by decide : point 191 ≠ point 142) (hu _ _ ht' h1 6 3 (by decide))
  · have ht' : point 313 ∈ T := by rw [← show point 17 - K 9 = point 313 by decide]; exact ht
    exact (by decide : point 313 ≠ point 57) (hu _ _ ht' h4 0 2 (by decide))
  · have ht' : point 209 ∈ T := by rw [← show point 17 - K 10 = point 209 by decide]; exact ht
    exact (by decide : point 209 ≠ point 355) (hu _ _ ht' h3 5 15 (by decide))
  · have ht' : point 210 ∈ T := by rw [← show point 17 - K 11 = point 210 by decide]; exact ht
    exact (by decide : point 210 ≠ point 493) (hu _ _ ht' h2 7 4 (by decide))
  · have ht' : point 80 ∈ T := by rw [← show point 17 - K 12 = point 80 by decide]; exact ht
    exact (by decide : point 80 ≠ point 0) (hu _ _ ht' h0 14 10 (by decide))
  · have ht' : point 91 ∈ T := by rw [← show point 17 - K 13 = point 91 by decide]; exact ht
    exact (by decide : point 91 ≠ point 493) (hu _ _ ht' h2 1 15 (by decide))
  · have ht' : point 33 ∈ T := by rw [← show point 17 - K 14 = point 33 by decide]; exact ht
    exact (by decide : point 33 ≠ point 57) (hu _ _ ht' h4 1 14 (by decide))
  · have ht' : point 431 ∈ T := by rw [← show point 17 - K 15 = point 431 by decide]; exact ht
    exact (by decide : point 431 ≠ point 57) (hu _ _ ht' h4 0 15 (by decide))
private theorem node4 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 493 ∈ T) (h3 : point 355 ∈ T)
    (h4 : point 265 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 17)
  have he : t = point 17 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 17 ∈ T := by rw [← show point 17 - K 0 = point 17 by decide]; exact ht
    exact (by decide : point 17 ≠ point 265) (hu _ _ ht' h4 6 9 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 17 - K 1 = point 25 by decide]; exact ht
    exact (by decide : point 25 ≠ point 265) (hu _ _ ht' h4 2 6 (by decide))
  · have ht' : point 273 ∈ T := by rw [← show point 17 - K 2 = point 273 by decide]; exact ht
    exact (by decide : point 273 ≠ point 265) (hu _ _ ht' h4 1 6 (by decide))
  · have ht' : point 16 ∈ T := by rw [← show point 17 - K 3 = point 16 by decide]; exact ht
    exact (by decide : point 16 ≠ point 0) (hu _ _ ht' h0 0 6 (by decide))
  · have ht' : point 154 ∈ T := by rw [← show point 17 - K 4 = point 154 by decide]; exact ht
    exact (by decide : point 154 ≠ point 142) (hu _ _ ht' h1 5 6 (by decide))
  · have ht' : point 29 ∈ T := by rw [← show point 17 - K 5 = point 29 by decide]; exact ht
    exact (by decide : point 29 ≠ point 355) (hu _ _ ht' h3 7 10 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 17 - K 6 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 399 ∈ T := by rw [← show point 17 - K 7 = point 399 by decide]; exact ht
    exact (by decide : point 399 ≠ point 142) (hu _ _ ht' h1 2 3 (by decide))
  · have ht' : point 191 ∈ T := by rw [← show point 17 - K 8 = point 191 by decide]; exact ht
    exact (by decide : point 191 ≠ point 265) (hu _ _ ht' h4 0 15 (by decide))
  · have ht' : point 313 ∈ T := by rw [← show point 17 - K 9 = point 313 by decide]; exact ht
    exact (by decide : point 313 ≠ point 265) (hu _ _ ht' h4 0 14 (by decide))
  · have ht' : point 209 ∈ T := by rw [← show point 17 - K 10 = point 209 by decide]; exact ht
    exact (by decide : point 209 ≠ point 355) (hu _ _ ht' h3 5 15 (by decide))
  · have ht' : point 210 ∈ T := by rw [← show point 17 - K 11 = point 210 by decide]; exact ht
    exact (by decide : point 210 ≠ point 493) (hu _ _ ht' h2 7 4 (by decide))
  · have ht' : point 80 ∈ T := by rw [← show point 17 - K 12 = point 80 by decide]; exact ht
    exact (by decide : point 80 ≠ point 0) (hu _ _ ht' h0 14 10 (by decide))
  · have ht' : point 91 ∈ T := by rw [← show point 17 - K 13 = point 91 by decide]; exact ht
    exact (by decide : point 91 ≠ point 493) (hu _ _ ht' h2 1 15 (by decide))
  · have ht' : point 33 ∈ T := by rw [← show point 17 - K 14 = point 33 by decide]; exact ht
    exact (by decide : point 33 ≠ point 265) (hu _ _ ht' h4 0 9 (by decide))
  · have ht' : point 431 ∈ T := by rw [← show point 17 - K 15 = point 431 by decide]; exact ht
    exact (by decide : point 431 ≠ point 265) (hu _ _ ht' h4 0 8 (by decide))
private theorem node3 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T) (h2 : point 493 ∈ T)
    (h3 : point 355 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 9)
  have he : t = point 9 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 9 ∈ T := by rw [← show point 9 - K 0 = point 9 by decide]; exact ht
    exact (by decide : point 9 ≠ point 0) (hu _ _ ht' h0 1 3 (by decide))
  · have ht' : point 1 ∈ T := by rw [← show point 9 - K 1 = point 1 by decide]; exact ht
    exact (by decide : point 1 ≠ point 0) (hu _ _ ht' h0 0 3 (by decide))
  · have ht' : point 265 ∈ T := by rw [← show point 9 - K 2 = point 265 by decide]; exact ht
    exact node4 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 8 ∈ T := by rw [← show point 9 - K 3 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 130 ∈ T := by rw [← show point 9 - K 4 = point 130 by decide]; exact ht
    exact (by decide : point 130 ≠ point 142) (hu _ _ ht' h1 0 5 (by decide))
  · have ht' : point 5 ∈ T := by rw [← show point 9 - K 5 = point 5 by decide]; exact ht
    exact (by decide : point 5 ≠ point 142) (hu _ _ ht' h1 0 4 (by decide))
  · have ht' : point 57 ∈ T := by rw [← show point 9 - K 6 = point 57 by decide]; exact ht
    exact node5 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 439 ∈ T := by rw [← show point 9 - K 7 = point 439 by decide]; exact ht
    exact (by decide : point 439 ≠ point 493) (hu _ _ ht' h2 14 13 (by decide))
  · have ht' : point 167 ∈ T := by rw [← show point 9 - K 8 = point 167 by decide]; exact ht
    exact (by decide : point 167 ≠ point 493) (hu _ _ ht' h2 2 13 (by decide))
  · have ht' : point 289 ∈ T := by rw [← show point 9 - K 9 = point 289 by decide]; exact ht
    exact (by decide : point 289 ≠ point 355) (hu _ _ ht' h3 1 13 (by decide))
  · have ht' : point 201 ∈ T := by rw [← show point 9 - K 10 = point 201 by decide]; exact ht
    exact (by decide : point 201 ≠ point 0) (hu _ _ ht' h0 1 12 (by decide))
  · have ht' : point 202 ∈ T := by rw [← show point 9 - K 11 = point 202 by decide]; exact ht
    exact (by decide : point 202 ≠ point 0) (hu _ _ ht' h0 0 13 (by decide))
  · have ht' : point 72 ∈ T := by rw [← show point 9 - K 12 = point 72 by decide]; exact ht
    exact (by decide : point 72 ≠ point 0) (hu _ _ ht' h0 1 10 (by decide))
  · have ht' : point 67 ∈ T := by rw [← show point 9 - K 13 = point 67 by decide]; exact ht
    exact (by decide : point 67 ≠ point 0) (hu _ _ ht' h0 0 11 (by decide))
  · have ht' : point 25 ∈ T := by rw [← show point 9 - K 14 = point 25 by decide]; exact ht
    exact node6 T hc hu h0 h1 h2 h3 ht'
  · have ht' : point 407 ∈ T := by rw [← show point 9 - K 15 = point 407 by decide]; exact ht
    exact (by decide : point 407 ≠ point 493) (hu _ _ ht' h2 6 13 (by decide))
private theorem node2 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T) (h1 : point 142 ∈ T)
    (h2 : point 493 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 75)
  have he : t = point 75 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 75 ∈ T := by rw [← show point 75 - K 0 = point 75 by decide]; exact ht
    exact (by decide : point 75 ≠ point 0) (hu _ _ ht' h0 1 11 (by decide))
  · have ht' : point 67 ∈ T := by rw [← show point 75 - K 1 = point 67 by decide]; exact ht
    exact (by decide : point 67 ≠ point 0) (hu _ _ ht' h0 0 11 (by decide))
  · have ht' : point 331 ∈ T := by rw [← show point 75 - K 2 = point 331 by decide]; exact ht
    exact (by decide : point 331 ≠ point 493) (hu _ _ ht' h2 1 8 (by decide))
  · have ht' : point 74 ∈ T := by rw [← show point 75 - K 3 = point 74 by decide]; exact ht
    exact (by decide : point 74 ≠ point 0) (hu _ _ ht' h0 4 12 (by decide))
  · have ht' : point 192 ∈ T := by rw [← show point 75 - K 4 = point 192 by decide]; exact ht
    exact (by decide : point 192 ≠ point 0) (hu _ _ ht' h0 3 12 (by decide))
  · have ht' : point 71 ∈ T := by rw [← show point 75 - K 5 = point 71 by decide]; exact ht
    exact (by decide : point 71 ≠ point 142) (hu _ _ ht' h1 1 12 (by decide))
  · have ht' : point 123 ∈ T := by rw [← show point 75 - K 6 = point 123 by decide]; exact ht
    exact (by decide : point 123 ≠ point 493) (hu _ _ ht' h2 1 7 (by decide))
  · have ht' : point 501 ∈ T := by rw [← show point 75 - K 7 = point 501 by decide]; exact ht
    exact (by decide : point 501 ≠ point 493) (hu _ _ ht' h2 1 6 (by decide))
  · have ht' : point 229 ∈ T := by rw [← show point 75 - K 8 = point 229 by decide]; exact ht
    exact (by decide : point 229 ≠ point 493) (hu _ _ ht' h2 1 2 (by decide))
  · have ht' : point 355 ∈ T := by rw [← show point 75 - K 9 = point 355 by decide]; exact ht
    exact node3 T hc hu h0 h1 h2 ht'
  · have ht' : point 11 ∈ T := by rw [← show point 75 - K 10 = point 11 by decide]; exact ht
    exact (by decide : point 11 ≠ point 0) (hu _ _ ht' h0 3 1 (by decide))
  · have ht' : point 8 ∈ T := by rw [← show point 75 - K 11 = point 8 by decide]; exact ht
    exact (by decide : point 8 ≠ point 0) (hu _ _ ht' h0 0 1 (by decide))
  · have ht' : point 138 ∈ T := by rw [← show point 75 - K 12 = point 138 by decide]; exact ht
    exact (by decide : point 138 ≠ point 142) (hu _ _ ht' h1 1 5 (by decide))
  · have ht' : point 129 ∈ T := by rw [← show point 75 - K 13 = point 129 by decide]; exact ht
    exact (by decide : point 129 ≠ point 142) (hu _ _ ht' h1 3 5 (by decide))
  · have ht' : point 91 ∈ T := by rw [← show point 75 - K 14 = point 91 by decide]; exact ht
    exact (by decide : point 91 ≠ point 493) (hu _ _ ht' h2 1 15 (by decide))
  · have ht' : point 469 ∈ T := by rw [← show point 75 - K 15 = point 469 by decide]; exact ht
    exact (by decide : point 469 ≠ point 493) (hu _ _ ht' h2 1 14 (by decide))
private theorem node1 (T : Set H) (hc : Covers T) (hu : Unique T)(h0 : point 0 ∈ T)
    (h1 : point 142 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 300)
  have he : t = point 300 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 300 ∈ T := by rw [← show point 300 - K 0 = point 300 by decide]; exact ht
    exact (by decide : point 300 ≠ point 0) (hu _ _ ht' h0 9 5 (by decide))
  · have ht' : point 292 ∈ T := by rw [← show point 300 - K 1 = point 292 by decide]; exact ht
    exact (by decide : point 292 ≠ point 0) (hu _ _ ht' h0 5 9 (by decide))
  · have ht' : point 44 ∈ T := by rw [← show point 300 - K 2 = point 44 by decide]; exact ht
    exact (by decide : point 44 ≠ point 142) (hu _ _ ht' h1 5 8 (by decide))
  · have ht' : point 303 ∈ T := by rw [← show point 300 - K 3 = point 303 by decide]; exact ht
    exact (by decide : point 303 ≠ point 142) (hu _ _ ht' h1 4 9 (by decide))
  · have ht' : point 421 ∈ T := by rw [← show point 300 - K 4 = point 421 by decide]; exact ht
    exact (by decide : point 421 ≠ point 142) (hu _ _ ht' h1 3 9 (by decide))
  · have ht' : point 296 ∈ T := by rw [← show point 300 - K 5 = point 296 by decide]; exact ht
    exact (by decide : point 296 ≠ point 0) (hu _ _ ht' h0 0 9 (by decide))
  · have ht' : point 284 ∈ T := by rw [← show point 300 - K 6 = point 284 by decide]; exact ht
    exact (by decide : point 284 ≠ point 142) (hu _ _ ht' h1 5 7 (by decide))
  · have ht' : point 154 ∈ T := by rw [← show point 300 - K 7 = point 154 by decide]; exact ht
    exact (by decide : point 154 ≠ point 142) (hu _ _ ht' h1 5 6 (by decide))
  · have ht' : point 394 ∈ T := by rw [← show point 300 - K 8 = point 394 by decide]; exact ht
    exact (by decide : point 394 ≠ point 142) (hu _ _ ht' h1 5 2 (by decide))
  · have ht' : point 4 ∈ T := by rw [← show point 300 - K 9 = point 4 by decide]; exact ht
    exact (by decide : point 4 ≠ point 0) (hu _ _ ht' h0 0 5 (by decide))
  · have ht' : point 492 ∈ T := by rw [← show point 300 - K 10 = point 492 by decide]; exact ht
    exact (by decide : point 492 ≠ point 142) (hu _ _ ht' h1 13 9 (by decide))
  · have ht' : point 493 ∈ T := by rw [← show point 300 - K 11 = point 493 by decide]; exact ht
    exact node2 T hc hu h0 h1 ht'
  · have ht' : point 367 ∈ T := by rw [← show point 300 - K 12 = point 367 by decide]; exact ht
    exact node7 T hc hu h0 h1 ht'
  · have ht' : point 358 ∈ T := by rw [← show point 300 - K 13 = point 358 by decide]; exact ht
    exact (by decide : point 358 ≠ point 142) (hu _ _ ht' h1 10 9 (by decide))
  · have ht' : point 316 ∈ T := by rw [← show point 300 - K 14 = point 316 by decide]; exact ht
    exact (by decide : point 316 ≠ point 142) (hu _ _ ht' h1 5 15 (by decide))
  · have ht' : point 186 ∈ T := by rw [← show point 300 - K 15 = point 186 by decide]; exact ht
    exact (by decide : point 186 ≠ point 142) (hu _ _ ht' h1 5 14 (by decide))
private theorem node0 (T : Set H) (hc : Covers T) (hu : Unique T)
    (h0 : point 0 ∈ T)
    : False := by
  obtain ⟨t, ht, i, hi⟩ := hc (point 142)
  have he : t = point 142 - K i := eq_sub_of_add_eq hi
  subst t
  fin_cases i
  · have ht' : point 142 ∈ T := by rw [← show point 142 - K 0 = point 142 by decide]; exact ht
    exact node1 T hc hu h0 ht'
  · have ht' : point 134 ∈ T := by rw [← show point 142 - K 1 = point 134 by decide]; exact ht
    exact node12 T hc hu h0 ht'
  · have ht' : point 398 ∈ T := by rw [← show point 142 - K 2 = point 398 by decide]; exact ht
    exact (by decide : point 398 ≠ point 0) (hu _ _ ht' h0 7 6 (by decide))
  · have ht' : point 141 ∈ T := by rw [← show point 142 - K 3 = point 141 by decide]; exact ht
    exact (by decide : point 141 ≠ point 0) (hu _ _ ht' h0 4 5 (by decide))
  · have ht' : point 7 ∈ T := by rw [← show point 142 - K 4 = point 7 by decide]; exact ht
    exact (by decide : point 7 ≠ point 0) (hu _ _ ht' h0 3 5 (by decide))
  · have ht' : point 138 ∈ T := by rw [← show point 142 - K 5 = point 138 by decide]; exact ht
    exact (by decide : point 138 ≠ point 0) (hu _ _ ht' h0 3 4 (by decide))
  · have ht' : point 190 ∈ T := by rw [← show point 142 - K 6 = point 190 by decide]; exact ht
    exact (by decide : point 190 ≠ point 0) (hu _ _ ht' h0 7 2 (by decide))
  · have ht' : point 312 ∈ T := by rw [← show point 142 - K 7 = point 312 by decide]; exact ht
    exact (by decide : point 312 ≠ point 0) (hu _ _ ht' h0 9 6 (by decide))
  · have ht' : point 40 ∈ T := by rw [← show point 142 - K 8 = point 40 by decide]; exact ht
    exact (by decide : point 40 ≠ point 0) (hu _ _ ht' h0 2 9 (by decide))
  · have ht' : point 422 ∈ T := by rw [← show point 142 - K 9 = point 422 by decide]; exact ht
    exact (by decide : point 422 ≠ point 0) (hu _ _ ht' h0 2 8 (by decide))
  · have ht' : point 78 ∈ T := by rw [← show point 142 - K 10 = point 78 by decide]; exact ht
    exact (by decide : point 78 ≠ point 0) (hu _ _ ht' h0 13 5 (by decide))
  · have ht' : point 79 ∈ T := by rw [← show point 142 - K 11 = point 79 by decide]; exact ht
    exact (by decide : point 79 ≠ point 0) (hu _ _ ht' h0 5 11 (by decide))
  · have ht' : point 205 ∈ T := by rw [← show point 142 - K 12 = point 205 by decide]; exact ht
    exact (by decide : point 205 ≠ point 0) (hu _ _ ht' h0 5 12 (by decide))
  · have ht' : point 196 ∈ T := by rw [← show point 142 - K 13 = point 196 by decide]; exact ht
    exact (by decide : point 196 ≠ point 0) (hu _ _ ht' h0 10 5 (by decide))
  · have ht' : point 158 ∈ T := by rw [← show point 142 - K 14 = point 158 by decide]; exact ht
    exact (by decide : point 158 ≠ point 0) (hu _ _ ht' h0 8 14 (by decide))
  · have ht' : point 280 ∈ T := by rw [← show point 142 - K 15 = point 280 by decide]; exact ht
    exact (by decide : point 280 ≠ point 0) (hu _ _ ht' h0 6 9 (by decide))
theorem no_normalized_cover (T : Set H) (hc : Covers T) (hu : Unique T) (h0 : 0 ∈ T) : False := by
  exact node0 T hc hu (show point 0 ∈ T from h0)
theorem no_cover (T : Set H) (hc : Covers T) (hu : Unique T) : False := by
  obtain ⟨t0, ht0, _, _⟩ := hc 0
  let S : Set H := {t | t + t0 ∈ T}
  have hz : 0 ∈ S := by simpa [S] using ht0
  have hsc : Covers S := by
    intro p
    obtain ⟨t, ht, i, hi⟩ := hc (p + t0)
    refine ⟨t - t0, ?_, i, ?_⟩
    · change t - t0 + t0 ∈ T
      simpa using ht
    · calc
        t - t0 + K i = (t + K i) - t0 := by abel
        _ = p := by rw [hi, add_sub_cancel_right]
  have hsu : Unique S := by
    intro t u ht hu' i j hij
    change t + t0 ∈ T at ht
    change u + t0 ∈ T at hu'
    apply add_right_cancel (b := t0)
    apply hu _ _ ht hu' i j
    calc
      t + t0 + K i = (t + K i) + t0 := by abel
      _ = (u + K j) + t0 := by rw [hij]
      _ = u + t0 + K j := by abel
  exact no_normalized_cover S hsc hsu hz

end D5.S3.Quantum.Foundation.Tiling.FanKadirNonTile
