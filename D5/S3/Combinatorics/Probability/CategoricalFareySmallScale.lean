/- GID: D5/S3/Combinatorics/Probability/CategoricalFareySmallScale
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareySmallScale
   mirror-E: none(waiver:small-farey-scale-obstruction)
   anchors: []
   utility: none
   digest: Exact finite consecutive and general coprime residue gaps for determinant caps four through thirty-five. -/
import D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
import D5.S3.Combinatorics.Probability.CategoricalFareyFiniteScaleBridge
import Mathlib.Data.Nat.ModEq
set_option autoImplicit false
namespace D5.S3.Combinatorics.Probability.CategoricalFareySmallScale
open D5.S3.Combinatorics.Probability.CategoricalFareyTerminalConductor
open D5.S3.Combinatorics.Probability.CategoricalFareyFiniteScaleBridge

/-- A residue witness below the larger of the two coins is the least
possible nonnegative coefficient modulo the other coin. -/
theorem coprime_coin_residue_gap (q e k m : ℕ)
    (_hq : 0<q) (hco : q.Coprime e) (hk : k<q)
    (hmod : e*k%q=m%q) (hlt : m<e*k) :
    ¬∃ u v : ℕ,q*u+e*v=m := by
  rintro ⟨u,v,hm⟩
  have H : e*v≡e*k [MOD q] := by
    unfold Nat.ModEq
    rw [hmod,←hm,Nat.add_mod]
    simp [Nat.mul_mod]
  have H' := Nat.ModEq.cancel_left_of_coprime hco H
  have hv : v%q=k := by
    change v%q=k%q at H'
    simpa [Nat.mod_eq_of_lt hk] using H'
  have hkv : k≤v := hv ▸ Nat.mod_le v q
  have := Nat.mul_le_mul_left e hkv
  omega

/-- A block is either a consecutive-coin gap through an inclusive right
endpoint, or a singleton exact coprime residue gap. -/
abbrev SmallBlock := ℕ × ℕ × ℕ × ℕ
def smallCoverValid (B : ℕ) : ℕ→ℕ→List SmallBlock→Bool
  | l,T,[] => decide (T≤l)
  | l,T,(r,q,e,k)::xs =>
    decide (0<q ∧ q≤B ∧ 0<e ∧ e≤B ∧ q.Coprime e ∧
       (if e+1=q then k*q<l ∧ l≤r ∧ r<(k+1)*e
        else r=l ∧ k<q ∧ e*k%q=l%q ∧ l<e*k)) &&
      smallCoverValid B (r+1) T xs

theorem smallCover_sound (B : ℕ) (xs : List SmallBlock)
    (l T m : ℕ) (hc : smallCoverValid B l T xs=true) (hm : l≤m)
    (hf : FareyPairScale B m) : T≤m := by
  induction xs generalizing l with
  | nil =>
    simp [smallCoverValid] at hc
    omega
  | cons x xs ih =>
    rcases x with ⟨r,q,e,k⟩
    simp only [smallCoverValid,Bool.and_eq_true,decide_eq_true_eq] at hc
    rcases hc with ⟨⟨hq,hqB,he,heB,hco,H⟩,hrest⟩
    by_cases h : m≤r
    · by_cases hqe : e+1=q
      · simp [hqe] at H
        have heq : e=q-1 := by omega
        have H' : m<(k+1)*(q-1) := by rw [←heq]; omega
        exact False.elim ((consecutive_coin_gap q k m (by omega) (by omega) H')
          (by simpa [heq] using hf q e hq hqB he heB hco))
      · simp [hqe] at H
        have hml : m=l := by omega
        exact False.elim ((coprime_coin_residue_gap q e k m hq hco H.2.1
          (by simpa [hml] using H.2.2.1) (by simpa [hml] using H.2.2.2)) (hf q e hq hqB he heB hco))
    · exact ih (r+1) hrest (by omega)


def smallThreshold (B : ℕ) : ℕ := [2,2,12,12,15,31,40,49,60,71,84,97,112,127,144,161,180,199,220,241,264,287,312,337,364,391,438,449,515,515,581,581].getD (B-4) 0

def smallDenCap (B j : ℕ) : ℕ := if j=2 ∧ B=8 then 6 else if 3≤j ∧ B<30 then B/2 else B
set_option maxRecDepth 10000

private def small4 : List SmallBlock := [
  (1,4,3,0)
]
private theorem small4_checked : smallCoverValid 4 1 2 small4=true := by decide

private def small5 : List SmallBlock := [
  (1,5,4,0)
]
private theorem small5_checked : smallCoverValid 5 1 2 small5=true := by decide

private def small6lo : List SmallBlock := [
  (4,6,5,0), (5,4,3,1), (7,5,4,1), (9,6,5,1)
]
private theorem small6lo_checked : smallCoverValid 6 1 10 small6lo=true := by decide

private def small6hi : List SmallBlock := [
  (11,5,4,2)
]
private theorem small6hi_checked : smallCoverValid 6 11 12 small6hi=true := by decide

private def small7 : List SmallBlock := [
  (5,7,6,0), (7,5,4,1), (11,7,6,1)
]
private theorem small7_checked : smallCoverValid 7 1 12 small7=true := by decide

private def small8 : List SmallBlock := [
  (6,8,7,0), (9,6,5,1), (13,8,7,1), (14,6,5,2)
]
private theorem small8_checked : smallCoverValid 8 1 15 small8=true := by decide

private def small9 : List SmallBlock := [
  (7,9,8,0), (11,7,6,1), (15,9,8,1), (17,7,6,2), (20,8,7,2), (23,9,8,2),
  (24,9,7,6), (27,8,7,3), (30,9,8,3)
]
private theorem small9_checked : smallCoverValid 9 1 31 small9=true := by decide

private def small10 : List SmallBlock := [
  (8,10,9,0), (13,8,7,1), (17,10,9,1), (20,8,7,2), (26,10,9,2), (27,8,7,3),
  (31,9,8,3), (35,10,9,3), (36,10,7,8), (39,9,8,4)
]
private theorem small10_checked : smallCoverValid 10 1 40 small10=true := by decide

private def small11 : List SmallBlock := [
  (9,11,10,0), (15,9,8,1), (19,11,10,1), (23,9,8,2), (29,11,10,2), (31,9,8,3),
  (35,10,9,3), (39,11,10,3), (40,9,7,7), (44,10,9,4), (48,11,10,4)
]
private theorem small11_checked : smallCoverValid 11 1 49 small11=true := by decide

private def small12 : List SmallBlock := [
  (10,12,11,0), (17,10,9,1), (21,12,11,1), (26,10,9,2), (32,12,11,2), (35,10,9,3),
  (39,11,10,3), (43,12,11,3), (44,10,9,4), (49,11,10,4), (54,12,11,4), (55,9,8,6),
  (59,11,10,5)
]
private theorem small12_checked : smallCoverValid 12 1 60 small12=true := by decide

private def small13 : List SmallBlock := [
  (11,13,12,0), (19,11,10,1), (23,9,8,2), (29,11,10,2), (35,13,12,2), (39,11,10,3),
  (47,13,12,3), (49,11,10,4), (54,12,11,4), (59,13,12,4), (60,13,11,9), (65,12,11,5),
  (70,13,12,5)
]
private theorem small13_checked : smallCoverValid 13 1 71 small13=true := by decide

private def small14 : List SmallBlock := [
  (12,14,13,0), (21,12,11,1), (26,10,9,2), (35,13,12,2), (39,11,10,3), (47,13,12,3),
  (51,14,13,3), (54,12,11,4), (59,13,12,4), (64,14,13,4), (65,12,11,5), (71,13,12,5),
  (77,14,13,5), (79,11,10,7), (83,13,12,6)
]
private theorem small14_checked : smallCoverValid 14 1 84 small14=true := by decide

private def small15 : List SmallBlock := [
  (13,15,14,0), (23,13,12,1), (29,11,10,2), (38,14,13,2), (43,12,11,3), (51,14,13,3),
  (55,15,14,3), (59,11,10,5), (64,14,13,4), (69,15,14,4), (71,13,12,5), (77,14,13,5),
  (83,15,14,5), (84,15,11,9), (90,14,13,6), (96,15,14,6)
]
private theorem small15_checked : smallCoverValid 15 1 97 small15=true := by decide

private def small16 : List SmallBlock := [
  (14,16,15,0), (25,14,13,1), (32,12,11,2), (44,16,15,2), (51,14,13,3), (59,16,15,3),
  (64,14,13,4), (74,16,15,4), (77,14,13,5), (83,15,14,5), (89,16,15,5), (90,14,13,6),
  (97,15,14,6), (104,16,15,6), (107,13,12,8), (111,15,14,7)
]
private theorem small16_checked : smallCoverValid 16 1 112 small16=true := by decide

private def small17 : List SmallBlock := [
  (15,17,16,0), (27,15,14,1), (35,13,12,2), (47,17,16,2), (55,15,14,3), (63,17,16,3),
  (69,15,14,4), (79,17,16,4), (83,13,12,6), (89,16,15,5), (95,17,16,5), (97,15,14,6),
  (104,16,15,6), (111,17,16,6), (112,17,15,12), (119,16,15,7), (126,17,16,7)
]
private theorem small17_checked : smallCoverValid 17 1 127 small17=true := by decide

private def small18 : List SmallBlock := [
  (16,18,17,0), (29,16,15,1), (38,14,13,2), (50,18,17,2), (59,16,15,3), (67,18,17,3),
  (74,16,15,4), (84,18,17,4), (90,14,13,6), (101,18,17,5), (104,16,15,6), (111,17,16,6),
  (118,18,17,6), (119,13,12,9), (127,17,16,7), (135,18,17,7), (139,15,14,9), (143,17,16,8)
]
private theorem small18_checked : smallCoverValid 18 1 144 small18=true := by decide

private def small19 : List SmallBlock := [
  (17,19,18,0), (31,17,16,1), (41,15,14,2), (53,19,18,2), (63,17,16,3), (71,19,18,3),
  (79,17,16,4), (89,19,18,4), (95,17,16,5), (107,19,18,5), (111,15,14,7), (118,18,17,6),
  (125,19,18,6), (127,17,16,7), (135,18,17,7), (143,19,18,7), (144,19,14,13), (152,18,17,8),
  (160,19,18,8)
]
private theorem small19_checked : smallCoverValid 19 1 161 small19=true := by decide

private def small20 : List SmallBlock := [
  (18,20,19,0), (33,18,17,1), (44,16,15,2), (56,20,19,2), (67,18,17,3), (75,20,19,3),
  (84,18,17,4), (94,20,19,4), (101,18,17,5), (113,20,19,5), (119,16,15,7), (127,17,16,7),
  (135,18,17,7), (143,19,18,7), (151,20,19,7), (153,15,14,10), (161,19,18,8), (170,20,19,8),
  (175,17,16,10), (179,19,18,9)
]
private theorem small20_checked : smallCoverValid 20 1 180 small20=true := by decide

private def small21 : List SmallBlock := [
  (19,21,20,0), (35,19,18,1), (47,17,16,2), (59,21,20,2), (71,19,18,3), (79,17,16,4),
  (89,19,18,4), (99,21,20,4), (107,19,18,5), (119,21,20,5), (127,17,16,7), (139,21,20,6),
  (143,17,16,8), (151,20,19,7), (159,21,20,7), (161,19,18,8), (170,20,19,8), (179,21,20,8),
  (180,21,19,15), (189,20,19,9), (198,21,20,9)
]
private theorem small21_checked : smallCoverValid 21 1 199 small21=true := by decide

private def small22 : List SmallBlock := [
  (20,22,21,0), (37,20,19,1), (50,18,17,2), (62,22,21,2), (75,20,19,3), (84,18,17,4),
  (99,21,20,4), (107,19,18,5), (119,21,20,5), (127,17,16,7), (139,21,20,6), (146,22,21,6),
  (152,18,17,8), (161,19,18,8), (170,20,19,8), (179,21,20,8), (188,22,21,8), (191,17,16,11),
  (199,21,20,9), (209,22,21,9), (215,19,18,11), (219,21,20,10)
]
private theorem small22_checked : smallCoverValid 22 1 220 small22=true := by decide

private def small23 : List SmallBlock := [
  (21,23,22,0), (39,21,20,1), (53,19,18,2), (65,23,22,2), (79,21,20,3), (89,19,18,4),
  (104,22,21,4), (113,20,19,5), (125,22,21,5), (132,20,19,6), (146,22,21,6), (153,23,22,6),
  (161,19,18,8), (175,23,22,7), (179,19,18,9), (188,22,21,8), (197,23,22,8), (199,21,20,9),
  (209,22,21,9), (219,23,22,9), (220,18,17,12), (230,22,21,10), (240,23,22,10)
]
private theorem small23_checked : smallCoverValid 23 1 241 small23=true := by decide

private def small24 : List SmallBlock := [
  (22,24,23,0), (41,22,21,1), (56,20,19,2), (68,24,23,2), (83,22,21,3), (94,20,19,4),
  (109,23,22,4), (119,21,20,5), (131,23,22,5), (139,21,20,6), (153,23,22,6), (161,19,18,8),
  (175,23,22,7), (183,24,23,7), (189,20,19,9), (199,21,20,9), (209,22,21,9), (219,23,22,9),
  (229,24,23,9), (233,19,18,12), (241,23,22,10), (252,24,23,10), (259,21,20,12), (263,23,22,11)
]
private theorem small24_checked : smallCoverValid 24 1 264 small24=true := by decide

private def small25 : List SmallBlock := [
  (23,25,24,0), (43,23,22,1), (59,21,20,2), (71,19,18,3), (87,23,22,3), (99,21,20,4),
  (114,24,23,4), (125,19,18,6), (143,25,24,5), (153,23,22,6), (167,25,24,6), (175,23,22,7),
  (191,25,24,7), (199,21,20,9), (209,22,21,9), (219,23,22,9), (229,24,23,9), (239,25,24,9),
  (241,23,22,10), (252,24,23,10), (263,25,24,10), (265,20,19,13), (275,24,23,11), (286,25,24,11)
]
private theorem small25_checked : smallCoverValid 25 1 287 small25=true := by decide

private def small26 : List SmallBlock := [
  (24,26,25,0), (45,24,23,1), (62,22,21,2), (75,20,19,3), (95,25,24,3), (109,23,22,4),
  (124,26,25,4), (137,24,23,5), (149,26,25,5), (160,24,23,6), (174,26,25,6), (183,24,23,7),
  (199,26,25,7), (209,22,21,9), (224,26,25,8), (230,22,21,10), (241,23,22,10), (252,24,23,10),
  (263,25,24,10), (274,26,25,10), (279,21,20,13), (287,25,24,11), (299,26,25,11), (307,23,22,13),
  (311,25,24,12)
]
private theorem small26_checked : smallCoverValid 26 1 312 small26=true := by decide

private def small27 : List SmallBlock := [
  (25,27,26,0), (47,25,24,1), (65,23,22,2), (79,21,20,3), (99,26,25,3), (114,24,23,4),
  (129,27,26,4), (143,25,24,5), (155,27,26,5), (167,22,21,7), (181,27,26,6), (191,25,24,7),
  (207,27,26,7), (219,23,22,9), (233,27,26,8), (241,23,22,10), (252,24,23,10), (263,25,24,10),
  (274,26,25,10), (285,27,26,10), (287,19,18,15), (299,26,25,11), (311,27,26,11), (314,22,21,14),
  (324,26,25,12), (336,27,26,12)
]
private theorem small27_checked : smallCoverValid 27 1 337 small27=true := by decide

private def small28 : List SmallBlock := [
  (26,28,27,0), (49,26,25,1), (68,24,23,2), (83,22,21,3), (103,27,26,3), (119,25,24,4),
  (134,28,27,4), (149,26,25,5), (161,28,27,5), (175,23,22,7), (191,25,24,7), (207,27,26,7),
  (219,23,22,9), (233,27,26,8), (242,28,27,8), (252,24,23,10), (269,28,27,9), (275,24,23,11),
  (287,25,24,11), (299,26,25,11), (311,27,26,11), (323,28,27,11), (329,23,22,14), (337,27,26,12),
  (350,28,27,12), (359,25,24,14), (363,27,26,13)
]
private theorem small28_checked : smallCoverValid 28 1 364 small28=true := by decide

private def small29 : List SmallBlock := [
  (27,29,28,0), (51,27,26,1), (71,25,24,2), (87,23,22,3), (111,29,28,3), (129,27,26,4),
  (143,25,24,5), (161,28,27,5), (175,23,22,7), (195,29,28,6), (207,27,26,7), (223,29,28,7),
  (233,27,26,8), (251,29,28,8), (263,25,24,10), (279,29,28,9), (287,25,24,11), (299,26,25,11),
  (311,27,26,11), (323,28,27,11), (335,29,28,11), (337,27,26,12), (350,28,27,12), (363,29,28,12),
  (367,24,23,15), (377,28,27,13), (390,29,28,13)
]
private theorem small29_checked : smallCoverValid 29 1 391 small29=true := by decide

private def small30 : List SmallBlock := [
  (28,30,29,0), (53,28,27,1), (74,26,25,2), (91,24,23,3), (115,30,29,3), (134,28,27,4),
  (149,26,25,5), (167,29,28,5), (181,27,26,6), (202,30,29,6), (215,25,24,8), (231,30,29,7),
  (242,28,27,8), (260,30,29,8), (274,26,25,10), (289,30,29,9), (299,26,25,11), (311,27,26,11),
  (323,28,27,11), (335,29,28,11), (347,30,29,11), (351,23,22,15), (363,27,26,13), (376,30,29,12),
  (383,25,24,15), (391,29,28,13), (405,30,29,13), (415,27,26,15), (419,29,28,14), (424,26,25,16),
  (434,30,29,14), (437,27,26,16)
]
private theorem small30_checked : smallCoverValid 30 1 438 small30=true := by decide

private def small31 : List SmallBlock := [
  (29,31,30,0), (55,29,28,1), (77,27,26,2), (95,25,24,3), (119,31,30,3), (139,29,28,4),
  (155,27,26,5), (179,31,30,5), (195,29,28,6), (209,31,30,6), (224,26,25,8), (242,28,27,8),
  (260,30,29,8), (274,26,25,10), (289,30,29,9), (299,26,25,11), (311,27,26,11), (329,31,30,10),
  (337,27,26,12), (350,28,27,12), (363,29,28,12), (376,30,29,12), (389,31,30,12), (391,29,28,13),
  (405,30,29,13), (419,31,30,13), (424,26,25,16), (434,30,29,14), (448,31,30,14)
]
private theorem small31_checked : smallCoverValid 31 1 449 small31=true := by decide

private def small32 : List SmallBlock := [
  (30,32,31,0), (57,30,29,1), (80,28,27,2), (99,26,25,3), (123,32,31,3), (144,30,29,4),
  (161,28,27,5), (185,32,31,5), (202,30,29,6), (216,32,31,6), (233,27,26,8), (251,29,28,8),
  (269,31,30,8), (279,29,28,9), (299,31,30,9), (311,27,26,11), (329,31,30,10), (340,32,31,10),
  (350,28,27,12), (363,29,28,12), (376,30,29,12), (389,31,30,12), (402,32,31,12), (407,25,24,16),
  (419,29,28,14), (433,32,31,13), (441,27,26,16), (449,31,30,14), (464,32,31,14), (475,29,28,16),
  (479,25,24,19), (485,28,27,17), (495,32,31,15), (503,29,28,17), (509,31,30,16), (512,28,27,18),
  (514,32,31,16)
]
private theorem small32_checked : smallCoverValid 32 1 515 small32=true := by decide

private def small33 : List SmallBlock := [
  (31,33,32,0), (59,31,30,1), (83,29,28,2), (103,27,26,3), (127,33,32,3), (149,31,30,4),
  (167,29,28,5), (191,33,32,5), (209,31,30,6), (224,26,25,8), (247,32,31,7), (260,30,29,8),
  (278,32,31,8), (289,30,29,9), (309,32,31,9), (323,28,27,11), (340,32,31,10), (351,33,32,10),
  (363,27,26,13), (383,33,32,11), (391,29,28,13), (405,30,29,13), (419,31,30,13), (433,32,31,13),
  (447,33,32,13), (449,26,25,17), (464,32,31,14), (479,33,32,14), (485,28,27,17), (495,32,31,15),
  (511,33,32,15), (514,30,29,17)
]
private theorem small33_checked : smallCoverValid 33 1 515 small33=true := by decide

private def small34 : List SmallBlock := [
  (32,34,33,0), (61,32,31,1), (86,30,29,2), (107,28,27,3), (131,34,33,3), (154,32,31,4),
  (173,30,29,5), (197,34,33,5), (216,32,31,6), (233,27,26,8), (255,33,32,7), (269,28,27,9),
  (287,33,32,8), (299,26,25,11), (319,33,32,9), (335,29,28,11), (351,33,32,10), (363,27,26,13),
  (383,33,32,11), (395,34,33,11), (405,30,29,13), (419,31,30,13), (433,32,31,13), (447,33,32,13),
  (461,34,33,13), (467,27,26,17), (479,31,30,15), (494,34,33,14), (503,29,28,17), (511,33,32,15),
  (527,34,33,15), (539,31,30,17), (543,33,32,16), (550,30,29,18), (560,34,33,16), (569,31,30,18),
  (575,33,32,17), (579,30,29,19), (580,34,33,17)
]
private theorem small34_checked : smallCoverValid 34 1 581 small34=true := by decide

private def small35 : List SmallBlock := [
  (33,35,34,0), (63,33,32,1), (89,31,30,2), (111,29,28,3), (135,35,34,3), (159,33,32,4),
  (179,31,30,5), (203,35,34,5), (223,29,28,7), (239,31,30,7), (263,34,33,7), (279,29,28,9),
  (299,31,30,9), (319,33,32,9), (339,35,34,9), (351,33,32,10), (373,35,34,10), (389,31,30,12),
  (407,35,34,11), (419,29,28,14), (433,32,31,13), (447,33,32,13), (461,34,33,13), (475,35,34,13),
  (479,25,24,19), (494,34,33,14), (509,35,34,14), (512,28,27,18), (527,34,33,15), (543,35,34,15),
  (550,30,29,18), (560,34,33,16), (577,35,34,16), (580,32,31,18)
]
private theorem small35_checked : smallCoverValid 35 1 581 small35=true := by decide

/-- Exact bounded lower scale result for the small determinant bridge.
The only accepted scale below a group threshold is the separately
handled determinant-six candidate ten. No accepted scale is asserted. -/
theorem small_farey_scale_lower (B m : ℕ) (hB : 4≤B) (hB' : B≤35) (hm : 0<m)
    (hf : FareyPairScale B m) : (B=6 ∧ m=10)∨smallThreshold B≤m := by
  interval_cases B
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 4 small4 1 2 m small4_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 5 small5 1 2 m small5_checked hm hf)
  · have H := smallCover_sound 6 small6lo 1 10 m small6lo_checked hm hf
    by_cases h : m=10
    · exact Or.inl ⟨rfl,h⟩
    · exact Or.inr (by simpa [smallThreshold] using
        smallCover_sound 6 small6hi 11 12 m small6hi_checked (by omega) hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 7 small7 1 12 m small7_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 8 small8 1 15 m small8_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 9 small9 1 31 m small9_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 10 small10 1 40 m small10_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 11 small11 1 49 m small11_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 12 small12 1 60 m small12_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 13 small13 1 71 m small13_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 14 small14 1 84 m small14_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 15 small15 1 97 m small15_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 16 small16 1 112 m small16_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 17 small17 1 127 m small17_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 18 small18 1 144 m small18_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 19 small19 1 161 m small19_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 20 small20 1 180 m small20_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 21 small21 1 199 m small21_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 22 small22 1 220 m small22_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 23 small23 1 241 m small23_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 24 small24 1 264 m small24_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 25 small25 1 287 m small25_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 26 small26 1 312 m small26_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 27 small27 1 337 m small27_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 28 small28 1 364 m small28_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 29 small29 1 391 m small29_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 30 small30 1 438 m small30_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 31 small31 1 449 m small31_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 32 small32 1 515 m small32_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 33 small33 1 515 m small33_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 34 small34 1 581 m small34_checked hm hf)
  · exact Or.inr (by simpa [smallThreshold] using smallCover_sound 35 small35 1 581 m small35_checked hm hf)
#print axioms coprime_coin_residue_gap
#print axioms smallCover_sound
#print axioms small_farey_scale_lower
end D5.S3.Combinatorics.Probability.CategoricalFareySmallScale
