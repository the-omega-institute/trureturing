/- GID: D5/S3/Combinatorics/Compositions/PrellbergFivePart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/PrellbergFivePart
   mirror-E: none(waiver:explicit-weight-partition)
   anchors: []
   utility: none
   digest: A block partition gives Prellberg's five-part statistic for every total divisible by five and at least ten. -/

import D5.S3.Combinatorics.Compositions.PrellbergFourPart

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Compositions.PrellbergFivePart

open PrellbergFourPart (series)
open Polynomial
open scoped BigOperators
open CylindricPartition.LiUncuDefs (gauss)

private abbrev Cut := Fin 4 → ℕ
private abbrev Local := Fin 4 → Fin 6
private abbrev LocalPath := Fin 5 → Local

-- A local zero is an inactive coordinate. Active digits run from one to five.
-- The tables are the local saturated-chain tilings, padded by inactive digits.
private def localPaths : Array LocalPath := #[
  ![![1, 0, 0, 0], ![2, 0, 0, 0], ![3, 0, 0, 0], ![4, 0, 0, 0], ![5, 0, 0, 0]],
  ![![0, 1, 0, 0], ![0, 2, 0, 0], ![0, 3, 0, 0], ![0, 4, 0, 0], ![0, 5, 0, 0]],
  ![![0, 0, 1, 0], ![0, 0, 2, 0], ![0, 0, 3, 0], ![0, 0, 4, 0], ![0, 0, 5, 0]],
  ![![0, 0, 0, 1], ![0, 0, 0, 2], ![0, 0, 0, 3], ![0, 0, 0, 4], ![0, 0, 0, 5]],
  ![![1, 1, 0, 0], ![1, 2, 0, 0], ![1, 3, 0, 0], ![1, 4, 0, 0], ![2, 4, 0, 0]],
  ![![2, 2, 0, 0], ![2, 3, 0, 0], ![3, 3, 0, 0], ![3, 4, 0, 0], ![4, 4, 0, 0]],
  ![![1, 5, 0, 0], ![2, 5, 0, 0], ![3, 5, 0, 0], ![4, 5, 0, 0], ![5, 5, 0, 0]],
  ![![1, 0, 1, 0], ![1, 0, 2, 0], ![1, 0, 3, 0], ![1, 0, 4, 0], ![2, 0, 4, 0]],
  ![![2, 0, 2, 0], ![2, 0, 3, 0], ![3, 0, 3, 0], ![3, 0, 4, 0], ![4, 0, 4, 0]],
  ![![1, 0, 5, 0], ![2, 0, 5, 0], ![3, 0, 5, 0], ![4, 0, 5, 0], ![5, 0, 5, 0]],
  ![![1, 0, 0, 1], ![1, 0, 0, 2], ![1, 0, 0, 3], ![1, 0, 0, 4], ![2, 0, 0, 4]],
  ![![2, 0, 0, 2], ![2, 0, 0, 3], ![3, 0, 0, 3], ![3, 0, 0, 4], ![4, 0, 0, 4]],
  ![![1, 0, 0, 5], ![2, 0, 0, 5], ![3, 0, 0, 5], ![4, 0, 0, 5], ![5, 0, 0, 5]],
  ![![0, 1, 1, 0], ![0, 1, 2, 0], ![0, 1, 3, 0], ![0, 1, 4, 0], ![0, 2, 4, 0]],
  ![![0, 2, 2, 0], ![0, 2, 3, 0], ![0, 3, 3, 0], ![0, 3, 4, 0], ![0, 4, 4, 0]],
  ![![0, 1, 5, 0], ![0, 2, 5, 0], ![0, 3, 5, 0], ![0, 4, 5, 0], ![0, 5, 5, 0]],
  ![![0, 1, 0, 1], ![0, 1, 0, 2], ![0, 1, 0, 3], ![0, 1, 0, 4], ![0, 2, 0, 4]],
  ![![0, 2, 0, 2], ![0, 2, 0, 3], ![0, 3, 0, 3], ![0, 3, 0, 4], ![0, 4, 0, 4]],
  ![![0, 1, 0, 5], ![0, 2, 0, 5], ![0, 3, 0, 5], ![0, 4, 0, 5], ![0, 5, 0, 5]],
  ![![0, 0, 1, 1], ![0, 0, 1, 2], ![0, 0, 1, 3], ![0, 0, 1, 4], ![0, 0, 2, 4]],
  ![![0, 0, 2, 2], ![0, 0, 2, 3], ![0, 0, 3, 3], ![0, 0, 3, 4], ![0, 0, 4, 4]],
  ![![0, 0, 1, 5], ![0, 0, 2, 5], ![0, 0, 3, 5], ![0, 0, 4, 5], ![0, 0, 5, 5]],
  ![![1, 5, 5, 0], ![2, 5, 5, 0], ![3, 5, 5, 0], ![4, 5, 5, 0], ![5, 5, 5, 0]],
  ![![1, 1, 1, 0], ![1, 1, 2, 0], ![1, 1, 3, 0], ![1, 1, 4, 0], ![1, 1, 5, 0]],
  ![![1, 3, 4, 0], ![1, 4, 4, 0], ![2, 4, 4, 0], ![3, 4, 4, 0], ![4, 4, 4, 0]],
  ![![1, 2, 3, 0], ![1, 2, 4, 0], ![1, 2, 5, 0], ![1, 3, 5, 0], ![1, 4, 5, 0]],
  ![![1, 3, 3, 0], ![2, 3, 3, 0], ![2, 3, 4, 0], ![2, 3, 5, 0], ![2, 4, 5, 0]],
  ![![3, 3, 3, 0], ![3, 3, 4, 0], ![3, 3, 5, 0], ![3, 4, 5, 0], ![4, 4, 5, 0]],
  ![![1, 2, 2, 0], ![2, 2, 2, 0], ![2, 2, 3, 0], ![2, 2, 4, 0], ![2, 2, 5, 0]],
  ![![1, 5, 0, 5], ![2, 5, 0, 5], ![3, 5, 0, 5], ![4, 5, 0, 5], ![5, 5, 0, 5]],
  ![![1, 1, 0, 1], ![1, 1, 0, 2], ![1, 1, 0, 3], ![1, 1, 0, 4], ![1, 1, 0, 5]],
  ![![1, 3, 0, 4], ![1, 4, 0, 4], ![2, 4, 0, 4], ![3, 4, 0, 4], ![4, 4, 0, 4]],
  ![![1, 2, 0, 3], ![1, 2, 0, 4], ![1, 2, 0, 5], ![1, 3, 0, 5], ![1, 4, 0, 5]],
  ![![1, 3, 0, 3], ![2, 3, 0, 3], ![2, 3, 0, 4], ![2, 3, 0, 5], ![2, 4, 0, 5]],
  ![![3, 3, 0, 3], ![3, 3, 0, 4], ![3, 3, 0, 5], ![3, 4, 0, 5], ![4, 4, 0, 5]],
  ![![1, 2, 0, 2], ![2, 2, 0, 2], ![2, 2, 0, 3], ![2, 2, 0, 4], ![2, 2, 0, 5]],
  ![![1, 0, 5, 5], ![2, 0, 5, 5], ![3, 0, 5, 5], ![4, 0, 5, 5], ![5, 0, 5, 5]],
  ![![1, 0, 1, 1], ![1, 0, 1, 2], ![1, 0, 1, 3], ![1, 0, 1, 4], ![1, 0, 1, 5]],
  ![![1, 0, 3, 4], ![1, 0, 4, 4], ![2, 0, 4, 4], ![3, 0, 4, 4], ![4, 0, 4, 4]],
  ![![1, 0, 2, 3], ![1, 0, 2, 4], ![1, 0, 2, 5], ![1, 0, 3, 5], ![1, 0, 4, 5]],
  ![![1, 0, 3, 3], ![2, 0, 3, 3], ![2, 0, 3, 4], ![2, 0, 3, 5], ![2, 0, 4, 5]],
  ![![3, 0, 3, 3], ![3, 0, 3, 4], ![3, 0, 3, 5], ![3, 0, 4, 5], ![4, 0, 4, 5]],
  ![![1, 0, 2, 2], ![2, 0, 2, 2], ![2, 0, 2, 3], ![2, 0, 2, 4], ![2, 0, 2, 5]],
  ![![0, 1, 5, 5], ![0, 2, 5, 5], ![0, 3, 5, 5], ![0, 4, 5, 5], ![0, 5, 5, 5]],
  ![![0, 1, 1, 1], ![0, 1, 1, 2], ![0, 1, 1, 3], ![0, 1, 1, 4], ![0, 1, 1, 5]],
  ![![0, 1, 3, 4], ![0, 1, 4, 4], ![0, 2, 4, 4], ![0, 3, 4, 4], ![0, 4, 4, 4]],
  ![![0, 1, 2, 3], ![0, 1, 2, 4], ![0, 1, 2, 5], ![0, 1, 3, 5], ![0, 1, 4, 5]],
  ![![0, 1, 3, 3], ![0, 2, 3, 3], ![0, 2, 3, 4], ![0, 2, 3, 5], ![0, 2, 4, 5]],
  ![![0, 3, 3, 3], ![0, 3, 3, 4], ![0, 3, 3, 5], ![0, 3, 4, 5], ![0, 4, 4, 5]],
  ![![0, 1, 2, 2], ![0, 2, 2, 2], ![0, 2, 2, 3], ![0, 2, 2, 4], ![0, 2, 2, 5]],
  ![![1, 5, 5, 5], ![2, 5, 5, 5], ![3, 5, 5, 5], ![4, 5, 5, 5], ![5, 5, 5, 5]],
  ![![1, 1, 1, 1], ![1, 1, 1, 2], ![1, 1, 1, 3], ![1, 1, 1, 4], ![1, 1, 1, 5]],
  ![![1, 3, 4, 4], ![1, 4, 4, 4], ![2, 4, 4, 4], ![3, 4, 4, 4], ![4, 4, 4, 4]],
  ![![1, 1, 2, 2], ![1, 2, 2, 2], ![2, 2, 2, 2], ![2, 2, 2, 3], ![2, 2, 2, 4]],
  ![![1, 1, 3, 3], ![1, 2, 3, 3], ![1, 3, 3, 3], ![2, 3, 3, 3], ![3, 3, 3, 3]],
  ![![2, 2, 3, 3], ![2, 2, 3, 4], ![2, 2, 3, 5], ![2, 2, 4, 5], ![2, 2, 5, 5]],
  ![![1, 1, 2, 3], ![1, 1, 2, 4], ![1, 1, 2, 5], ![1, 2, 2, 5], ![2, 2, 2, 5]],
  ![![1, 2, 2, 3], ![1, 2, 2, 4], ![1, 2, 3, 4], ![1, 2, 3, 5], ![1, 2, 4, 5]],
  ![![1, 1, 3, 4], ![1, 1, 3, 5], ![1, 1, 4, 5], ![1, 1, 5, 5], ![1, 2, 5, 5]],
  ![![1, 1, 4, 4], ![1, 2, 4, 4], ![2, 2, 4, 4], ![2, 3, 4, 4], ![3, 3, 4, 4]],
  ![![1, 3, 3, 4], ![2, 3, 3, 4], ![3, 3, 3, 4], ![3, 3, 3, 5], ![3, 3, 4, 5]],
  ![![1, 3, 4, 5], ![1, 4, 4, 5], ![2, 4, 4, 5], ![3, 4, 4, 5], ![4, 4, 4, 5]],
  ![![1, 3, 5, 5], ![1, 4, 5, 5], ![2, 4, 5, 5], ![3, 4, 5, 5], ![4, 4, 5, 5]],
  ![![1, 3, 3, 5], ![2, 3, 3, 5], ![2, 3, 4, 5], ![2, 3, 5, 5], ![3, 3, 5, 5]]]

-- For a valid digit tuple the table stores five times its chain index
-- plus its position on the chain. Invalid tuples are never used by the proof.
private def localPositions : Array (Array (Array (Array ℕ))) := #[
  #[
    #[#[0, 15, 16, 17, 18, 19], #[10, 95, 96, 97, 98, 105], #[11, 0, 100, 101, 99, 106], #[12, 0, 0, 102, 103, 107], #[13, 0, 0, 0, 104, 108], #[14, 0, 0, 0, 0, 109]],
    #[#[5, 80, 81, 82, 83, 90], #[65, 220, 221, 222, 223, 224], #[66, 0, 245, 230, 231, 232], #[67, 0, 0, 235, 225, 233], #[68, 0, 0, 0, 226, 234], #[75, 0, 0, 0, 0, 215]],
    #[#[6, 0, 85, 86, 84, 91], #[0, 0, 0, 0, 0, 0], #[70, 0, 246, 247, 248, 249], #[71, 0, 0, 236, 237, 238], #[69, 0, 0, 0, 227, 239], #[76, 0, 0, 0, 0, 216]],
    #[#[7, 0, 0, 87, 88, 92], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[72, 0, 0, 240, 241, 242], #[73, 0, 0, 0, 228, 243], #[77, 0, 0, 0, 0, 217]],
    #[#[8, 0, 0, 0, 89, 93], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[74, 0, 0, 0, 229, 244], #[78, 0, 0, 0, 0, 218]],
    #[#[9, 0, 0, 0, 0, 94], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[79, 0, 0, 0, 0, 219]]
  ],
  #[
    #[#[0, 50, 51, 52, 53, 60], #[35, 185, 186, 187, 188, 189], #[36, 0, 210, 195, 196, 197], #[37, 0, 0, 200, 190, 198], #[38, 0, 0, 0, 191, 199], #[45, 0, 0, 0, 0, 180]],
    #[#[20, 150, 151, 152, 153, 154], #[115, 255, 256, 257, 258, 259], #[116, 0, 265, 280, 281, 282], #[117, 0, 0, 270, 290, 291], #[118, 0, 0, 0, 295, 292], #[119, 0, 0, 0, 0, 293]],
    #[#[21, 0, 175, 160, 161, 162], #[0, 0, 0, 0, 0, 0], #[140, 0, 266, 285, 286, 283], #[125, 0, 0, 271, 287, 288], #[126, 0, 0, 0, 296, 289], #[127, 0, 0, 0, 0, 294]],
    #[#[22, 0, 0, 165, 155, 163], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[130, 0, 0, 272, 300, 315], #[120, 0, 0, 0, 260, 305], #[128, 0, 0, 0, 0, 310]],
    #[#[23, 0, 0, 0, 156, 164], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[121, 0, 0, 0, 261, 306], #[129, 0, 0, 0, 0, 311]],
    #[#[30, 0, 0, 0, 0, 145], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[110, 0, 0, 0, 0, 250]]
  ],
  #[
    #[#[1, 0, 55, 56, 54, 61], #[0, 0, 0, 0, 0, 0], #[40, 0, 211, 212, 213, 214], #[41, 0, 0, 201, 202, 203], #[39, 0, 0, 0, 192, 204], #[46, 0, 0, 0, 0, 181]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[25, 0, 176, 177, 178, 179], #[0, 0, 0, 0, 0, 0], #[141, 0, 267, 268, 269, 284], #[142, 0, 0, 275, 276, 277], #[143, 0, 0, 0, 297, 278], #[144, 0, 0, 0, 0, 279]],
    #[#[26, 0, 0, 166, 167, 168], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[131, 0, 0, 273, 301, 316], #[132, 0, 0, 0, 298, 317], #[133, 0, 0, 0, 0, 318]],
    #[#[24, 0, 0, 0, 157, 169], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[122, 0, 0, 0, 262, 307], #[134, 0, 0, 0, 0, 312]],
    #[#[31, 0, 0, 0, 0, 146], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[111, 0, 0, 0, 0, 251]]
  ],
  #[
    #[#[2, 0, 0, 57, 58, 62], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[42, 0, 0, 205, 206, 207], #[43, 0, 0, 0, 193, 208], #[47, 0, 0, 0, 0, 182]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[27, 0, 0, 170, 171, 172], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[135, 0, 0, 274, 302, 303], #[136, 0, 0, 0, 299, 304], #[137, 0, 0, 0, 0, 319]],
    #[#[28, 0, 0, 0, 158, 173], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[123, 0, 0, 0, 263, 308], #[138, 0, 0, 0, 0, 313]],
    #[#[32, 0, 0, 0, 0, 147], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[112, 0, 0, 0, 0, 252]]
  ],
  #[
    #[#[3, 0, 0, 0, 59, 63], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[44, 0, 0, 0, 194, 209], #[48, 0, 0, 0, 0, 183]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[29, 0, 0, 0, 159, 174], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[124, 0, 0, 0, 264, 309], #[139, 0, 0, 0, 0, 314]],
    #[#[33, 0, 0, 0, 0, 148], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[113, 0, 0, 0, 0, 253]]
  ],
  #[
    #[#[4, 0, 0, 0, 0, 64], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[49, 0, 0, 0, 0, 184]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0]],
    #[#[34, 0, 0, 0, 0, 149], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[0, 0, 0, 0, 0, 0], #[114, 0, 0, 0, 0, 254]]
  ]]

private def localNumber (u : Local) : ℕ :=
  (((localPositions.getD (u 0).val #[]).getD (u 1).val #[]).getD (u 2).val #[]).getD (u 3).val 0

private def localIndex (u : Local) : Fin 64 := Fin.ofNat 64 (localNumber u / 5)

private def localPosition (u : Local) : Fin 5 := Fin.ofNat 5 (localNumber u)

private def indexedPath (i : Fin 64) : LocalPath :=
  localPaths.getD i.val (fun _ _ => 0)

private def localPath (u : Local) : LocalPath := indexedPath (localIndex u)

private def localRank (u : Local) : ℕ := ∑ i, (u i).val

private def LocalValid (u : Local) : Prop :=
  (∃ i, u i ≠ 0) ∧
    ∀ i j, i ≤ j → u i ≠ 0 → u j ≠ 0 → u i ≤ u j

private instance (u : Local) : Decidable (LocalValid u) := by
  unfold LocalValid
  infer_instance

private def LocalGood (u : Local) : Prop :=
  (∃ j, localPath u j = u) ∧
  (∀ j, (∀ i, localPath u j i = 0 ↔ u i = 0) ∧
    LocalValid (localPath u j) ∧
    localIndex (localPath u j) = localIndex u ∧
    localRank (localPath u j) = localRank (localPath u 0) + j.val) ∧
  ∀ j : Fin 4, ∀ i, localPath u j.castSucc i ≤ localPath u j.succ i

-- Exhaustiveness and the indexed chain laws are checked separately so each
-- local chain is checked only once.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local_cover (u : Local) (h : LocalValid u) :
    localPath u (localPosition u) = u := by
  have hv : u = ![u 0, u 1, u 2, u 3] := by
    funext i
    fin_cases i <;> simp
  rw [hv] at h ⊢
  suffices cert : ∀ a b : Fin 6, ∀ c d : Fin 6, LocalValid ![a,b,c,d] →
      localPath ![a,b,c,d] (localPosition ![a,b,c,d]) = ![a,b,c,d] from cert _ _ _ _ h
  intro a b
  fin_cases a <;> fin_cases b <;> decide

private def IndexedGood (a : Fin 64) : Prop :=
  (∀ j, (∀ i, indexedPath a j i = 0 ↔ indexedPath a 0 i = 0) ∧
    LocalValid (indexedPath a j) ∧ localIndex (indexedPath a j) = a ∧
    localRank (indexedPath a j) = localRank (indexedPath a 0) + j.val) ∧
  ∀ j : Fin 4, ∀ i, indexedPath a j.castSucc i ≤ indexedPath a j.succ i

private instance (a : Fin 64) : Decidable (IndexedGood a) := by
  unfold IndexedGood
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem indexed_good (a : Fin 64) : IndexedGood a := by
  fin_cases a <;> decide

private theorem local_good (u : Local) (h : LocalValid u) : LocalGood u := by
  have hc := local_cover u h
  have hg := indexed_good (localIndex u)
  refine ⟨⟨localPosition u, hc⟩, ?_, hg.2⟩
  intro j
  refine ⟨?_, (hg.1 j).2⟩
  intro i
  rw [← congrFun hc i]
  exact ((hg.1 j).1 i).trans ((hg.1 (localPosition u)).1 i).symm

private def Lattice (L : ℕ) (p : Cut) : Prop :=
  Monotone p ∧ ∀ i, p i ≤ L

private def rank (p : Cut) : ℕ := ∑ i, p i

-- Block zero is the singleton {0}. Positive block b is [5b−4,5b].
private def block (x : ℕ) : ℕ := (x + 4) / 5

private def firstPositive (a : Cut) : ℕ :=
  if a 0 ≠ 0 then a 0 else if a 1 ≠ 0 then a 1 else
    if a 2 ≠ 0 then a 2 else a 3

private def chosen (p : Cut) : ℕ := firstPositive (block ∘ p)

private theorem chosen_occurs (p : Cut) : ∃ i, block (p i) = chosen p := by
  unfold chosen firstPositive
  simp only [Function.comp_apply]
  split
  · exact ⟨0, rfl⟩
  split
  · exact ⟨1, rfl⟩
  split
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

private theorem chosen_pos {p : Cut} (h : 0 < p 3) : 0 < chosen p := by
  unfold chosen firstPositive block
  simp only [Function.comp_apply]
  split <;> try omega
  split <;> try omega
  split <;> omega

private def encode (p : Cut) : Local := fun i =>
  if block (p i) = chosen p then ⟨(p i - 1) % 5 + 1, by omega⟩ else 0

private theorem encode_zero (p : Cut) (i : Fin 4) :
    encode p i = 0 ↔ block (p i) ≠ chosen p := by
  unfold encode
  split <;> simp_all [Fin.ext_iff]

private theorem encode_value {p : Cut} (hb : 0 < chosen p) {i : Fin 4}
    (hi : encode p i ≠ 0) :
    p i = 5 * (chosen p - 1) + (encode p i).val := by
  have he : block (p i) = chosen p := by
    by_contra hn
    exact hi ((encode_zero p i).2 hn)
  simp only [encode, ite_eq_left he]
  unfold block at he
  omega

private theorem encode_valid {p : Cut} (hp : Monotone p) (hb : 0 < chosen p) :
    LocalValid (encode p) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i, hi⟩ := chosen_occurs p
    exact ⟨i, fun h => (encode_zero p i).1 h hi⟩
  · intro i j hij hi hj
    have h₁ := encode_value hb hi
    have h₂ := encode_value hb hj
    have h₃ := hp hij
    change (encode p i).val ≤ (encode p j).val
    omega

private def lift (p : Cut) (u : Local) : Cut := fun i =>
  if u i = 0 then p i else 5 * (chosen p - 1) + (u i).val

private def SameMask (u v : Local) : Prop := ∀ i, u i = 0 ↔ v i = 0

private theorem lift_blocks {p : Cut} {u : Local} (hb : 0 < chosen p)
    (hm : SameMask u (encode p)) (i : Fin 4) :
    block (lift p u i) = block (p i) := by
  by_cases hi : u i = 0
  · simp [lift, hi]
  · have he : block (p i) = chosen p := by
      by_contra hn
      exact hi ((hm i).2 ((encode_zero p i).2 hn))
    have hz : 0 < (u i).val := by
      by_contra! h
      exact hi (Fin.ext (by omega))
    have ht := (u i).isLt
    rw [lift, ite_eq_right hi, he]
    unfold block
    omega

private theorem lift_chosen {p : Cut} {u : Local} (hb : 0 < chosen p)
    (hm : SameMask u (encode p)) : chosen (lift p u) = chosen p := by
  unfold chosen
  congr 1
  funext i
  exact lift_blocks hb hm i

private theorem lift_encode {p : Cut} {u : Local} (hb : 0 < chosen p)
    (hm : SameMask u (encode p)) : encode (lift p u) = u := by
  funext i
  have hblock := lift_blocks hb hm i
  have hchosen := lift_chosen hb hm
  by_cases hi : u i = 0
  · have hne := (encode_zero p i).1 ((hm i).1 hi)
    simp [encode, hblock, hchosen, hne, hi]
  · have he : block (p i) = chosen p := by
      by_contra hn
      exact hi ((hm i).2 ((encode_zero p i).2 hn))
    have hz : 0 < (u i).val := by
      by_contra! h
      exact hi (Fin.ext (by omega))
    have ht := (u i).isLt
    apply Fin.ext
    unfold encode
    rw [hblock, hchosen, he, ite_eq_left rfl]
    simp only [lift, ite_eq_right hi]
    omega

private theorem lift_self {p : Cut} (hb : 0 < chosen p) : lift p (encode p) = p := by
  funext i
  by_cases hi : encode p i = 0
  · simp [lift, hi]
  · simp only [lift, ite_eq_right hi]
    exact (encode_value hb hi).symm

private theorem lift_lift {p : Cut} {u v : Local} (hb : 0 < chosen p)
    (hu : SameMask u (encode p)) (hv : SameMask v (encode p)) :
    lift (lift p u) v = lift p v := by
  funext i
  by_cases hi : v i = 0
  · have huz : u i = 0 := (hu i).2 ((hv i).1 hi)
    simp [lift, hi, huz]
  · simp only [lift, ite_eq_right hi, lift_chosen hb hu]

private theorem lift_lattice {L : ℕ} {p : Cut} {u : Local} (hp : Lattice L p)
    (hb : 0 < chosen p) (hmod : L % 5 = 0)
    (hm : SameMask u (encode p)) (hv : LocalValid u) :
    Lattice L (lift p u) := by
  refine ⟨?_, ?_⟩
  · intro i j hij
    have hpij := hp.1 hij
    have hbi := lift_blocks hb hm i
    have hbj := lift_blocks hb hm j
    by_cases hsame : block (p i) = block (p j)
    · by_cases hi : u i = 0
      · have hj : u j = 0 := (hm j).2 ((encode_zero p j).2
          (by rw [← hsame]; exact (encode_zero p i).1 ((hm i).1 hi)))
        simpa [lift, hi, hj] using hpij
      · have hj : u j ≠ 0 := by
          intro hz
          exact hi ((hm i).2 ((encode_zero p i).2 (by
            rw [hsame]; exact (encode_zero p j).1 ((hm j).1 hz))))
        have huv := hv.2 i j hij hi hj
        change (u i).val ≤ (u j).val at huv
        simpa only [lift, ite_eq_right hi, ite_eq_right hj, Nat.add_le_add_iff_left] using huv
    · unfold block at hbi hbj hsame
      omega
  · intro i
    have hi := hp.2 i
    have hbi := lift_blocks hb hm i
    unfold block at hbi
    omega

private theorem lift_rank {p : Cut} {u : Local} (hb : 0 < chosen p)
    (hm : SameMask u (encode p)) :
    rank (lift p u) + localRank (encode p) = rank p + localRank u := by
  have h (i : Fin 4) : lift p u i + (encode p i).val = p i + (u i).val := by
    by_cases hi : u i = 0
    · have hz := (hm i).1 hi
      simp [lift, hi, hz]
    · have hz : encode p i ≠ 0 := fun h => hi ((hm i).2 h)
      have he := encode_value hb hz
      simp only [lift, ite_eq_right hi]
      omega
  simp only [rank, localRank, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _ => h i)

private def select (p : Cut) : Fin 5 → Cut :=
  fun j => lift p (localPath (encode p) j)

private def Good (L : ℕ) (p : Cut) : Prop :=
  (∃ j, select p j = p) ∧
    (∀ j, Lattice L (select p j) ∧ chosen (select p j) = chosen p ∧
    select (select p j) = select p ∧ rank (select p j) = rank (select p 0) + j.val) ∧
  ∀ j : Fin 4, ∀ i, select p j.castSucc i ≤ select p j.succ i

private theorem select_good {L : ℕ} {p : Cut} (hp : Lattice L p)
    (hb : 0 < chosen p) (hmod : L % 5 = 0) : Good L p := by
  obtain ⟨⟨j,hj⟩, h, hs⟩ := local_good (encode p) (encode_valid hp.1 hb)
  refine ⟨⟨j, ?_⟩, ?_, ?_⟩
  · simp [select, hj, lift_self hb]
  · intro k
    obtain ⟨hm, hv, hidx, hr⟩ := h k
    have he := lift_encode hb hm
    have hc := lift_chosen hb hm
    have hrk := lift_rank hb hm
    have hr0 := lift_rank hb (h 0).1
    refine ⟨lift_lattice hp hb hmod hm hv, hc, ?_, ?_⟩
    · funext m
      change lift (lift p (localPath (encode p) k))
        (localPath (encode (lift p (localPath (encode p) k))) m) =
        lift p (localPath (encode p) m)
      rw [he, show localPath (localPath (encode p) k) = localPath (encode p) from
        congrArg indexedPath hidx]
      exact lift_lift hb hm (h m).1
    · unfold select
      omega
  · intro k i
    have h₁ := (h k.castSucc).1 i
    have h₂ := (h k.succ).1 i
    by_cases hz : encode p i = 0
    · simp [select, lift, h₁.mpr hz, h₂.mpr hz]
    · simp only [select, lift, ite_eq_right (mt h₁.mp hz), ite_eq_right (mt h₂.mp hz),
        Nat.add_le_add_iff_left]
      exact hs k i

-- The zero cut, all blocks of the fourth coordinate, and the right-column tail.
private def Correction (L : ℕ) (p : Cut) : Prop :=
  p 0 = 0 ∧ p 1 = 0 ∧ (p 2 = 0 ∨ p 3 = L ∧ p 2 ≤ 5)

private instance (L : ℕ) (p : Cut) : Decidable (Correction L p) := by
  unfold Correction
  infer_instance

private def correctionPoint (L j : ℕ) : Cut :=
  if j ≤ L then ![0,0,0,j] else ![0,0,j-L,L]

private theorem correction_at {L j : ℕ} (hmin : 5 ≤ L) (hj : j < L + 6) :
    Lattice L (correctionPoint L j) ∧ Correction L (correctionPoint L j) ∧
      rank (correctionPoint L j) = j ∧
      ∀ i, correctionPoint L j i ≤ correctionPoint L (j + 1) i := by
  have hstep : ∀ i, correctionPoint L j i ≤ correctionPoint L (j + 1) i := by
    intro i
    unfold correctionPoint
    split <;> split <;> fin_cases i <;> simp_all <;> omega
  suffices h : Lattice L (correctionPoint L j) ∧ Correction L (correctionPoint L j) ∧
      rank (correctionPoint L j) = j from ⟨h.1, h.2.1, h.2.2, hstep⟩
  unfold correctionPoint
  split
  · rename_i h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all
    · intro i
      fin_cases i <;> simp_all
    · simp [Correction]
    · simp [rank, Fin.sum_univ_four]
  · rename_i h
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro i k hik
      fin_cases i <;> fin_cases k <;> simp_all
      omega
    · intro i
      fin_cases i <;> simp_all
      omega
    · simp [Correction]
      omega
    · simp [rank, Fin.sum_univ_four]
      omega

private theorem correction_inverse {L : ℕ} {p : Cut} (hp : Lattice L p)
    (hc : Correction L p) :
    rank p < L + 6 ∧ correctionPoint L (rank p) = p := by
  obtain ⟨hx,hy,hz | ⟨hw,hz⟩⟩ := hc
  · have hw := hp.2 3
    have hr : rank p = p 3 := by simp [rank, Fin.sum_univ_four, hx, hy, hz]
    refine ⟨by omega, ?_⟩
    rw [hr, correctionPoint, ite_eq_left hw]
    funext i
    fin_cases i <;> simp [hx, hy, hz]
  · have hr : rank p = p 2 + L := by simp [rank, Fin.sum_univ_four, hx, hy, hw]
    refine ⟨by omega, ?_⟩
    by_cases h : p 2 = 0
    · rw [hr, h, zero_add, correctionPoint, ite_eq_left le_rfl]
      funext i
      fin_cases i <;> simp [hx, hy, h, hw]
    · rw [hr, correctionPoint, ite_eq_right (by omega : ¬ p 2 + L ≤ L), Nat.add_sub_cancel]
      funext i
      fin_cases i <;> simp [hx, hy, hw]

private theorem residual_positive {L : ℕ} {p : Cut} (hp : Lattice L p)
    (hc : ¬ Correction L p) : 0 < chosen p := by
  apply chosen_pos
  by_contra! hn
  have h0 := hp.1 (show (0 : Fin 4) ≤ 3 by decide)
  have h1 := hp.1 (show (1 : Fin 4) ≤ 3 by decide)
  have h2 := hp.1 (show (2 : Fin 4) ≤ 3 by decide)
  exact hc ⟨by omega, by omega, Or.inl (by omega)⟩

-- At width five the last two coordinates occupy the same positive block.
-- The right column of the two-coordinate tiling fixes the fourth digit.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem local_right_column (d : Fin 6) (hd : d ≠ 0) (j : Fin 5) :
    localPath ![0,0,d,5] j 3 = 5 := by
  revert j hd
  fin_cases d <;> decide

private theorem correction_closed {L : ℕ} {p : Cut} (hp : Lattice L p)
    (hmin : 5 ≤ L) (hb : 0 < chosen p) (hc : Correction L p)
    (j : Fin 5) : Correction L (select p j) := by
  have hg := local_good (encode p) (encode_valid hp.1 hb)
  have hm := (hg.2.1 j).1
  have blocks (i : Fin 4) : block (select p j i) = block (p i) :=
    lift_blocks hb hm i
  obtain ⟨hx, hy, hz | ⟨hw,hz⟩⟩ := hc
  · refine ⟨?_, ?_, Or.inl ?_⟩
    · have h := blocks 0
      unfold block at h
      omega
    · have h := blocks 1
      unfold block at h
      omega
    · have h := blocks 2
      unfold block at h
      omega
  · have hx' : select p j 0 = 0 := by
      have h := blocks 0
      unfold block at h
      omega
    have hy' : select p j 1 = 0 := by
      have h := blocks 1
      unfold block at h
      omega
    refine ⟨hx', hy', ?_⟩
    by_cases hz₀ : p 2 = 0
    · left
      have h := blocks 2
      unfold block at h
      omega
    · right
      have hblock : block (p 2) = 1 := by unfold block; omega
      have hchoice : chosen p = 1 := by
        unfold chosen firstPositive
        simp only [Function.comp_apply, hx, hy, hblock]
        norm_num [block]
      refine ⟨?_, ?_⟩
      · by_cases hL : L = 5
        · have he : block (p 3) = 1 := by rw [hw, hL]; decide
          let d : Fin 6 := ⟨(p 2 - 1) % 5 + 1, by omega⟩
          have hd : d ≠ 0 := by
            intro h
            have h' := congrArg Fin.val h
            dsimp [d] at h'
            omega
          have henc : encode p = ![0,0,d,5] := by
            funext i
            fin_cases i
            · simp [encode, hx, hchoice, block]
            · simp [encode, hy, hchoice, block]
            · simp [encode, hblock, hchoice, d]
            · simp [encode, hchoice, hw, hL, block]
          have hcol := local_right_column d hd j
          simp [select, lift, henc, hcol, hchoice, hL]
        · have he : block (p 3) ≠ chosen p := by
            rw [hw, hchoice]
            unfold block
            omega
          have hzero := hm 3 |>.2 ((encode_zero p 3).2 he)
          simp [select, lift, hzero, hw]
      · have h := blocks 2
        unfold block at h
        omega

private theorem residual_path {L : ℕ} {p : Cut} (hp : Lattice L p)
    (hmin : 5 ≤ L) (hmod : L % 5 = 0) (hc : ¬ Correction L p) :
    Good L p ∧ ∀ j, ¬ Correction L (select p j) := by
  have hb := residual_positive hp hc
  have hg := select_good hp hb hmod
  refine ⟨hg, ?_⟩
  intro j hj
  obtain ⟨k, hk⟩ := hg.1
  have h := hg.2.1 j
  have hclosed := correction_closed h.1 hmin (by rw [h.2.1]; exact hb) hj k
  rw [h.2.2.1, hk] at hclosed
  exact hc hclosed

/-- Ordered quintuples of positive natural numbers with sum n. -/
def Composition (n : ℕ) :=
  {p : ℕ × ℕ × ℕ × ℕ × ℕ // 0 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2.1 ∧
    0 < p.2.2.2.1 ∧ 0 < p.2.2.2.2 ∧
    p.1 + p.2.1 + p.2.2.1 + p.2.2.2.1 + p.2.2.2.2 = n}

noncomputable instance (n : ℕ) : Fintype (Composition n) :=
  Fintype.ofInjective
    (fun p : Composition n =>
      (⟨p.val.1, by have := p.property; omega⟩,
       ⟨p.val.2.1, by have := p.property; omega⟩,
       ⟨p.val.2.2.1, by have := p.property; omega⟩,
       ⟨p.val.2.2.2.1, by have := p.property; omega⟩,
       ⟨p.val.2.2.2.2, by have := p.property; omega⟩) :
      Composition n → Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1))
    (by
      intro a b h
      exact Subtype.ext (congrArg
        (fun p : Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1) =>
          (p.1.val, p.2.1.val, p.2.2.1.val, p.2.2.2.1.val, p.2.2.2.2.val)) h))

private def Point (L : ℕ) := {p : Cut // Lattice L p}

private noncomputable instance (L : ℕ) : Fintype (Point L) :=
  Fintype.ofInjective (fun p : Point L => fun i : Fin 4 =>
    (⟨p.val i, by have := p.property.2 i; omega⟩ : Fin (L + 1))) (by
      intro a b h
      apply Subtype.ext
      funext i
      exact congrArg Fin.val (congrFun h i))

private def cuts {n : ℕ} (p : Composition n) : Cut :=
  ![p.val.1 - 1, p.val.1 + p.val.2.1 - 2,
    p.val.1 + p.val.2.1 + p.val.2.2.1 - 3,
    p.val.1 + p.val.2.1 + p.val.2.2.1 + p.val.2.2.2.1 - 4]

private def compositionEquiv {n : ℕ} (hn : 5 ≤ n) : Composition n ≃ Point (n - 5) where
  toFun p := ⟨cuts p, by
    have hp := p.property
    refine ⟨?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [cuts] at * <;> omega
    · intro i
      fin_cases i <;> simp [cuts] <;> omega⟩
  invFun p := ⟨(p.val 0 + 1, p.val 1 - p.val 0 + 1,
      p.val 2 - p.val 1 + 1, p.val 3 - p.val 2 + 1, n - 4 - p.val 3), by
    have h01 := p.property.1 (show (0 : Fin 4) ≤ 1 by decide)
    have h12 := p.property.1 (show (1 : Fin 4) ≤ 2 by decide)
    have h23 := p.property.1 (show (2 : Fin 4) ≤ 3 by decide)
    have h3 := p.property.2 3
    dsimp
    omega⟩
  left_inv p := by
    have hp := p.property
    apply Subtype.ext
    apply Prod.ext
    · simp [cuts]; omega
    · apply Prod.ext
      · simp [cuts]; omega
      · apply Prod.ext
        · simp [cuts]; omega
        · apply Prod.ext <;> (simp [cuts]; omega)
  right_inv p := by
    have h01 := p.property.1 (show (0 : Fin 4) ≤ 1 by decide)
    have h12 := p.property.1 (show (1 : Fin 4) ≤ 2 by decide)
    have h23 := p.property.1 (show (2 : Fin 4) ≤ 3 by decide)
    apply Subtype.ext
    funext i
    fin_cases i <;> simp [cuts] <;> omega

private def rectangleEquiv (L : ℕ) :
    Point L ≃ {v : Fin 4 → Fin (L + 1) // Antitone v} where
  toFun p := ⟨fun i => ⟨p.val i.rev, by have := p.property.2 i.rev; omega⟩,
    fun i j hij => Fin.le_iff_val_le_val.mpr (p.property.1 (Fin.rev_le_rev.mpr hij))⟩
  invFun v := ⟨fun i => (v.val i.rev).val, ⟨
    fun i j hij => Fin.le_iff_val_le_val.mp (v.property (Fin.rev_le_rev.mpr hij)),
    fun i => Nat.le_of_lt_succ (v.val i.rev).isLt⟩⟩
  left_inv p := by
    apply Subtype.ext
    funext i
    simp
  right_inv v := by
    apply Subtype.ext
    funext i
    apply Fin.ext
    simp

private theorem gauss_lattice (L : ℕ) :
    gauss (L + 4) 4 = ∑ p : Point L, X ^ rank p.val := by
  rw [CylindricPartition.LiUncu.gauss_rectangle]
  rw [← (rectangleEquiv L).sum_comp (fun v : {v : Fin 4 → Fin (L + 1) // Antitone v} =>
    (X : ℤ[X]) ^ (∑ j, (v.val j).val))]
  apply Finset.sum_congr rfl
  intro p _
  congr 1
  change (∑ j : Fin 4, p.val j.rev) = rank p.val
  simp only [rank, Fin.sum_univ_four]
  simp [Fin.rev]
  omega

private def pointStatistic (L : ℕ) (p : Cut) : ℕ :=
  if Correction L p then 5 * rank p
  else
    let r := rank (select p 0)
    r + (rank p - r) * (L + 6)

/-- The exponent on an original ordered positive quintuple. -/
def statistic {n : ℕ} (p : Composition n) : ℕ := pointStatistic (n - 5) (cuts p)

private def Anchor (L : ℕ) :=
  {p : Point L // ¬ Correction L p.val ∧ select p.val 0 = p.val}

private noncomputable instance (L : ℕ) : Fintype (Anchor L) := by
  classical
  unfold Anchor
  infer_instance

private theorem anchor_path {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0)
    (a : Anchor L) :
    Good L a.val.val ∧ ∀ j, ¬ Correction L (select a.val.val j) :=
  residual_path a.val.property hmin hmod a.property.1

private def partitionMap {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0) :
    Fin (L + 6) ⊕ (Anchor L × Fin 5) → Point L
  | .inl j => ⟨correctionPoint L j.val, (correction_at hmin j.isLt).1⟩
  | .inr (a,j) => ⟨select a.val.val j, ((anchor_path hmin hmod a).1.2.1 j).1⟩

private theorem partition_injective {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0) :
    Function.Injective (partitionMap hmin hmod) := by
  have hc (j : Fin (L + 6)) :
      Correction L (partitionMap hmin hmod (.inl j)).val :=
    (correction_at hmin j.isLt).2.1
  have hcr (j : Fin (L + 6)) :
      rank (partitionMap hmin hmod (.inl j)).val = j.val :=
    (correction_at hmin j.isLt).2.2.1
  have hr (a : Anchor L) (j : Fin 5) :
      ¬ Correction L (partitionMap hmin hmod (.inr (a,j))).val :=
    (anchor_path hmin hmod a).2 j
  have ha (a : Anchor L) (j : Fin 5) :
      select (partitionMap hmin hmod (.inr (a,j))).val 0 = a.val.val := by
    change select (select a.val.val j) 0 = a.val.val
    rw [((anchor_path hmin hmod a).1.2.1 j).2.2.1, a.property.2]
  have hj (a : Anchor L) (j : Fin 5) :
      rank (partitionMap hmin hmod (.inr (a,j))).val = rank a.val.val + j.val := by
    change rank (select a.val.val j) = _
    rw [((anchor_path hmin hmod a).1.2.1 j).2.2.2, a.property.2]
  rintro (j | ⟨a,j⟩) (j' | ⟨a',j'⟩) h
  · have e := congrArg (fun p : Point L => rank p.val) h
    rw [hcr, hcr] at e
    exact congrArg Sum.inl (Fin.ext e)
  · exact (hr a' j' (h ▸ hc j)).elim
  · exact (hr a j (h.symm ▸ hc j')).elim
  · have ea := congrArg (fun p : Point L => select p.val 0) h
    rw [ha, ha] at ea
    have eaa : a = a' := Subtype.ext (Subtype.ext ea)
    subst a'
    have ej := congrArg (fun p : Point L => rank p.val) h
    rw [hj, hj] at ej
    exact congrArg Sum.inr (Prod.ext rfl (Fin.ext (Nat.add_left_cancel ej)))

private theorem partition_surjective {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0) :
    Function.Surjective (partitionMap hmin hmod) := by
  intro p
  by_cases hc : Correction L p.val
  · obtain ⟨hj, hr⟩ := correction_inverse p.property hc
    exact ⟨.inl ⟨rank p.val, hj⟩, Subtype.ext hr⟩
  · obtain ⟨⟨⟨j,hj⟩, hg, hs⟩, hr⟩ := residual_path p.property hmin hmod hc
    let a : Anchor L := ⟨⟨select p.val 0, (hg 0).1⟩, hr 0, congrFun (hg 0).2.2.1 0⟩
    refine ⟨.inr (a,j), Subtype.ext ?_⟩
    change select (select p.val 0) j = p.val
    rw [(hg 0).2.2.1, hj]

private noncomputable def partitionEquiv {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0) :
    Fin (L + 6) ⊕ (Anchor L × Fin 5) ≃ Point L :=
  Equiv.ofBijective (partitionMap hmin hmod)
    ⟨partition_injective hmin hmod, partition_surjective hmin hmod⟩

private theorem sum_partition {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0)
    (f : Cut → ℤ[X]) :
    ∑ p : Point L, f p.val =
      (∑ j : Fin (L + 6), f (correctionPoint L j.val)) +
        ∑ a : Anchor L, ∑ j : Fin 5, f (select a.val.val j) := by
  rw [← (partitionEquiv hmin hmod).sum_comp (fun p : Point L => f p.val)]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  rfl

private theorem correction_weights {L : ℕ} (hmin : 5 ≤ L) (j : Fin (L + 6)) :
    rank (correctionPoint L j.val) = j.val ∧
      pointStatistic L (correctionPoint L j.val) = j.val * 5 := by
  obtain ⟨_, hc, hr, _⟩ := correction_at hmin j.isLt
  exact ⟨hr, by simp [pointStatistic, hc, hr, Nat.mul_comm]⟩

private theorem residual_weights {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0)
    (a : Anchor L) (j : Fin 5) :
    rank (select a.val.val j) = rank a.val.val + j.val ∧
      pointStatistic L (select a.val.val j) = rank a.val.val + j.val * (L + 6) := by
  have h := (anchor_path hmin hmod a).1.2.1 j
  have hr := h.2.2.2
  rw [a.property.2] at hr
  refine ⟨hr, ?_⟩
  simp only [pointStatistic, ite_eq_right ((anchor_path hmin hmod a).2 j),
    h.2.2.1, a.property.2, hr, Nat.add_sub_cancel_left]

private theorem series_mul_step (r d : ℕ) :
    series r d * (X ^ d - 1) = X ^ (r * d) - 1 := by
  rw [series, Fin.sum_univ_eq_sum_range (fun i => (X : ℤ[X]) ^ (i * d)) r]
  have h := geom_sum_mul ((X : ℤ[X]) ^ d) r
  simp only [← pow_mul, Nat.mul_comm d] at h
  exact h

private theorem chainSeries (C : ℕ) :
    series 5 1 * series C 5 = series C 1 * series 5 C := by
  have hX : (X : ℤ[X]) ≠ 1 := by simpa only [C_1] using X_ne_C (1 : ℤ)
  apply mul_right_cancel₀ (sub_ne_zero.mpr hX)
  calc
    _ = series C 5 * (series 5 1 * (X ^ 1 - 1)) := by rw [pow_one]; ac_rfl
    _ = X ^ (C * 5) - 1 := by rw [series_mul_step, Nat.mul_one, series_mul_step]
    _ = series 5 C * (series C 1 * (X ^ 1 - 1)) := by
      rw [series_mul_step, Nat.mul_one, series_mul_step, Nat.mul_comm C]
    _ = _ := by rw [pow_one]; ac_rfl

private theorem partition_identity {L : ℕ} (hmin : 5 ≤ L) (hmod : L % 5 = 0) :
    series 5 1 * (∑ p : Point L, X ^ pointStatistic L p.val) =
      (∑ p : Point L, X ^ rank p.val) * series 5 (L + 6) := by
  have stretch (r w d : ℕ) :
      (∑ j : Fin r, (X : ℤ[X]) ^ (w + j.val * d)) = X ^ w * series r d := by
    simp only [series, Finset.mul_sum, pow_add]
  have oldWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ rank p.val) =
        series (L + 6) 1 + ∑ a : Anchor L, X ^ rank a.val.val * series 5 1 := by
    rw [sum_partition hmin hmod (fun p => X ^ rank p)]
    congr 1
    · unfold series
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin j).1, Nat.mul_one]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hmod a j).1, Nat.mul_one]
  have newWeights :
      (∑ p : Point L, (X : ℤ[X]) ^ pointStatistic L p.val) =
        series (L + 6) 5 + ∑ a : Anchor L, X ^ rank a.val.val * series 5 (L + 6) := by
    rw [sum_partition hmin hmod (fun p => X ^ pointStatistic L p)]
    congr 1
    · unfold series
      apply Finset.sum_congr rfl
      intro j _
      rw [(correction_weights hmin j).2]
    · apply Finset.sum_congr rfl
      intro a _
      rw [← stretch]
      apply Finset.sum_congr rfl
      intro j _
      rw [(residual_weights hmin hmod a j).2]
  have hres :
      series 5 1 * (∑ a : Anchor L, X ^ rank a.val.val * series 5 (L + 6)) =
        (∑ a : Anchor L, X ^ rank a.val.val * series 5 1) * series 5 (L + 6) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    ac_rfl
  rw [oldWeights, newWeights, mul_add, add_mul, chainSeries, hres]

private theorem series_five (d : ℕ) :
    series 5 d = 1 + X ^ d + X ^ (2 * d) + X ^ (3 * d) + X ^ (4 * d) := by
  simp [series, Fin.sum_univ_succ, add_assoc]

/-- Generating polynomial of the five-part statistic. -/
noncomputable def compositionPolynomial (n : ℕ) : ℤ[X] :=
  ∑ p : Composition n, X ^ statistic p

/-- Prellberg's Problem 2 on positive ordered quintuples for every total
at least ten divisible by five, in cross-multiplied form. -/
theorem composition_identity (n : ℕ) (hn : 10 ≤ n) (hdiv : 5 ∣ n) :
    (1 + X + X ^ 2 + X ^ 3 + X ^ 4) * compositionPolynomial n =
      gauss (n - 1) 4 *
        (1 + X ^ (n + 1) + X ^ (2 * (n + 1)) + X ^ (3 * (n + 1)) + X ^ (4 * (n + 1))) := by
  have hmin : 5 ≤ n - 5 := by omega
  have hmod : (n - 5) % 5 = 0 := by omega
  have hindex : n - 5 + 4 = n - 1 := by omega
  have hstep : n - 5 + 6 = n + 1 := by omega
  have h := partition_identity hmin hmod
  rw [← gauss_lattice, hindex, hstep, series_five, series_five] at h
  rw [← (compositionEquiv (by omega : 5 ≤ n)).sum_comp
    (fun p : Point (n - 5) => (X : ℤ[X]) ^ pointStatistic (n - 5) p.val)] at h
  change (1 + X ^ 1 + X ^ (2 * 1) + X ^ (3 * 1) + X ^ (4 * 1)) *
    compositionPolynomial n = _ at h
  simpa only [pow_one, mul_one] using h

end D5.S3.Combinatorics.Compositions.PrellbergFivePart
