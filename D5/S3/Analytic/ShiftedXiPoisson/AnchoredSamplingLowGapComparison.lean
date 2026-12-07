/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Order.Monotone.Union]
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison.gap_strictAntiOn_all_positive; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingLowGapComparison.rows_verified
   digest: The attained normalized quadratic gap strictly decreases at all positive scales up to one. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingLowGapComparison

open Set
open AnchoredSamplingIntermediateGapComparison (Row chainCheck chain_append chain_comparison gap_strictAntiOn_from_three_quarters)
open AnchoredSamplingUniqueness (normalizedCost)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient)

private def batch0 : List Row := [
  ⟨0, 400, 666654, 666740, 5648, 5899⟩,
  ⟨400, 800, 666715, 666800, 5648, 5899⟩,
  ⟨800, 1200, 666775, 666861, 5649, 5900⟩,
  ⟨1200, 1600, 666836, 666922, 5649, 5900⟩,
  ⟨1600, 2000, 666897, 666984, 5649, 5900⟩,
  ⟨2000, 2400, 666959, 667046, 5649, 5900⟩,
  ⟨2400, 2800, 667021, 667108, 5649, 5900⟩,
  ⟨2800, 3200, 667083, 667170, 5650, 5901⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified0 : chainCheck 3200 0 batch0 = true := by decide +kernel

private def batch1 : List Row := [
  ⟨3200, 3600, 667145, 667233, 5650, 5901⟩,
  ⟨3600, 4000, 667207, 667295, 5650, 5901⟩,
  ⟨4000, 4400, 667270, 667359, 5650, 5901⟩,
  ⟨4400, 4800, 667333, 667422, 5651, 5902⟩,
  ⟨4800, 5200, 667397, 667486, 5651, 5902⟩,
  ⟨5200, 5600, 667460, 667550, 5651, 5902⟩,
  ⟨5600, 6000, 667524, 667614, 5651, 5902⟩,
  ⟨6000, 6400, 667589, 667678, 5652, 5903⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified1 : chainCheck 6400 3200 batch1 = true := by decide +kernel

private def batch2 : List Row := [
  ⟨6400, 6800, 667653, 667743, 5652, 5903⟩,
  ⟨6800, 7200, 667718, 667808, 5652, 5903⟩,
  ⟨7200, 7600, 667783, 667874, 5652, 5903⟩,
  ⟨7600, 8000, 667848, 667939, 5652, 5903⟩,
  ⟨8000, 8400, 667914, 668005, 5653, 5904⟩,
  ⟨8400, 8800, 667980, 668072, 5653, 5904⟩,
  ⟨8800, 9200, 668046, 668138, 5653, 5904⟩,
  ⟨9200, 9600, 668113, 668205, 5653, 5904⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified2 : chainCheck 9600 6400 batch2 = true := by decide +kernel

private def batch3 : List Row := [
  ⟨9600, 10000, 668180, 668273, 5654, 5905⟩,
  ⟨10000, 10400, 668247, 668340, 5654, 5905⟩,
  ⟨10400, 10800, 668315, 668408, 5654, 5905⟩,
  ⟨10800, 11200, 668383, 668476, 5654, 5905⟩,
  ⟨11200, 11600, 668451, 668545, 5655, 5906⟩,
  ⟨11600, 12000, 668519, 668613, 5655, 5906⟩,
  ⟨12000, 12400, 668588, 668682, 5655, 5906⟩,
  ⟨12400, 12800, 668657, 668752, 5655, 5906⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified3 : chainCheck 12800 9600 batch3 = true := by decide +kernel

private def batch4 : List Row := [
  ⟨12800, 13200, 668727, 668822, 5655, 5906⟩,
  ⟨13200, 13600, 668796, 668892, 5656, 5907⟩,
  ⟨13600, 14000, 668866, 668962, 5656, 5907⟩,
  ⟨14000, 14400, 668937, 669033, 5656, 5907⟩,
  ⟨14400, 14800, 669008, 669104, 5656, 5907⟩,
  ⟨14800, 15200, 669079, 669176, 5657, 5908⟩,
  ⟨15200, 15600, 669150, 669247, 5657, 5908⟩,
  ⟨15600, 16000, 669222, 669319, 5657, 5908⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified4 : chainCheck 16000 12800 batch4 = true := by decide +kernel

private def batch5 : List Row := [
  ⟨16000, 16400, 669294, 669392, 5657, 5908⟩,
  ⟨16400, 16800, 669366, 669465, 5658, 5909⟩,
  ⟨16800, 17200, 669439, 669538, 5658, 5909⟩,
  ⟨17200, 17600, 669512, 669611, 5658, 5909⟩,
  ⟨17600, 18000, 669586, 669685, 5658, 5909⟩,
  ⟨18000, 18400, 669660, 669759, 5659, 5910⟩,
  ⟨18400, 18800, 669734, 669834, 5659, 5910⟩,
  ⟨18800, 19200, 669809, 669909, 5659, 5910⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified5 : chainCheck 19200 16000 batch5 = true := by decide +kernel

private def batch6 : List Row := [
  ⟨19200, 19600, 669884, 669984, 5659, 5910⟩,
  ⟨19600, 20000, 669959, 670060, 5659, 5910⟩,
  ⟨20000, 20400, 670035, 670136, 5660, 5911⟩,
  ⟨20400, 20800, 670111, 670213, 5660, 5911⟩,
  ⟨20800, 21200, 670187, 670289, 5660, 5911⟩,
  ⟨21200, 21600, 670264, 670367, 5660, 5911⟩,
  ⟨21600, 22000, 670341, 670444, 5661, 5912⟩,
  ⟨22000, 22400, 670419, 670522, 5661, 5912⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified6 : chainCheck 22400 19200 batch6 = true := by decide +kernel

private def batch7 : List Row := [
  ⟨22400, 22800, 670497, 670601, 5661, 5912⟩,
  ⟨22800, 23200, 670575, 670679, 5661, 5912⟩,
  ⟨23200, 23600, 670654, 670758, 5662, 5913⟩,
  ⟨23600, 24000, 670733, 670838, 5662, 5913⟩,
  ⟨24000, 24400, 670812, 670918, 5662, 5913⟩,
  ⟨24400, 24800, 670892, 670998, 5662, 5913⟩,
  ⟨24800, 25200, 670973, 671079, 5663, 5914⟩,
  ⟨25200, 25600, 671054, 671160, 5663, 5914⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified7 : chainCheck 25600 22400 batch7 = true := by decide +kernel

private def batch8 : List Row := [
  ⟨25600, 26000, 671135, 671242, 5663, 5914⟩,
  ⟨26000, 26400, 671216, 671324, 5663, 5914⟩,
  ⟨26400, 26800, 671298, 671406, 5664, 5915⟩,
  ⟨26800, 27200, 671381, 671489, 5664, 5915⟩,
  ⟨27200, 27600, 671464, 671573, 5664, 5915⟩,
  ⟨27600, 28000, 671547, 671656, 5664, 5915⟩,
  ⟨28000, 28400, 671631, 671741, 5665, 5916⟩,
  ⟨28400, 28800, 671715, 671825, 5665, 5916⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified8 : chainCheck 28800 25600 batch8 = true := by decide +kernel

private def batch9 : List Row := [
  ⟨28800, 29200, 671800, 671910, 5665, 5916⟩,
  ⟨29200, 29600, 671885, 671996, 5665, 5916⟩,
  ⟨29600, 30000, 671970, 672082, 5666, 5917⟩,
  ⟨30000, 30400, 672056, 672168, 5666, 5917⟩,
  ⟨30400, 30800, 672143, 672255, 5666, 5917⟩,
  ⟨30800, 31000, 672236, 672293, 5731, 5852⟩,
  ⟨31000, 31200, 672279, 672336, 5731, 5852⟩,
  ⟨31200, 31600, 672317, 672430, 5667, 5918⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified9 : chainCheck 31600 28800 batch9 = true := by decide +kernel

private def batch10 : List Row := [
  ⟨31600, 31800, 672411, 672468, 5732, 5853⟩,
  ⟨31800, 32000, 672455, 672513, 5732, 5853⟩,
  ⟨32000, 32200, 672499, 672557, 5732, 5853⟩,
  ⟨32200, 32400, 672544, 672601, 5732, 5853⟩,
  ⟨32400, 32600, 672588, 672646, 5732, 5853⟩,
  ⟨32600, 32800, 672633, 672691, 5732, 5853⟩,
  ⟨32800, 33000, 672677, 672735, 5733, 5854⟩,
  ⟨33000, 33200, 672722, 672780, 5733, 5854⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified10 : chainCheck 33200 31600 batch10 = true := by decide +kernel

private def batch11 : List Row := [
  ⟨33200, 33400, 672767, 672825, 5733, 5854⟩,
  ⟨33400, 33600, 672812, 672871, 5733, 5854⟩,
  ⟨33600, 33800, 672857, 672916, 5733, 5854⟩,
  ⟨33800, 34000, 672903, 672961, 5733, 5854⟩,
  ⟨34000, 34200, 672948, 673007, 5733, 5854⟩,
  ⟨34200, 34400, 672994, 673053, 5733, 5854⟩,
  ⟨34400, 34600, 673039, 673098, 5734, 5855⟩,
  ⟨34600, 34800, 673085, 673144, 5734, 5855⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified11 : chainCheck 34800 33200 batch11 = true := by decide +kernel

private def batch12 : List Row := [
  ⟨34800, 35000, 673131, 673190, 5734, 5855⟩,
  ⟨35000, 35200, 673177, 673237, 5734, 5855⟩,
  ⟨35200, 35400, 673223, 673283, 5734, 5855⟩,
  ⟨35400, 35600, 673270, 673329, 5734, 5855⟩,
  ⟨35600, 35800, 673316, 673376, 5734, 5855⟩,
  ⟨35800, 36000, 673363, 673423, 5735, 5856⟩,
  ⟨36000, 36200, 673409, 673470, 5735, 5856⟩,
  ⟨36200, 36400, 673456, 673517, 5735, 5856⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified12 : chainCheck 36400 34800 batch12 = true := by decide +kernel

private def batch13 : List Row := [
  ⟨36400, 36600, 673503, 673564, 5735, 5856⟩,
  ⟨36600, 36800, 673550, 673611, 5735, 5856⟩,
  ⟨36800, 37000, 673597, 673658, 5735, 5856⟩,
  ⟨37000, 37200, 673645, 673706, 5735, 5856⟩,
  ⟨37200, 37400, 673692, 673753, 5735, 5856⟩,
  ⟨37400, 37600, 673740, 673801, 5736, 5857⟩,
  ⟨37600, 37800, 673788, 673849, 5736, 5857⟩,
  ⟨37800, 38000, 673836, 673897, 5736, 5857⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified13 : chainCheck 38000 36400 batch13 = true := by decide +kernel

private def batch14 : List Row := [
  ⟨38000, 38200, 673884, 673945, 5736, 5857⟩,
  ⟨38200, 38400, 673932, 673994, 5736, 5857⟩,
  ⟨38400, 38600, 673980, 674042, 5736, 5857⟩,
  ⟨38600, 38800, 674029, 674091, 5736, 5857⟩,
  ⟨38800, 39000, 674077, 674139, 5736, 5857⟩,
  ⟨39000, 39200, 674126, 674188, 5737, 5858⟩,
  ⟨39200, 39400, 674175, 674237, 5737, 5858⟩,
  ⟨39400, 39600, 674224, 674286, 5737, 5858⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified14 : chainCheck 39600 38000 batch14 = true := by decide +kernel

private def batch15 : List Row := [
  ⟨39600, 39800, 674273, 674336, 5737, 5858⟩,
  ⟨39800, 40000, 674322, 674385, 5737, 5858⟩,
  ⟨40000, 40200, 674372, 674435, 5737, 5858⟩,
  ⟨40200, 40400, 674421, 674484, 5737, 5858⟩,
  ⟨40400, 40600, 674471, 674534, 5738, 5859⟩,
  ⟨40600, 40800, 674521, 674584, 5738, 5859⟩,
  ⟨40800, 41000, 674571, 674634, 5738, 5859⟩,
  ⟨41000, 41200, 674621, 674685, 5738, 5859⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified15 : chainCheck 41200 39600 batch15 = true := by decide +kernel

private def batch16 : List Row := [
  ⟨41200, 41400, 674671, 674735, 5738, 5859⟩,
  ⟨41400, 41600, 674722, 674786, 5738, 5859⟩,
  ⟨41600, 41800, 674772, 674837, 5738, 5859⟩,
  ⟨41800, 42000, 674823, 674887, 5738, 5859⟩,
  ⟨42000, 42200, 674874, 674939, 5739, 5860⟩,
  ⟨42200, 42400, 674925, 674990, 5739, 5860⟩,
  ⟨42400, 42600, 674976, 675041, 5739, 5860⟩,
  ⟨42600, 42800, 675028, 675093, 5739, 5860⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified16 : chainCheck 42800 41200 batch16 = true := by decide +kernel

private def batch17 : List Row := [
  ⟨42800, 43000, 675079, 675144, 5739, 5860⟩,
  ⟨43000, 43200, 675131, 675196, 5739, 5860⟩,
  ⟨43200, 43400, 675183, 675248, 5739, 5860⟩,
  ⟨43400, 43600, 675235, 675300, 5740, 5861⟩,
  ⟨43600, 43800, 675287, 675352, 5740, 5861⟩,
  ⟨43800, 44000, 675339, 675405, 5740, 5861⟩,
  ⟨44000, 44200, 675391, 675457, 5740, 5861⟩,
  ⟨44200, 44400, 675444, 675510, 5740, 5861⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified17 : chainCheck 44400 42800 batch17 = true := by decide +kernel

private def batch18 : List Row := [
  ⟨44400, 44600, 675497, 675563, 5740, 5861⟩,
  ⟨44600, 44800, 675550, 675616, 5740, 5861⟩,
  ⟨44800, 45000, 675603, 675669, 5741, 5862⟩,
  ⟨45000, 45200, 675656, 675723, 5741, 5862⟩,
  ⟨45200, 45400, 675709, 675776, 5741, 5862⟩,
  ⟨45400, 45600, 675763, 675830, 5741, 5862⟩,
  ⟨45600, 45800, 675817, 675884, 5741, 5862⟩,
  ⟨45800, 46000, 675870, 675938, 5741, 5862⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified18 : chainCheck 46000 44400 batch18 = true := by decide +kernel

private def batch19 : List Row := [
  ⟨46000, 46200, 675924, 675992, 5741, 5862⟩,
  ⟨46200, 46400, 675979, 676047, 5742, 5863⟩,
  ⟨46400, 46600, 676033, 676101, 5742, 5863⟩,
  ⟨46600, 46800, 676088, 676156, 5742, 5863⟩,
  ⟨46800, 47000, 676142, 676211, 5742, 5863⟩,
  ⟨47000, 47200, 676197, 676266, 5742, 5863⟩,
  ⟨47200, 47400, 676252, 676321, 5742, 5863⟩,
  ⟨47400, 47600, 676307, 676376, 5742, 5863⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified19 : chainCheck 47600 46000 batch19 = true := by decide +kernel

private def batch20 : List Row := [
  ⟨47600, 47800, 676363, 676432, 5743, 5864⟩,
  ⟨47800, 48000, 676418, 676488, 5743, 5864⟩,
  ⟨48000, 48200, 676474, 676544, 5743, 5864⟩,
  ⟨48200, 48400, 676530, 676600, 5723, 5884⟩,
  ⟨48400, 48600, 676586, 676656, 5723, 5884⟩,
  ⟨48600, 48800, 676642, 676712, 5723, 5884⟩,
  ⟨48800, 49000, 676699, 676769, 5723, 5884⟩,
  ⟨49000, 49200, 676755, 676826, 5744, 5865⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified20 : chainCheck 49200 47600 batch20 = true := by decide +kernel

private def batch21 : List Row := [
  ⟨49200, 49400, 676812, 676883, 5724, 5885⟩,
  ⟨49400, 49600, 676869, 676940, 5724, 5885⟩,
  ⟨49600, 49800, 676926, 676997, 5724, 5885⟩,
  ⟨49800, 50000, 676984, 677055, 5724, 5885⟩,
  ⟨50000, 50200, 677041, 677113, 5724, 5885⟩,
  ⟨50200, 50400, 677099, 677170, 5724, 5885⟩,
  ⟨50400, 50600, 677157, 677229, 5725, 5886⟩,
  ⟨50600, 50800, 677215, 677287, 5725, 5886⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified21 : chainCheck 50800 49200 batch21 = true := by decide +kernel

private def batch22 : List Row := [
  ⟨50800, 51000, 677273, 677345, 5725, 5886⟩,
  ⟨51000, 51200, 677332, 677404, 5725, 5886⟩,
  ⟨51200, 51400, 677390, 677463, 5725, 5886⟩,
  ⟨51400, 51600, 677449, 677522, 5725, 5886⟩,
  ⟨51600, 51800, 677508, 677581, 5725, 5886⟩,
  ⟨51800, 52000, 677567, 677640, 5726, 5887⟩,
  ⟨52000, 52200, 677627, 677700, 5726, 5887⟩,
  ⟨52200, 52400, 677686, 677760, 5726, 5887⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified22 : chainCheck 52400 50800 batch22 = true := by decide +kernel

private def batch23 : List Row := [
  ⟨52400, 52600, 677746, 677820, 5726, 5887⟩,
  ⟨52600, 52800, 677806, 677880, 5726, 5887⟩,
  ⟨52800, 53000, 677866, 677940, 5726, 5887⟩,
  ⟨53000, 53200, 677927, 678001, 5726, 5887⟩,
  ⟨53200, 53400, 677987, 678062, 5727, 5888⟩,
  ⟨53400, 53600, 678048, 678123, 5727, 5888⟩,
  ⟨53600, 53800, 678109, 678184, 5727, 5888⟩,
  ⟨53800, 54000, 678170, 678245, 5727, 5888⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified23 : chainCheck 54000 52400 batch23 = true := by decide +kernel

private def batch24 : List Row := [
  ⟨54000, 54200, 678232, 678307, 5727, 5888⟩,
  ⟨54200, 54400, 678293, 678369, 5727, 5888⟩,
  ⟨54400, 54600, 678355, 678431, 5728, 5889⟩,
  ⟨54600, 54800, 678417, 678493, 5728, 5889⟩,
  ⟨54800, 55000, 678479, 678555, 5728, 5889⟩,
  ⟨55000, 55200, 678542, 678618, 5728, 5889⟩,
  ⟨55200, 55400, 678604, 678681, 5728, 5889⟩,
  ⟨55400, 55600, 678667, 678744, 5728, 5889⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified24 : chainCheck 55600 54000 batch24 = true := by decide +kernel

private def batch25 : List Row := [
  ⟨55600, 55800, 678730, 678807, 5728, 5889⟩,
  ⟨55800, 56000, 678794, 678871, 5729, 5890⟩,
  ⟨56000, 56200, 678857, 678934, 5729, 5890⟩,
  ⟨56200, 56400, 678921, 678998, 5729, 5890⟩,
  ⟨56400, 56600, 678985, 679063, 5729, 5890⟩,
  ⟨56600, 56800, 679049, 679127, 5729, 5890⟩,
  ⟨56800, 57000, 679113, 679191, 5729, 5890⟩,
  ⟨57000, 57200, 679178, 679256, 5730, 5891⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified25 : chainCheck 57200 55600 batch25 = true := by decide +kernel

private def batch26 : List Row := [
  ⟨57200, 57400, 679243, 679321, 5730, 5891⟩,
  ⟨57400, 57600, 679308, 679387, 5730, 5891⟩,
  ⟨57600, 57800, 679373, 679452, 5730, 5891⟩,
  ⟨57800, 58000, 679438, 679518, 5730, 5891⟩,
  ⟨58000, 58200, 679504, 679584, 5730, 5891⟩,
  ⟨58200, 58400, 679570, 679650, 5731, 5892⟩,
  ⟨58400, 58600, 679636, 679716, 5731, 5892⟩,
  ⟨58600, 58800, 679703, 679783, 5731, 5892⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified26 : chainCheck 58800 57200 batch26 = true := by decide +kernel

private def batch27 : List Row := [
  ⟨58800, 59000, 679769, 679850, 5731, 5892⟩,
  ⟨59000, 59200, 679836, 679917, 5731, 5892⟩,
  ⟨59200, 59400, 679903, 679984, 5731, 5892⟩,
  ⟨59400, 59600, 679971, 680052, 5732, 5893⟩,
  ⟨59600, 59800, 680038, 680120, 5732, 5893⟩,
  ⟨59800, 60000, 680106, 680188, 5732, 5893⟩,
  ⟨60000, 60200, 680174, 680256, 5732, 5893⟩,
  ⟨60200, 60400, 680242, 680325, 5732, 5893⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified27 : chainCheck 60400 58800 batch27 = true := by decide +kernel

private def batch28 : List Row := [
  ⟨60400, 60600, 680311, 680393, 5732, 5893⟩,
  ⟨60600, 60800, 680380, 680463, 5733, 5894⟩,
  ⟨60800, 61000, 680449, 680532, 5733, 5894⟩,
  ⟨61000, 61200, 680518, 680601, 5733, 5894⟩,
  ⟨61200, 61400, 680588, 680671, 5733, 5894⟩,
  ⟨61400, 61600, 680658, 680741, 5733, 5894⟩,
  ⟨61600, 61800, 680728, 680812, 5733, 5894⟩,
  ⟨61800, 62000, 680798, 680882, 5734, 5895⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified28 : chainCheck 62000 60400 batch28 = true := by decide +kernel

private def batch29 : List Row := [
  ⟨62000, 62200, 680868, 680953, 5734, 5895⟩,
  ⟨62200, 62400, 680939, 681024, 5734, 5895⟩,
  ⟨62400, 62600, 681010, 681095, 5734, 5895⟩,
  ⟨62600, 62800, 681082, 681167, 5734, 5895⟩,
  ⟨62800, 63000, 681153, 681239, 5734, 5895⟩,
  ⟨63000, 63200, 681225, 681311, 5735, 5896⟩,
  ⟨63200, 63400, 681297, 681384, 5735, 5896⟩,
  ⟨63400, 63600, 681370, 681456, 5735, 5896⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified29 : chainCheck 63600 62000 batch29 = true := by decide +kernel

private def batch30 : List Row := [
  ⟨63600, 63800, 681443, 681529, 5735, 5896⟩,
  ⟨63800, 64000, 681515, 681602, 5735, 5896⟩,
  ⟨64000, 64200, 681589, 681676, 5736, 5897⟩,
  ⟨64200, 64400, 681662, 681750, 5736, 5897⟩,
  ⟨64400, 64600, 681736, 681824, 5736, 5897⟩,
  ⟨64600, 64800, 681810, 681898, 5736, 5897⟩,
  ⟨64800, 65000, 681884, 681973, 5736, 5897⟩,
  ⟨65000, 65200, 681959, 682048, 5736, 5897⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified30 : chainCheck 65200 63600 batch30 = true := by decide +kernel

private def batch31 : List Row := [
  ⟨65200, 65400, 682034, 682123, 5737, 5898⟩,
  ⟨65400, 65600, 682109, 682198, 5737, 5898⟩,
  ⟨65600, 65800, 682185, 682274, 5737, 5898⟩,
  ⟨65800, 66000, 682260, 682350, 5737, 5898⟩,
  ⟨66000, 66200, 682337, 682427, 5737, 5898⟩,
  ⟨66200, 66400, 682413, 682503, 5738, 5899⟩,
  ⟨66400, 66600, 682490, 682580, 5738, 5899⟩,
  ⟨66600, 66800, 682567, 682658, 5738, 5899⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified31 : chainCheck 66800 65200 batch31 = true := by decide +kernel

private def batch32 : List Row := [
  ⟨66800, 67000, 682644, 682735, 5738, 5899⟩,
  ⟨67000, 67200, 682721, 682813, 5738, 5899⟩,
  ⟨67200, 67400, 682799, 682891, 5738, 5899⟩,
  ⟨67400, 67600, 682877, 682970, 5739, 5900⟩,
  ⟨67600, 67800, 682956, 683048, 5739, 5900⟩,
  ⟨67800, 68000, 683035, 683128, 5739, 5900⟩,
  ⟨68000, 68200, 683114, 683207, 5739, 5900⟩,
  ⟨68200, 68400, 683193, 683287, 5739, 5900⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified32 : chainCheck 68400 66800 batch32 = true := by decide +kernel

private def batch33 : List Row := [
  ⟨68400, 68600, 683273, 683367, 5740, 5901⟩,
  ⟨68600, 68800, 683353, 683447, 5740, 5901⟩,
  ⟨68800, 69000, 683433, 683528, 5740, 5901⟩,
  ⟨69000, 69200, 683514, 683609, 5740, 5901⟩,
  ⟨69200, 69400, 683595, 683690, 5740, 5901⟩,
  ⟨69400, 69600, 683676, 683772, 5741, 5902⟩,
  ⟨69600, 69800, 683758, 683854, 5741, 5902⟩,
  ⟨69800, 70000, 683840, 683936, 5741, 5902⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified33 : chainCheck 70000 68400 batch33 = true := by decide +kernel

private def batch34 : List Row := [
  ⟨70000, 70200, 683922, 684019, 5741, 5902⟩,
  ⟨70200, 70400, 684005, 684102, 5741, 5902⟩,
  ⟨70400, 70600, 684088, 684185, 5742, 5903⟩,
  ⟨70600, 70800, 684172, 684269, 5742, 5903⟩,
  ⟨70800, 71000, 684255, 684353, 5742, 5903⟩,
  ⟨71000, 71200, 684339, 684438, 5742, 5903⟩,
  ⟨71200, 71400, 684424, 684522, 5743, 5904⟩,
  ⟨71400, 71600, 684508, 684607, 5743, 5904⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified34 : chainCheck 71600 70000 batch34 = true := by decide +kernel

private def batch35 : List Row := [
  ⟨71600, 71800, 684594, 684693, 5743, 5904⟩,
  ⟨71800, 72000, 684679, 684779, 5743, 5904⟩,
  ⟨72000, 72200, 684765, 684865, 5743, 5904⟩,
  ⟨72200, 72400, 684851, 684951, 5744, 5905⟩,
  ⟨72400, 72600, 684938, 685038, 5744, 5905⟩,
  ⟨72600, 72800, 685025, 685126, 5744, 5905⟩,
  ⟨72800, 73000, 685112, 685213, 5744, 5905⟩,
  ⟨73000, 73200, 685199, 685301, 5744, 5905⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified35 : chainCheck 73200 71600 batch35 = true := by decide +kernel

private def batch36 : List Row := [
  ⟨73200, 73400, 685287, 685390, 5745, 5906⟩,
  ⟨73400, 73600, 685376, 685479, 5745, 5906⟩,
  ⟨73600, 73800, 685465, 685568, 5745, 5906⟩,
  ⟨73800, 74000, 685554, 685657, 5745, 5906⟩,
  ⟨74000, 74200, 685643, 685747, 5746, 5907⟩,
  ⟨74200, 74400, 685733, 685838, 5746, 5907⟩,
  ⟨74400, 74600, 685824, 685928, 5746, 5907⟩,
  ⟨74600, 74800, 685914, 686019, 5746, 5907⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified36 : chainCheck 74800 73200 batch36 = true := by decide +kernel

private def batch37 : List Row := [
  ⟨74800, 75000, 686006, 686111, 5747, 5908⟩,
  ⟨75000, 75200, 686097, 686203, 5747, 5908⟩,
  ⟨75200, 75400, 686189, 686295, 5747, 5908⟩,
  ⟨75400, 75600, 686281, 686388, 5747, 5908⟩,
  ⟨75600, 75800, 686374, 686481, 5747, 5908⟩,
  ⟨75800, 76000, 686467, 686575, 5748, 5909⟩,
  ⟨76000, 76200, 686561, 686669, 5748, 5909⟩,
  ⟨76200, 76400, 686655, 686763, 5748, 5909⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified37 : chainCheck 76400 74800 batch37 = true := by decide +kernel

private def batch38 : List Row := [
  ⟨76400, 76600, 686749, 686858, 5748, 5909⟩,
  ⟨76600, 76800, 686844, 686953, 5749, 5910⟩,
]
set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem verified38 : chainCheck 76800 76400 batch38 = true := by decide +kernel

private def rows : List Row := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 ++ batch11 ++ batch12 ++ batch13 ++ batch14 ++ batch15 ++ batch16 ++ batch17 ++ batch18 ++ batch19 ++ batch20 ++ batch21 ++ batch22 ++ batch23 ++ batch24 ++ batch25 ++ batch26 ++ batch27 ++ batch28 ++ batch29 ++ batch30 ++ batch31 ++ batch32 ++ batch33 ++ batch34 ++ batch35 ++ batch36 ++ batch37 ++ batch38
private theorem rows_verified : chainCheck 76800 0 rows = true := by
  unfold rows
  exact (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append (chain_append verified0 verified1) verified2) verified3) verified4) verified5) verified6) verified7) verified8) verified9) verified10) verified11) verified12) verified13) verified14) verified15) verified16) verified17) verified18) verified19) verified20) verified21) verified22) verified23) verified24) verified25) verified26) verified27) verified28) verified29) verified30) verified31) verified32) verified33) verified34) verified35) verified36) verified37) verified38)

/-- The attained normalized quadratic-gap coefficient decreases strictly at all positive scales. -/
theorem gap_strictAntiOn_all_positive :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      StrictAntiOn (fun t => quadraticGapQuotient (profile t) (a t) (b t)) (Ioc 0 1) := by
  dsimp only
  intro a b ha hb
  have h := chain_comparison rows_verified ha hb
  have hlow : StrictAntiOn (fun t => quadraticGapQuotient (normalizedCost t) (a t) (b t))
      (Ioc (0:ℝ) (3/4)) := by
    apply h.mono
    intro x hx
    norm_num at ⊢
    exact ⟨⟨hx.1.le,hx.2⟩,hx.1⟩
  have hhigh := gap_strictAntiOn_from_three_quarters a b ha hb
  rw [← Ioc_union_Icc_eq_Ioc (by norm_num : (0:ℝ)<3/4) (by norm_num : (3/4:ℝ)≤1)]
  exact hlow.union hhigh
    ⟨⟨by norm_num,le_rfl⟩,fun _ hx => hx.2⟩
    ⟨⟨le_rfl,by norm_num⟩,fun _ hx => hx.1⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingLowGapComparison
