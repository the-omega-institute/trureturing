using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class HalfTurnParityAntichainsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Near a half-turn resonance, when can the six-bit parity table gain a thirty-sixth match?",
        H("A parity obstruction on the six-bit cube"),
        Blocks(
            Paragraph(Text("The half-turn and quarter-turn laws use the same six-bit preparation and readout. A preparation p predicts the sum of a common circle offset and one increment for each active bit. Its target is zero at even weights and x turns at odd weights. A(p) counts residuals of circle norm at most r. Fold the target into the positive arc near zero. A preparation Q(x,r) uses six increments x/3 and common origin −x. Set T(x)=x/3.")),
            Describe.Lean(DescribeId.Create("half-turn-parity-antichains"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HalfTurnParityAntichains.half_turn_noise_threshold"),
                H("The sharp noise radius on a closed phase arc"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("p"), Comma, Sp,
                    F.Id("thresholdLaw"), Open, F.Id("A"), Comma, F.Id("p"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The first part of the law concerns 0 ≤ x ≤ 3/22. If A(p)≥36 then r≥T(x), and if r≥T(x) then A(Q(x,r))≥36. An adjacent estimate states that 3/22 ≤ x and r < (1−4x)/10 give A(p) ≤ 35. For any real x and r, A(p) ≤ 35 whenever 6r < ‖2x‖ and 10r < ‖4x‖, where the norm measures distance to the nearest integer. More than half of the 64 words include a pair differing only in each chosen coordinate. The two targets on this edge have opposite parity, so the measured increment is within 2r of either x or −x on the circle. Flip every negative-sign bit to put all six ideal increments in the positive direction. A flip can exchange the roles of the two parity classes globally and preserves equality of parity.")),
                    Paragraph(Text("Consider two distinct comparable retained words of the same parity after these flips. First suppose their Hamming separation h is 2 or 4. Subtracting their equal target phases leaves the ideal phase hx with norm at most 2(h+1)r: each of the h increment errors costs at most 2r, and the two endpoint residuals together cost at most 2r. If r<x/3 and x≤3/22, both hx and 1−hx exceed 2(h+1)r for h=2 and h=4. On [3/22,1/5] the two chord norms are 2x and 1−4x. Their radius bounds meet at x=3/22, and (1−4x)/10 is the smaller bound thereafter. On [1/5,1/4] the same formulas continue, and beyond one quarter the linear bound selects only negative radii, which retain no words. Throughout 0 ≤ x ≤ 1/4, the integers 0 and 1 include a nearest translate for both 2x and 4x. This contradicts retention of the pair.")),
                    Paragraph(Text("The integer comparison gives a second sufficient radius. On 3/22 ≤ x ≤ 1/5 the four distances of x, 2x, 3x and 4x to the integers are all at least x. For 0 ≤ r < x/8 an integer fit dominates the noisy score. Installing that integer fit at contrast 1/5 and radius zero transports all its exact hits into the shared quarter-turn experiment. The previously established quarter-turn threshold on [1/5,2/7] is |4x−1|/8, which excludes 36 hits in that reference experiment. The two sufficient radius bounds give r < max((1−4x)/10,x/8). Their intersection is x=4/21, so r < 1/42 suffices throughout [3/22,1/5]. At x=1/5 the existing quarter-turn fit first reaches 36 at r=1/40.")),
                    Paragraph(Text("For any x and nonnegative r, take origin −2x and all six increments equal to x. Every word of weight two or three then has zero residual, giving at least 15+20=35 hits. This fit attains a score of exactly 35 wherever one of the upper bounds applies to those parameters.")),
                    Paragraph(Text("Comparable odd ranks differ by at most four, so the retained odd sets form an antichain. For the even sets the only additional possible inclusion runs from the empty word to the full word. If the empty word is retained, no intermediate even rank can be retained and the even count is at most two. Otherwise the even sets also form an antichain. In the permutation-chain bound each retained word of weight j contributes 1/binomial(6,j). The largest even coefficient is 15 and the largest odd coefficient is 20, so at most 35 words remain. At the threshold, words of weights 2, 4 and 5 have residuals −x/3, x/3 and −x/3 for Q(x,r). Their counts 15, 15 and 6 attain the required 36. Translating each increment and the target by one half preserves every address residual because its weight minus its parity is even. Negating all phases also preserves its norm. These symmetries give the interpretation of the folded arc around zero and one half."))),
                DescribeRole.Theorem))));
}
