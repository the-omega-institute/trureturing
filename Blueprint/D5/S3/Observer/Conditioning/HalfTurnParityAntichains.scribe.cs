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
                    Paragraph(Text("Associate to each retained word its target parity minus the sum of its chosen signs. Each active coordinate contributes an odd integer, so every label is even. Between words that differ in at most three coordinates, the label difference has absolute value at most four. Its only nonzero possibilities are −4, −2, 2 and 4. The two endpoint residuals and the three increment errors cost at most 8r. Thus 8r < min(‖2x‖,‖4x‖) forces equal labels on every such pair. Strict-majority connectivity extends equality to all retained words. These labels give a single exact integer intercept. Installing this integer fit at contrast one fifth and zero radius carries its hits into the quarter-turn trial, where the exact threshold excludes 36.")),
                    Paragraph(Text("On [3/22,1/5], combine this exclusion with the antichain bound. The resulting cap of 35 holds below max((1−4x)/10, min(2x,1−4x)/8). Across the entire interval, 2x and 1−4x are each at least one fifth, giving the uniform cap r < 1/40. At x=1/5 the quarter-step fit hits exactly 36 at r=1/40, so no larger uniform radius works. On [1/6,1/5] the smaller chord is 1−4x. The quarter-step fit attains (1−4x)/8 there on weights two, three and six, giving the exact onset at every phase of that subarc.")),
                    Paragraph(Text("For any x and nonnegative r, take origin −2x and all six increments equal to x. Every word of weight two or three then has zero residual, giving at least 15+20=35 hits. This fit attains a score of exactly 35 wherever one of the upper bounds applies to those parameters.")),
                    Paragraph(Text("Comparable odd ranks differ by at most four, so the retained odd sets form an antichain. For the even sets the only additional possible inclusion runs from the empty word to the full word. If the empty word is retained, no intermediate even rank can be retained and the even count is at most two. Otherwise the even sets also form an antichain. In the permutation-chain bound each retained word of weight j contributes 1/binomial(6,j). The largest even coefficient is 15 and the largest odd coefficient is 20, so at most 35 words remain. At the threshold, words of weights 2, 4 and 5 have residuals −x/3, x/3 and −x/3 for Q(x,r). Their counts 15, 15 and 6 attain the required 36. Translating each increment and the target by one half preserves every address residual because its weight minus its parity is even. Negating all phases also preserves its norm. These symmetries give the interpretation of the folded arc around zero and one half."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sign-steps"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HalfTurnParityAntichains.sign_steps"),
                H("Signed increments from retained edges"),
                StatementSource.FromAuthor(Disp(Seq(Num(32), Sp, Lt, Sp, F.Id("A"), Open, F.Id("p"), Close,
                    Sp, Implies, Sp, F.Id("signedSteps"), Open, F.Id("p"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("When more than 32 words are retained, each coordinate has an edge with both endpoints retained. Its two parity targets differ by x or −x. Subtracting the endpoint residuals places that coordinate increment within circle distance 2r of one of these signed contrasts."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orient-parity"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HalfTurnParityAntichains.orient_parity"),
                H("Parity under coordinate reversal"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("parity"), Open, F.Id("flip"), Open, F.Id("s"), Comma,
                    F.Id("w"), Close, Close, Sp, Eq, Sp, F.Id("parity"), Open, F.Id("sumOfWeights"), Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Flip the coordinates of w in a mask s by forming the symmetric difference. Its cardinality differs from the sum of the two cardinalities by twice their overlap, giving the same parity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reaches"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HalfTurnParityAntichains.reaches"),
                H("The third-step witness on the circle"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("stepNorm"), Open, F.Id("d"), Close, Sp, Le,
                    Sp, F.Id("r"), Sp, Implies, Sp, Num(36), Sp, Le, Sp, F.Id("A"), Open,
                    F.Id("Q"), Open, F.Id("d"), Comma, F.Id("r"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("For any real contrast d, choose the common increment d/3 and origin −d. All words of weights two, four and five have residual d/3 or −d/3. Their shared circle norm is the step norm. When this norm is at most r, these three layers contribute 15+15+6=36 matches."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("split-size"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/HalfTurnParityAntichains.split_size"),
                H("A sharp bound for two parity classes"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("H"), Open, F.Id("F"), Close,
                    Sp, Implies, Sp, F.Id("card"), Open, F.Id("F"), Close, Sp, Le, Sp, Num(35)))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("Here F is a family of subsets of six coordinates. H(F) excludes a proper inclusion of equal parity with rank difference less than six. The odd members form an antichain of size at most twenty. The even members contribute at most fifteen by the permutation-chain bound. If they include the empty set, only the full set can accompany it. The union of ranks two and three attains thirty-five."))),
                DescribeRole.Theorem))));
}
