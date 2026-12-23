using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class ParitySmallNoisePhaseDiagramDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which circle contrasts allow at least 36 noisy matches with the six-bit parity table?",
        H("Four neighbourhoods of successful contrasts"),
        Blocks(
            Paragraph(Text("Take a preparation with any circle-valued offset and six independent increments. A word of even weight has target phase zero and a word of odd weight has target x turns. For radius r let S(r) be the set of x in the closed unit interval for which at least 36 words can be matched with circle error at most r. Write B(r) for the closed 3r-neighbourhoods of zero and one half together with the closed 2r-neighbourhoods of one quarter and three quarters, using circular distance between the phases.")),
            Describe.Lean(DescribeId.Create("parity-small-noise-phase-diagram"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/ParitySmallNoisePhaseDiagram.parity_phase_diagram"),
                H("The six-bit parity phase diagram at every radius"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("r"), Comma, Sp,
                    Open, F.Id("S"), Open, F.Id("r"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("r"), Close, Close,
                    Sp, Land, Sp, F.Id("L"), Open, F.Id("S"), Open, F.Id("r"), Close, Close, Sp, Eq, Sp, F.Id("min"), Open, Num(1), Comma, F.Id("max"), Open, Num(0), Comma, Num(20), F.Id("r"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("The radius r ranges over the real numbers. An error window of negative radius is empty. L denotes Lebesgue length in one turn. Negating every phase negates each residual, preserving its norm. Add one half to every increment and to the target contrast. A word of weight w changes its lifted residual by (w − (w mod 2))/2 turns. This is an integer, and at w=2 it equals one full turn. The residual on the circle is unchanged. The inverse shift and reflection preserve the existence of an attaining trial. These symmetries fold the full circle into [0,1/4].")),
                    Paragraph(Text("On the folded arc, the third-step witness from the half-turn law fits all words of weights 2, 4 and 5 once x≤3r, since the circle distance of x/3 from zero is at most x/3. A quarter-turn increment fits weights 2, 3 and 6 once 1/4−x≤2r. Each family contains 36 words. Outside both bands, 36 matches give a retained edge along every coordinate. The signed-step bound permits axis reversals that place a real representative of each increment in [x−2r,x+2r]. Flipping a mask adds its parity to that of each word. A parity antichain count then forces two retained comparable words differing in two or four coordinates. Two increments sum too far from an integer. In the four-coordinate case their sum must reach 1−2r.")),
                    Paragraph(Text("Fix the other two coordinate bits and group words by the number of chosen coordinates among those four. Ranks differing by two or three cannot both occur among the matches. Each of the four groups therefore contributes at most ten matches. The group containing the two comparable words includes both extreme ranks and contributes at most two. This gives at most 32 matches under the four-coordinate hypothesis, contradicting the required 36.")),
                    Paragraph(Text("The third-step witness uses offset −x and all six increments x/3. The quarter-step witness uses offset x/2 − 5/8 and six increments of one quarter turn.")),
                    Paragraph(Text("Unfolding gives five intervals because the band centred at zero wraps around the turn. For 0≤r<1/20 their lengths are 3r, 4r, 6r, 4r and 3r, with adjacent gaps of 1/4−5r. At r=1/20 these gaps close, so the bands cover the full turn at that radius and every larger radius. At zero radius 0 and 1 represent the same phase, so the five points represent four distinct circular phases."))),
                DescribeRole.Theorem))));
}
