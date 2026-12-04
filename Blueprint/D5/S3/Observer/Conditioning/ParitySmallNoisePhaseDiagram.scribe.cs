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
                H("The complete small-noise phase diagram"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("r"), Comma, Sp, F.Id("H"), Open, F.Id("r"), Close, Sp, Implies, Sp,
                    Open, F.Id("S"), Open, F.Id("r"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("r"), Close, Close,
                    Sp, Land, Sp, F.Id("L"), Open, F.Id("S"), Open, F.Id("r"), Close, Close, Sp, Eq, Sp, Num(20), F.Id("r")))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("H(r) means 0≤r<1/26 and L denotes Lebesgue length in one turn. Negating every phase negates each residual, preserving its norm. Add one half to every increment and to the target contrast. A word of weight w changes its lifted residual by (w − (w mod 2))/2 turns. This is an integer, and at w=2 it equals one full turn. The residual on the circle is unchanged. The inverse shift and reflection preserve the existence of an attaining trial. These symmetries fold the full circle into [0,1/4].")),
                    Paragraph(Text("On the folded arc up to 3/22 the third-step law says that a 36-word fit is possible exactly when x≤3r. On [3/22,1/6] a 36-word fit requires r≥max((1−4x)/10,x/4). The two terms cross at x=2/13, where their maximum reaches its minimum of 1/26. On [1/6,1/5] and [1/5,1/4], the quarter-step bounds and witnesses give the same closed condition 1/4−x≤2r. Conversely each of these neighbourhoods lies in the appropriate range of the corresponding attaining construction.")),
                    Paragraph(Text("Unfolding gives five closed intervals in [0,1], with the wrapping interval at zero split into two pieces. Their respective lengths are 3r, 4r, 6r, 4r and 3r. The pieces are pairwise disjoint for every allowed radius, and at radius zero they are five points representing four circular phases. Lebesgue additivity gives 20r."))),
                DescribeRole.Theorem))));
}
