using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Conditioning;

internal sealed class SixBitParityPhaseSpectrumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many entries of the six-bit parity target can an arbitrary affine circle trial reproduce?",
        H("The complete contrast spectrum of six-bit parity"),
        Blocks(
            Paragraph(Text("On an address x, the target is zero at even weight and z at odd weight. A trial t adds to its common origin the increments of the bits in x. Write A(t) for agreement on the 64 addresses and Z(t) for its target contrast. Define B(z) to be 64 if 2z=0, 36 if 2z is nonzero and 4z=0, and 35 otherwise.")),
            Describe.Lean(DescribeId.Create("six-bit-parity-phase-spectrum"),
                DeclarationHandle.Create("D5/S3/Observer/Conditioning/SixBitParityPhaseSpectrum.parity_fit_optimum"),
                H("The attainable maximum is 64, 36 or 35"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, F.Id("t"), Comma, Sp, F.Id("A"), Open, F.Id("t"), Close, Sp, Le, Sp,
                    F.Id("B"), Open, F.Id("Z"), Open, F.Id("t"), Close, Close, Sp, Land, Sp, Exists, Sp, F.Id("f"), Comma, Sp,
                    F.Id("Z"), Open, F.Id("f"), Close, Sp, Eq, Sp, F.Id("Z"), Open, F.Id("t"), Close, Sp, Land, Sp,
                    F.Id("A"), Open, F.Id("f"), Close, Sp, Eq, Sp, F.Id("B"), Open, F.Id("Z"), Open, F.Id("t"), Close, Close))),
                AssessedProvenance.FromRepo(), Blocks(
                    Paragraph(Text("A trial above half matches an entire edge in each bit direction. The parity digit flips on every such edge. The target phase difference is z or −z according to the orientation, so each trial increment is z or −z. Both values are zero when z=0. Subtract the signed sum of the selected unit slopes from the target parity digit to obtain an integer residual at each address. All residuals are even. Between any two addresses the residual difference has absolute value at most seven, hence at most six. In particular only the multiples 2z, 4z and 6z can affect the matches relative to a matched reference.")),
                    Paragraph(Text("At order four, matching residuals are congruent modulo four. If both 2z and 4z are nonzero, the only remaining differences are zero and possibly ±6, so agreement is bounded by the largest residual class modulo six. Enumerating 64 signed slope assignments and the integer reference range from −6 to 7 gives upper bounds 36 and 35 respectively.")),
                    Paragraph(Text("Set all increments to z. If 2z=0, zero origin matches every address. Otherwise choose origin −2z. Weights two and three contribute 15+20=35 matches. At order four weight six contributes the remaining address, giving 36."))),
                DescribeRole.Theorem))));
}
