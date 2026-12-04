using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.HollomSwap;

internal sealed class HollomSwapDeficitCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/HollomSwap/DeficitCounting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deficit-colour incidence in balanced hosts", H("Deficit-colour incidence in balanced hosts"),
        Blocks(
            Paragraph(Text("At score two no deficit-coloured cross-edge meets a surplus block. Each alternate pairing involving a deficit block has at most one deficit-coloured edge. Counting the ordered incidences of deficit edges excludes score two at three colours.")),
            Describe.Lean(DescribeId.Create("balanced-upper"),
                DeclarationHandle.Create(Prefix + "balanced_upper"), H("Balanced upper"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(
                    Text("For positive n and a vertex set V of size twice n times the palette size, if each colour occurs on "),
                    Math(Seq(F.Id("n"), Open, Lvert, Sp, F.Id("V"), Rvert, Minus, D(1), Close)),
                    Text(" host edges, every strict perfect matching has score at most zero for palettes of size at most three and at most two otherwise."))),
                DescribeRole.Theorem)),
        []));

}
