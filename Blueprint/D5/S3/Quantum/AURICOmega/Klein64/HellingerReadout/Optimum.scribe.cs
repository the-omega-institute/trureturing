using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout;

internal sealed class Klein64HellingerOptimumDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/Optimum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Nearest physical cell distribution.",
        H("Nearest physical cell distribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-minimum"),
                DeclarationHandle.Create(Module + "hellinger_minimum"),
                H("The attained spectral optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A probability law on the ordered slots gives a real symmetric array of averaged square roots. Varying the phases on its off-diagonal pairs gives Hermitian matrices. The minimum squared Hellinger distance is one minus the maximum Frobenius norm of their positive spectral parts. A trace-one positive matrix realizes the minimum."))),
                DescribeRole.Theorem))));
}
