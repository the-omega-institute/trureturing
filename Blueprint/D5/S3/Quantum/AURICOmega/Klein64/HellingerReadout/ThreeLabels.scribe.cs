using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64.HellingerReadout;

internal sealed class Klein64HellingerThreeLabelsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/Klein64/HellingerReadout/ThreeLabels.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Three-label physical cell distributions.",
        H("Three-label physical cell distributions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("klein64-hellinger-three-labels"),
                DeclarationHandle.Create(Module + "hellinger_minimum_three"),
                H("The phase-free three-label optimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The entrywise modulus of the three-by-three principal block stays positive. Its first and second principal minors stay nonnegative and its determinant does not decrease. The closest distribution is attained and its squared distance is one minus the Frobenius norm of the positive part at zero phase."))),
                DescribeRole.Theorem))));
}
