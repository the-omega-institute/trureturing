using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class SlopeBalanceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/SlopeBalance.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Affine double covers over the field of seven elements.",
        H("Counting intersections"),
        Blocks(
            Describe.Lean(DescribeId.Create("slope-balance"),
                DeclarationHandle.Create(Prefix + "slope_balance"),
                H("Uniform intercepts at every slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fourteen affine lines cover every point twice, counting repeated lines. A test line meets each line of a different slope once. Each coincident copy contributes seven intersections. The total is fourteen, so the number of lines of the test slope is seven times the multiplicity of any given intercept. This number is zero, seven or fourteen."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorWitness"))]));
}
