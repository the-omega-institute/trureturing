using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CompatibleReplacementDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CompatibleReplacement.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Light points give a disjoint ten-set and nine-set compatible with the other classes.",
        H("A compatible packing replacement"),
        Blocks(
            Describe.Lean(DescribeId.Create("compatible-replacement"),
                DeclarationHandle.Create(Prefix + "compatible_replacement"),
                H("Excluding other members from eight light points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Under the light point assumptions of Research 23, each exterior point has only twelve "
                    + "closed misses. A second nine-set through it would require at least seventeen. "
                    + "A further light point missing all seven exterior points also cannot participate, "
                    + "since the other members avoid those seven points. This leaves at most one intersection "
                    + "with the replacement nine-set. The application uses points outside the original support "
                    + "and assumes the configuration supplied by the finite checks."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
