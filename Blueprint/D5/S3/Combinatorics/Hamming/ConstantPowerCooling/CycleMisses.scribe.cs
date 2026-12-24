using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CycleMissesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CycleMisses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One possible gap in a six-cycle still forces a common missed neighbor.",
        H("A shared miss on a cycle"),
        Blocks(
            Describe.Lean(DescribeId.Create("cycle-miss-obstruction"),
                DeclarationHandle.Create(Prefix + "cycle_miss_obstruction"),
                H("Propagating equality along the remaining path"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each edge except possibly one identifies its endpoint labels. The remaining path "
                    + "visits all six vertices, so all labels agree. At least 29 distinct points then "
                    + "miss the same label, contradicting the assumed bound of 21. "
                    + "The packing argument supplies the labels and both cardinality bounds."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
