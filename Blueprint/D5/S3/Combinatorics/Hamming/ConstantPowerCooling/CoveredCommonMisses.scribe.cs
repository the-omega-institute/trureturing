using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CoveredCommonMissesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a covering block controls common nonneighbors of its points.",
        H("Common misses of a covered pair"),
        Blocks(
            Describe.Lean(DescribeId.Create("covered-misses"),
                DeclarationHandle.Create(Prefix + "packedGraph_covered_misses_112"),
                H("Covered pairs in a packing on 112 points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a covered pair with replications ten minus a and ten minus b, the number of common "
                    + "nonneighbors is at most 2 + a + b + ab. In the argument of Research 23, deleting the "
                    + "unique eleven-block through the pair decreases both replications by one. Linearity "
                    + "makes all eleven points of the deleted block additional common nonneighbors. "
                    + "The bound for uncovered pairs now gives the result."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses"))]));
}
