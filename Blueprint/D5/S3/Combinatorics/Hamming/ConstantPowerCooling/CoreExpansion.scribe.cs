using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class CoreExpansionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoreExpansion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Restricted core losses give strict expansion outside the union of maximum cliques.",
        H("Counting nonneighbors of core vertices"),
        Blocks(
            Describe.Lean(DescribeId.Create("restricted-core-loss"),
                DeclarationHandle.Create(Prefix + "restricted_core_loss"),
                H("Charging losses to newly covered vertices"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Delete a vertex x and take a clique Y whose nonneighbors among the other remaining "
                    + "vertices lie in N. Start with Y and intersect it successively with maximum cliques. "
                    + "At each step the lost vertices can replace the newly covered points of N in the "
                    + "incoming clique. Maximal size bounds the loss by the gain."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("maximum-core-expansion"),
                DeclarationHandle.Create(Prefix + "maximum_core_expansion"),
                H("Strict expansion into the common core"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On 2r + 1 vertices assume the clique number is r + 1 and every pair can be avoided "
                    + "by an r-clique. Let C and U be the intersection and union of all maximum cliques. "
                    + "Deleting any point of C makes the avoiding r-cliques maximum. The restricted loss "
                    + "bound and Hajnal's inequality give exactly one fewer exterior point than core points. "
                    + "Every nonempty set of exterior points has strictly more collective nonneighbors in C. "
                    + "This proves the counting step of Research 23 directly."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliqueMajority"))]));
}
