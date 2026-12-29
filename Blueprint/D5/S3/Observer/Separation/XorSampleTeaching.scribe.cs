using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Observer.Separation;

internal sealed class XorSampleTeachingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Observer/Separation/XorSampleTeaching.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected labeled sample teaches a two-block XOR target when it excludes a rectangular fiber of either color.",
        H("Teaching a two-block XOR target"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-block-xor-sample-criterion"),
                DeclarationHandle.Create(Owner + "teaches_iff"), H("Connectivity and the two color witnesses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take two Boolean labelings that each attain both values. Their XOR defines a target on the full product. The pair domain is identified with the dependent product in the fixed-block teaching predicate. Each sampled pair gives an edge in a bipartite graph containing all vertices of both blocks.")),
                    Paragraph(Text("The sample teaches the target exactly when this graph is connected and each color has a witness. A witness for a color is an edge of the other color with each endpoint incident to an edge of the given color. A disconnected graph permits flipping both labelings on a component. If a color lacks a witness, its incident vertices on the two sides give a rectangular color fiber consistent with the sample.")),
                    Paragraph(Text("Every two-input Boolean table is XOR, its complement, or has a rectangular fiber of some color. The witnesses exclude the last case. The two parity tables give candidates whose differences from the target labels propagate along paths, so connectivity determines the full function."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-block-xor-teaching-budget"),
                DeclarationHandle.Create(Owner + "teaching_budget_iff"), H("The sharp sample budget"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For finite blocks, the least sample size is four when both blocks have two points, and the total number of vertices minus one otherwise. Connectivity imposes the latter lower bound, and the witnesses require at least two edges of each color.")),
                    Paragraph(Text("If one side has at least three points, take three with alternating labels on that side and two differently labeled points on the other. A path through those five vertices supplies both witnesses. Attaching the remaining vertices as leaves gives a sample of the required size. When both sides have two points, observing the four pairs suffices."))),
                DescribeRole.Theorem)),
        []));
}
