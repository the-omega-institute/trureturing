using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.PuncturedGrid;

internal sealed class MatchingKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/PuncturedGrid/MatchingKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative to a reference bijection, changing to alternate endpoints is encoded by vectors in a binary incidence "
        + "kernel.",
        H("Binary incidence kernels for supported bijections"),
        Blocks(
            Node("supported-bijection", "Bijections using the allowed endpoints", "SupportedBijection",
                "Given a reference bijection ref from E to X and an optional alternate endpoint other for each "
                + "element of E, take the subtype of bijections f from E to X for which each f(e) is ref(e) or is "
                + "the value present at other(e).",
                DescribeRole.Definition),
            Node("incidence", "Binary incidence of the allowed endpoints", "incidence",
                "For finite E and decidable equality on X, this linear map takes a binary coefficient at each e "
                + "in E. The output at x in X is the sum of the coefficients at all e for which x is the "
                + "reference or alternate endpoint.",
                DescribeRole.Definition),
            Node("supported-bijection-equiv-ker", "Supported bijections correspond to binary kernel vectors", "supportedBijectionEquivKer",
                "For finite E and X with decidable equality on X, assume an alternate endpoint, when present, "
                + "differs from the reference at every e. SupportedBijection ref other is then equivalent to the "
                + "underlying type of the kernel of incidence ref other. The vector records precisely the labels "
                + "switched away from the reference.",
                DescribeRole.Definition),
            Node("exists-supported-equiv", "A supported permutation from the binary constant kernel", "exists_supported_equiv",
                "Let A be a square matrix over the field with two elements on a finite nonempty index type. "
                + "Suppose every row has a nonzero entry, the all-ones vector is in the right kernel, and every "
                + "vector in that kernel is constant. There exists a bijection of the index type to itself that "
                + "chooses a nonzero entry in every row.",
                DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
