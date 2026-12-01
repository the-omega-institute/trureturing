using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class ThetaSignedSchurDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/ThetaSignedSchur.";

    private static DocumentBlock Result(string selector, string heading, string prose) =>
        Describe.Lean(
            DescribeId.Create("theta-spn-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sign distribution and scalar reductions for four-path COP matrices.",
        H("Negative components and the three positive edges"),
        Blocks(
            Result("negative_connected_of_not_spn", "Connectivity of the negative graph",
                "A proper negative component is masked by a diagonal zero-one congruence. Connectivity of the original graph supplies a crossing edge, now assigned zero. The edge-deletion theorem makes the masked matrix SPN. Restrict each decomposition to its component and combine the principal blocks because all entries between negative components are nonnegative. Every COP non-SPN counterexample therefore has a connected negative graph."),
            Result("signed_path_distribution_of_not_spn", "Distribution of the three positive edges",
                "The support has two more edges than vertices and the connected negative graph has at least one fewer edge than vertices. There are at most three positive edges, and the two-positive-edge matrix theorem requires three in a counterexample. An interior segment between two positive edges cannot leave its path through any negative edge. Hence one path is completely negative and each other path contains exactly one positive edge.")))));
}
