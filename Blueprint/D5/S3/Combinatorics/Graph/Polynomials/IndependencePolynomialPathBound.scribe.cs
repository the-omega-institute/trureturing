using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class IndependencePolynomialPathBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a connected finite graph, a sequence of tree steps reaching a path and increasing evaluation on each source root interval yields the path comparison throughout the original graph’s closed greatest-root interval.",
        H("The path bound from spanning trees and terminal-arm transfers"),
        Blocks(Describe.Lean(
            DescribeId.Create("independence-polynomial-path-bound"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialPathBound.connected_le_path_of_tree_steps"),
            H("The path bound from spanning trees and terminal-arm transfers"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For a connected finite graph, a sequence of tree steps reaching a path and increasing evaluation on each source root interval yields the path comparison throughout the original graph’s closed greatest-root interval.")),
                Paragraph(Text("The proof uses edge addition to compare the spanning tree with the graph. The scalar arm identity, the two deletion factorizations and their sign bounds are used by terminalArm_transfer. The main comparison is applied in beaton_cameron with RootedM1.reaches_path and terminalArm_transfer."))),
            DescribeRole.Theorem)),
        []));
}
