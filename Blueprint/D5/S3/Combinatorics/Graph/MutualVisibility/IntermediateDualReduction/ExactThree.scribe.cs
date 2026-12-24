using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility.IntermediateDualReduction;

internal sealed class ExactThreeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction/ExactThree";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The graph reduction preserves satisfiability for unary-prefix exact-three CNF words.",
        H("Exact-three CNF and dual visibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("encoded-exact-three-dual"),
                DeclarationHandle.Create(Module + ".encoded_exact_three_iff_dual"),
                H("Exact-three CNF words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The source word starts with the unary clause count. Each clause encodes its unary length, then its literals in order. Each literal begins with its sign bit, one for positive, followed by its unary variable index. Each unary numeral ends in a zero.")),
                    Paragraph(Text("The word is in the satisfiable exact-three language exactly when it encodes a well-formed clause list whose constructed graph has a dual set at its prescribed fault level. Preserve the original clause and slot order and append one all-negative clause on three fresh variables. Extending an assignment by setting these variables false satisfies the appended clause, and restricting a graph-derived assignment satisfies the original list. The appended clause also gives the empty formula a valid constructor input."))),
                DescribeRole.Theorem))));
}
