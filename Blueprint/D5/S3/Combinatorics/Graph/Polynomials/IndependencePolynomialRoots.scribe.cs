using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Polynomials;

internal sealed class IndependencePolynomialRootsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonempty induced domain has a greatest real independence root in [−1, 0). Every subdomain has positive evaluation to the right of this root through zero and nonnegative evaluation on the closed interval. Induced deletion weakly increases the evaluation there.",
        H("Greatest real roots under induced deletion"),
        Blocks(Describe.Lean(
            DescribeId.Create("independence-polynomial-greatest-root"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Polynomials/IndependencePolynomialRoots.exists_greatest_independence_root"),
            H("Greatest real roots under induced deletion"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("A nonempty induced domain has a greatest real independence root in [−1, 0). Every subdomain has positive evaluation to the right of this root through zero and nonnegative evaluation on the closed interval. Induced deletion weakly increases the evaluation there.")),
                Paragraph(Text("The common finite root bound and the induced deletion inequality feed the upper symmetrization. The single-graph bound is used by terminalArm_transfer and the chained tree comparisons. The subgraph-family version is used by connected_le_path_of_tree_steps."))),
            DescribeRole.Theorem)),
        []));
}
