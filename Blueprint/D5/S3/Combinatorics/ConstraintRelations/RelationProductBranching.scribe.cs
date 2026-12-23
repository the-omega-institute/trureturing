using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ConstraintRelations;

internal sealed class RelationProductBranchingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/ConstraintRelations/RelationProductBranching.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Consider two relations R and S on one finite set. The product R then S relates an input to an output when some intermediate point realizes both edges.",
        H("Branching in Opposite Products of Finite Relations"),
        Blocks(
            Describe.Lean(DescribeId.Create("relation-product-branching-row"),
                DeclarationHandle.Create(Owner + "BranchesAt"), H("Branching row"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A row branches when it relates its input to two distinct outputs."))),
                DescribeRole.Definition),
            Theorem("relation-product-permutation-factors", "two_branches_or_permutation_factors",
                "Two branching rows or permutation factors",
                "Suppose R then S contains the graph of a permutation p. Either R then S has two distinct branching rows, or R and S contain permutation graphs whose successive composition is p.",
                "Choose an intermediate point for every edge of p. A collision gives both inputs access to both distinct outputs. In the absence of a collision the intermediate assignment is bijective by finiteness, and the second permutation is obtained by composing its inverse with p."),
            Theorem("relation-product-reverse-branching", "branching_of_noninjective_reverse",
                "Branching forced by a noninjective reverse selection",
                "If R then S contains a permutation graph and S then R contains the graph of a total noninjective function, R then S has a branching row. Either it has two distinct branching rows, or S then R has a branching row as well.",
                "If the forward product lacks two branching rows, choose the included permutation factors. The given function differs from the reverse composition of these factors at some input. A path for that different output uses an extra edge of one factor. Combining this edge with the included permutation of the other factor produces branching in both products."),
            Theorem("relation-product-exact-permutation-factors", "permutation_factors_of_exact_product",
                "Exact permutation graphs force exact factors",
                "If R then S is the graph of a permutation p, both R and S are themselves permutation graphs whose successive composition is p. Their reverse product is therefore a permutation graph as well.",
                "The exact forward product forbids branching and hence admits the permutation factors. An extra edge in either factor would create a forward branching row, so the two factors equal their included permutation graphs."))));

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
