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
            Theorem("relation-product-permutation-factors", "shared_middle_or_permutation_factors",
                "A shared intermediate or permutation factors",
                "Suppose R then S contains the graph of a permutation p. Either the paths from two distinct inputs to their outputs under p can use a common intermediate point, or R and S contain permutation graphs whose successive composition is p.",
                "Choose an intermediate point for each edge of p. A collision yields the common intermediate point, so both inputs can reach both distinct outputs. If the assignment is injective, finiteness makes it a permutation. The second permutation is obtained by composing its inverse with p."),
            Theorem("relation-product-reverse-branching", "branching_of_nonpermutation_reverse",
                "Branching forced by a reverse product without an exact permutation graph",
                "Suppose R then S contains a permutation graph and S then R is unequal to every permutation graph. Then R followed by S has a branching row. Either it has two distinct branching rows, or S followed by R has a branching row as well.",
                "A shared intermediate creates two branching rows in the forward product. In the factorization alternative, the reverse product contains the reverse composition of the two permutations. Its failure to equal that graph supplies an additional edge of one factor on some path. Extending that edge with the included permutation of the other factor produces branching in both products."))));

    private static DocumentBlock Theorem(string id, string name, string title, string statement, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(statement)), Paragraph(Text(proof))), DescribeRole.Theorem);
}
