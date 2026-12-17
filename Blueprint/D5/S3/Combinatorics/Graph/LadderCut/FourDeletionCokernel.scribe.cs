using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionCokernelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCokernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tree-triangle filling reduces the quotient calculation to ordered two-cycles.",
        H("The ordered integral cokernel"),
        Blocks(
            Node("presentation", "Cokernel", "The integral presentation", DescribeRole.Definition,
                "Quotient the ordered two-chains by the sum of the chosen triangle submodule and the range of the boundary from ordered three-chains."),
            Node("cycle-surjectivity", "cyclesToCokernel_surjective", "Cycle representatives", DescribeRole.Theorem,
                "When the chosen submodule fills every two-chain boundary, subtract a filling from a representative. This gives a two-cycle with the same class."),
            Node("zero", "cokernelEquivZero", "The zero module", DescribeRole.Definition,
                "If the quotient map factors through the boundary to edges, it vanishes on all cycle representatives. The cokernel is integrally linearly equivalent to the one-element module."),
            Node("integers", "cokernelEquivInt", "The integer module", DescribeRole.Definition,
                "A detector vanishing on the relations and evaluating to one on a chosen cycle descends to the cokernel. If the difference between the quotient map and the detector times the cycle class factors through the boundary, the descended detector and integer multiples of the cycle class are inverse."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-cokernel-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
