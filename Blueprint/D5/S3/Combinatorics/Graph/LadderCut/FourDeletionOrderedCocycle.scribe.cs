using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionOrderedCocycleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionOrderedCocycle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n ≥ 5 and an odd seam, the integral four-deletion cokernel vanishes for every spanning tree of the auxiliary graph.",
        H("Ordered cochains and the odd-seam cokernel"),
        Blocks(
            Node("triangle-eval", "orderedTriangleEval", "Alternating triangle evaluation", DescribeRole.Definition,
                "Evaluate the linear cochain on the increasing generator of the triangle and multiply by the sign of the indicated vertex order. Give repeated triples and nonfaces value zero."),
            Node("edge-cochain", "orderedEdgeCochain", "Linear edge evaluation", DescribeRole.Definition,
                "Use the edge evaluation on the increasing endpoints of each actual edge and extend it linearly to the ordered integer edge chains."),
            Node("edge-comparison", "orderedEdgeCochain_comp_boundary", "Triangle boundary comparison", DescribeRole.Theorem,
                "On an increasing triangle, deleting the first, second and third vertex has coefficients plus one, minus one and plus one. Equality with the alternating edge coboundary on the actual triangles gives equality on the ordered chain group."),
            Node("triangle-cocycle", "orderedTriangleCocycle", "Alternating cocycle", DescribeRole.Definition,
                "On each increasing tetrahedron the alternating sum is the value of the linear cochain on its ordered boundary. An adjacent transposition reverses the sign of the sum, so vanishing for increasing vertices implies vanishing in every order."),
            Node("odd-factorization", "exists_orderedEdgeCochain_of_odd", "Odd-seam cochain factorization", DescribeRole.Theorem,
                "Apply odd-seam exactness to the alternating triangle evaluation. Extend its edge primitive on the increasing endpoints to obtain a linear factorization through the ordered triangle boundary."),
            Node("zero-cokernel", "fourDeletionCokernelEquivZero", "Zero integral cokernel", DescribeRole.Definition,
                "The universal quotient cochain kills every tetrahedron boundary and therefore factors through the ordered triangle boundary. Tree-triangle filling gives a cycle representative for each quotient class. The factorization sends that representative to zero, giving the linear equivalence with the zero integer module."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-ordered-cocycle-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
