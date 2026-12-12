using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionEvenCokernelDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionEvenCokernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n ≥ 5 with n + t even, where t is 0 for the circular seam and 1 for the Möbius seam, the ordered meeting prism generates the integral four-deletion cokernel for every spanning tree of the auxiliary graph.",
        H("The even-seam four-deletion cokernel"),
        Blocks(
            Node("cycle", "orderedMeetingCycle", "Ordered meeting prism",
                "Send each signed prism triangle to its increasing generator with the sign of the ordering. In the ordered chain boundary of the meeting prism, the signed oriented edge terms cancel, giving zero."),
            Node("majority", "orderedMajority", "Integral majority evaluation",
                "Extend the majority evaluation linearly from increasing triangles. On the even seam it takes value one on the ordered prism and vanishes on ordered tetrahedron boundaries."),
            Node("equivalence", "fourDeletionCokernelEquivInt", "Integral cokernel equivalence",
                "Solve the edge coboundary equations in reverse collapse order. Each restored triangle determines the correction on its free edge with coefficient plus or minus one. The corrected majority evaluation kills tree triangles and tetrahedron boundaries, and still takes value one on the prism. Subtract the prism class times this detector from the quotient cochain. After repeated-column normalization, the residual cochain has zero prism evaluation and hence an edge primitive. Tree-triangle filling gives a cycle in every quotient class, so the residual is zero on those representatives. The inverse sends an integer to its multiple of the prism class."))));

    private static DocumentBlock Node(string id, string declaration, string title, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-even-cokernel-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))),
            DescribeRole.Definition);
}
