using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionCocycleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionCocycle.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For n ≥ 5, normalization and the meeting prism detect the obstruction to an alternating edge primitive.",
        H("Triangle cocycles and the meeting prism"),
        Blocks(
            Node("cocycle", "Cocycle", "Triangle cocycles", DescribeRole.Definition,
                "An alternating evaluation of ordered triples in an additive commutative group is a cocycle when the four-term boundary evaluation vanishes on every tetrahedral face."),
            Node("normalization", "repeatedColumnZero_sub_normalizingEdge", "Repeated-column normalization", DescribeRole.Theorem,
                "Subtract the coboundary of the normalizing edge evaluation. The resulting cocycle vanishes when a triangle has two vertices in the same column."),
            Node("prism", "meetingCycle", "Oriented meeting prism", DescribeRole.Definition,
                "Take the two meeting-diagonal triangles based at column zero with opposite signs and add six oriented side triangles."),
            Node("prism-faces", "meetingCycle_faces", "Prism faces", DescribeRole.Theorem,
                "All eight signed triangles are three-element faces of the cut complex."),
            Node("prism-boundary", "meetingCycle_boundary_zero", "Prism boundary", DescribeRole.Theorem,
                "The edge terms cancel in the signed prism, so every edge coboundary evaluates to zero on it."),
            Node("obstruction", "meetingCycleValue_eq_zero_iff", "Exact primitive obstruction", DescribeRole.Theorem,
                "For a normalized cocycle and either seam, the prism evaluates to the common signed diagonal difference. Its vanishing is equivalent to an alternating edge primitive on all triangle faces. The primitive follows by integrating the rail-independent column data and using neighborhood completion on faces without auxiliary edges."),
            Node("odd-primitive", "exists_edge_primitive_on_faces", "Edge primitive on the odd seam", DescribeRole.Theorem,
                "For any coefficient additive commutative group, every triangle cocycle on the odd seam has an alternating edge primitive on the triangle faces. The sum of the normalizing edge evaluation and the column primitive gives such an evaluation."),
            Node("majority", "majorityCocycle", "Majority cocycle on the even seam", DescribeRole.Definition,
                "The signed integral majority evaluation is alternating, vanishes on repeated columns, and is closed on tetrahedral faces when the seam is even."),
            Node("unit", "meetingCycleValue_majorityCocycle", "Unit value on the prism", DescribeRole.Theorem,
                "The majority cocycle evaluates to one on the oriented meeting prism."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-cocycle-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
