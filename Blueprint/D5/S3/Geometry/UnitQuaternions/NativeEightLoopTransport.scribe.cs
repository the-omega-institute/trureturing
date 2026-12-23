using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class NativeEightLoopTransportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/NativeEightLoopTransport.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two closed native gate loops have the same signed spin and different numbers of right angles.",
        H("Signed spin transport of closed native gate loops"),
        Blocks(
            Paragraph(Text("A native gate sends a quaternion x to axb̄, where each of a and b has real part 1/2 "
                + "and three independently signed imaginary coordinates of magnitude 1/2. The routes below "
                + "use unit quaternions whose coordinates are the displayed integer tuples divided by six. "
                + "https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7389287353")),
            Describe.Lean(
                DescribeId.Create("turn-count-determination"),
                DeclarationHandle.Create(Module + "claim"),
                H("Determination of the cyclic right-angle count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The claim compares any two native walks that close at the same signed base vertex. "
                    + "Each edge has overlap 2/3. If the edge counts and signed spin products agree, the claim says "
                    + "that the cyclic right-angle counts agree as well. At a shared constant speed, the same edge "
                    + "count also gives the same duration because every arc has length arccos(2/3)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("same-spin-different-turns"),
                DeclarationHandle.Create(Module + "result"),
                H("Endpoint, edge count and signed spin do not determine the cyclic turn count"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Both routes start at (−2,4,4,0) and pass through (−4,4,0,−2). "
                        + "Route A then visits (0,4,2,−4), (2,0,4,−4) and (4,2,4,0). "
                        + "Route B instead visits (−4,2,−4,0), (−4,0,−2,−4) and (−2,4,0,−4). "
                        + "They share the final steps through (0,4,4,−2), (−4,2,4,0) and (−4,4,0,2) "
                        + "back to the start. Each loop has eight distinct vertices before closure. "
                        + "Every edge is a native gate step, and its integer endpoints have squared norm 36 "
                        + "and dot product 24.")),
                    Paragraph(Text("For a successive triple with middle vertex Y, projection to its tangent space "
                        + "subtracts (2/3)² from the dot product of the outer unit vertices. The two tangent directions "
                        + "are therefore orthogonal exactly when the outer integer vertices have dot product 16. "
                        + "Counting cyclically, including the turn at the start, gives one right angle for A and two for B. "
                        + "Their signed spin products both equal H = (137,51,13,−31)/150."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-word-correctness"),
                DeclarationHandle.Create(Module + "word_correctness"),
                H("Every word has the spin power of its length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose any finite Boolean word, using A at false and B at true. "
                        + "The concatenation starts and ends at the same base vertex, consists of native edges "
                        + "at overlap 2/3, and has 8m edges for a word of length m. Its signed spin is Hᵐ and "
                        + "its cyclic right-angle count is m plus the number of true letters.")),
                    Paragraph(Text("For an edge with integer endpoints X and Y, the signed spin factor in the "
                        + "left quaternion frame is (36 + conjugate(Y)X)/√4320. Later factors multiply on the left. "
                        + "For the round metric this is the inverse half-angle rotation about the axis of the short arc. "
                        + "The eight denominators multiply to 4320⁴. Each loop has the same first and last neighbors "
                        + "at the base vertex, with dot product 28, so every join retains the same non-right turn. "
                        + "Each letter therefore contributes its own transport factor and its own right-angle count. "
                        + "The empty word gives the identity transport and zero turns."))),
                DescribeRole.Theorem))));
}
