using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OutputPlane;

internal sealed class Klein64PayloadRotationLiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational rotation of the two-sheet output plane lifts to one rational orthogonal matrix exactly when the payload is empty, or the rotation is on the unit circle and in addition at least one of the following holds: the payload dimension is even; 2(1+c) is a rational square.",
        H("Rotation lifts and payload parity"),
        Blocks(
            Paragraph(Text(
                "The payload coordinates on each sheet are indexed by an arbitrary finite type with k elements. The normalized output at (z,x) is (I + B(z,x) tensor I) / (2k), where B(z,x) has diagonal (z,-z) and off-diagonal x. " +
                "The matrix with first column (c,s) and second column (-s,c) lifts when one rational orthogonal matrix conjugates the output at every (z,x) to the output at the image point. " +
                "With four payload coordinates the output at (z,x) is the registered Klein64 output: output(x,z) = sheetOutput(z,x) at k = 4.")),
            Describe.Lean(
                DescribeId.Create("klein64-payload-rotation-lift"),
                DeclarationHandle.Create(Module + "liftsRotation_iff"),
                H("Which rotations lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The statement has no hypothesis: the map lifts exactly when k = 0, or c^2+s^2 = 1 and in addition at least one of the following holds: k is even; 2(1+c) is a rational square. " +
                    "For k > 0 a lift conjugates the output at (1,0) to the output at (c,s), and conjugation preserves the squared radius, so c^2+s^2 = 1 is forced. " +
                    "The half-angle matrix S = (1+c)I + sJ, with J the sheet quarter turn, intertwines B with its rotation and has Gram matrix 2(1+c)I. " +
                    "At even k a rational payload matrix with Gram matrix the inverse scalar exists blockwise, and S tensor it is orthogonal; a square scalar gives the same directly, and the half turn is J tensor I. " +
                    "At odd k the blocks of an intertwiner commute with B and form a matrix over the quadratic algebra Q[X]/(X^2 - t); its determinant squares to an odd power of the Gram scalar, which leaves a rational square. " +
                    "Neither extra clause can be dropped. Without the conjunct c^2+s^2 = 1 the criterion is false: at k = 2 and (c,s) = (2,0) the dimension is even but no lift exists (checked in Lean against this statement). " +
                    "Without the disjunct k = 0 it is false as well: with an empty payload every matrix is the empty matrix, so (c,s) = (2,0) lifts (checked in Lean against this statement). " +
                    "Hand corollary, not a separate declaration: at (c,s) = (0,1) the scalar 2 is not a rational square, so the quarter turn lifts exactly at even k; together with samePureImage_iff in Klein64PayloadGramImage, k = 4 is the only payload dimension whose rank-one image is the four-coordinate image and whose quarter turn lifts."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-payload-pair-similarity"),
                DeclarationHandle.Create(Module + "sheetOutput_similar_iff"),
                H("Similarity of a single pair of outputs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The outputs at (z,x) and (u,y) are rationally orthogonally similar exactly when k = 0, or the squared radii agree, u^2+y^2 = z^2+x^2 = t, and in addition at least one of the following holds: k is even; d = 2(1+(zu+xy)/t) is a rational square; d/t is a rational square. " +
                    "At t = 0 the third alternative holds by the Lean convention d/0 = 0, so for k > 0 the statement says exactly u = y = 0 (checked in Lean against this statement). " +
                    "The statement has no hypothesis. The disjunct k = 0 cannot be dropped: with an empty payload the outputs at (1,0) and (0,0) are both the empty matrix, hence similar, although their squared radii differ (checked in Lean against this statement). " +
                    "The second family uses S times B, so at odd k a single pair can be similar although the rotation carrying it does not lift: (1,1) and (-1,1) have d = 2 and d/t = 1. " +
                    "Hand corollary, not a separate declaration: at k = 4 the even case applies, and output(X,Z) = sheetOutput(Z,X) with four payload coordinates, a private lemma of the Klein64OutputPlaneNormalizer module; the trace of the square of output(X,Z) is (1+X^2+Z^2)/8. " +
                    "So two registered Klein64 outputs output(X,Z) and output(Y,W) have equal purity exactly when some rational orthogonal eight-by-eight matrix conjugates the first to the second."))),
                DescribeRole.Theorem))));
}
