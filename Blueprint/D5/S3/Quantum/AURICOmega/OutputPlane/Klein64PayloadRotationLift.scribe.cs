using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.OutputPlane;

internal sealed class Klein64PayloadRotationLiftDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/OutputPlane/Klein64PayloadRotationLift.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rational rotation of the two-sheet output plane lifts to one rational orthogonal matrix exactly at even payload dimension or when 2(1+c) is a rational square.",
        H("Rotation lifts and payload parity"),
        Blocks(
            Paragraph(Text(
                "For k payload coordinates on each sheet, the normalized output at (z,x) is (I + B(z,x) tensor I) / (2k), where B(z,x) has diagonal (z,-z) and off-diagonal x. " +
                "The rotation with first column (c,s), c^2+s^2 = 1, lifts when one rational orthogonal matrix conjugates the output at every (z,x) to the output at the rotated point.")),
            Describe.Lean(
                DescribeId.Create("klein64-payload-rotation-lift"),
                DeclarationHandle.Create(Module + "liftsRotation_iff"),
                H("Which rotations lift"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The rotation lifts exactly when k is even or 2(1+c) is a rational square. The half-angle matrix S = (1+c)I + sJ, with J the sheet quarter turn, intertwines B with its rotation and has Gram matrix 2(1+c)I. " +
                    "At even k a rational payload matrix with Gram matrix the inverse scalar exists blockwise, and S tensor it is orthogonal; a square scalar gives the same directly, and the half turn is J tensor I. " +
                    "At odd k the blocks of an intertwiner commute with B and form a matrix over the quadratic algebra Q[X]/(X^2 - t); its determinant squares to an odd power of the Gram scalar, which leaves a rational square."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("klein64-payload-pair-similarity"),
                DeclarationHandle.Create(Module + "sheetOutput_similar_iff"),
                H("Similarity of a single pair of outputs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For positive k, outputs at (z,x) and (u,y) are rationally orthogonally similar exactly when u^2+y^2 = z^2+x^2 = t and k is even, or d = 2(1+(zu+xy)/t) or d/t is a rational square. " +
                    "The second family uses S times B, so at odd k a single pair can be similar although the rotation carrying it does not lift: (1,1) and (-1,1) have d = 2 and d/t = 1."))),
                DescribeRole.Theorem))));
}
