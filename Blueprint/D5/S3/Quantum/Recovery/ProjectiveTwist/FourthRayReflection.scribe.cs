using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class FourthRayReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-ray intensity and the exact two-sheet ambiguity",
        H("The fourth-ray intensity and the exact two-sheet ambiguity"), Blocks(
            Paragraph(Text("For rays u and v with column matrix U and metric H, apply Cauchy–Binet to the square products in U†HU. The determinant equals det(H) times the squared modulus of det(U). Expanding the two-by-two Hermitian determinant gives the product of the two intensities minus the squared overlap. This provides the magnitude identity for every pair on the same frame.")),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-intensity-reachability"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber"),
                H("One literal fourth ray gives an exact feasibility test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three physical anchors are the two basis rays and their sum. Their intensities fix the real metric coordinate and the prescribed determinant fixes the squared imaginary coordinate. Off the real projective pencil, the fourth intensity reconstructs the signed imaginary coordinate, so its square need only match the determinant residual. On the pencil, the fourth intensity is independent of the sign and feasibility requires exactly the baseline value and a nonnegative residual. This includes zero residual and empty fibers. The separate positive-metric condition is a positive first diagonal and a positive determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-full-metric-agreement"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams"),
                H("Off-pencil intensity or one oriented anchor cycle suffices for full metric agreement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two metrics on the same coherent source frame, assume common diagonals and determinant and equal sum-ray and fourth-ray intensities. Full metric agreement follows if the fourth ray lies off the real pencil, or if the determinant is nonzero and the imaginary anchor cycles agree. On a source frame contained in the real pencil the distinct reflected sheets have equal intensities and squared edge magnitudes."))), DescribeRole.Theorem))));
}
