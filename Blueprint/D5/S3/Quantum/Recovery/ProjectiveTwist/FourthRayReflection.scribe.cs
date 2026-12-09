using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class FourthRayReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-ray intensity and the exact two-sheet ambiguity",
        H("The fourth-ray intensity and the exact two-sheet ambiguity"), Blocks(
            Describe.Lean(DescribeId.Create("rt-fourth-ray-edge-magnitude"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.edge_magnitude_determined"),
                H("The six edge magnitudes follow from fixed intensities and determinant"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two literal complex rays, the squared metric overlap is the product of their intensities minus the determinant times the squared source wedge. Thus every edge magnitude is already fixed by the intensities and determinant on the same actual frame."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-intensity-reachability"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber"),
                H("One literal fourth ray gives an exact feasibility test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three physical anchors are the two basis rays and their sum. Their intensities fix the real metric coordinate and the prescribed determinant fixes the squared imaginary coordinate. Off the real projective pencil, the fourth intensity reconstructs the signed imaginary coordinate, so its square need only match the determinant residual. On the pencil, the fourth intensity is independent of the sign and feasibility requires exactly the baseline value and a nonnegative residual. This includes zero residual and empty fibers."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-full-metric-agreement"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams"),
                H("Off-pencil intensity or one oriented anchor cycle suffices for full metric agreement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When both Gram arrays come from metrics on the same coherent source frame, either scalar signature distinguishes the reflected sheets; the imaginary anchor cycle changes sign and has scale equal to the determinant. On the real pencil even all squared edge magnitudes cannot replace this oriented information. This does not reconstruct an arbitrary target as a metric on the source frame, or impose stationarity."))), DescribeRole.Theorem))));
}
