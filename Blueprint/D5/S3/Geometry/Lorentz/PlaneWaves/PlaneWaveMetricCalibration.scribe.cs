using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz.PlaneWaves;

internal sealed class PlaneWaveMetricCalibrationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Invariant bilinear forms and two marked clock readings in a null frame.",
        H("Metric calibration in a marked null frame"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("null-rotation-invariant-forms"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration.invariant_iff"),
                H("Two independent null rotations leave two metric coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A real symmetric four-dimensional bilinear form is preserved by two marked null rotations with independent screen directions exactly when the entries have the displayed two-parameter form. The negative of the pairing between the null axes supplies the reference metric coefficient, and the value on the complementary null vector supplies the second coefficient. The equivalence includes degenerate invariant forms.")),
                    Paragraph(Text("Multiplying a preservation equation by an inverse rotation separates the infinitesimal generator using the difference of the positive and negative rotations. Linear independence separates the two screen generators. Their equations determine the matrix entries. Direct multiplication proves invariance for every form in the resulting family."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("null-metric-two-clock-criterion"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/PlaneWaves/PlaneWaveMetricCalibration.clock_pair_iff"),
                H("Two marked quadratic readings identify both coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The negative quadratic readings at two marked tangent vectors determine the parameters exactly when the determinant of their two sensitivity rows is nonzero. The first tangent is timelike for the reference null metric. Each reading depends linearly on the two coefficients of the invariant family. The determinant test applies to the resulting map on all real parameter pairs.")),
                    Paragraph(Text("A nonzero determinant makes the difference of two parameters with the same readings vanish. At a zero determinant, the first sensitivity row supplies an explicit nonzero kernel vector because the first reference sensitivity is positive."))),
                DescribeRole.Theorem)
        ), []));
}
