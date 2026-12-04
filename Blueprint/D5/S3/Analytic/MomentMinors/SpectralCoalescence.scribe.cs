using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class SpectralCoalescenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/SpectralCoalescence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-point determinant has the centered spectral curvature as its quadratic limit.",
        H("Coalescence of a spectral three-point reading"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spectral-three-point"),
                DeclarationHandle.Create(Prefix + "threePointDeterminant"),
                H("The three-point determinant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the probes zero, t minus h/2 and t plus h/2, take the determinant of the matrix whose i,j entry is the characteristic function at probe j minus probe i."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("spectral-three-point-coalescence"),
                DeclarationHandle.Create(Prefix + "tendsto_threePointDeterminant"),
                H("The two-sided limit under a finite second moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a real probability law have mean zero and a finite second absolute moment. At every fixed real t, divide the three-point determinant by the square of the nonzero real separation h and let h tend to zero. The complex limit is the centered coalescence curvature of the same law.")),
                    Paragraph(Text("Write a, b and c for characteristic-function values at t minus h/2, t plus h/2 and h. Subtracting the squared modulus of b minus a times c from the product of the two power defects at a and c gives the determinant. Conjugate symmetry supplies the corresponding entries below the diagonal.")),
                    Paragraph(Text("The second-order Taylor expansion at zero gives the second moment as the limit of the power defect at c divided by h squared. The first derivative of b minus a times c at h zero is the characteristic-function derivative at t. Its value at h zero is zero, so its difference quotient gives the second term in the curvature. These two limits apply to the same separation and law, including zero variance.")),
                    Paragraph(Text("For the Fourier convention with argument 2 pi times the lag, the curvature is evaluated at 2 pi times the lag and multiplied by the square of 2 pi. The determinant is defined for every real probability law. In the scalar determinantal occupation model of intensity one, an occupation density between zero and one gives this matrix the interpretation of a three-point correlation. The result supplies the raw curvature input to spectral moment recovery."))),
                DescribeRole.Theorem))));
}
