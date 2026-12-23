using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class SpectralCoalescenceDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/MomentMinors/SpectralCoalescence.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three-point determinant has a quadratic limit uniformly over the lag, with the variance and a mean-corrected derivative as its two inputs.",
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
                H("The two-sided uniform limit under a finite second moment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a real probability law with finite second absolute moment. Divide the three-point determinant by the square of the nonzero separation h and let h tend to zero from either side. The convergence is uniform over all real lags t. The limit is the variance times one minus the power at t, minus the squared modulus of the characteristic-function derivative at t corrected by subtracting i times the mean times the characteristic function at t.")),
                    Paragraph(Text("Write a, b and c for characteristic-function values at t minus h/2, t plus h/2 and h. Subtracting the squared modulus of b minus a times c from the product of the two power defects at a and c gives the determinant. Conjugate symmetry supplies the corresponding entries below the diagonal.")),
                    Paragraph(Text("The second-order Taylor expansion at zero gives the variance as the limit of the power defect at c divided by h squared. For the mixed term, subtract the product of a and the quotient of c minus one by h from the symmetric difference quotient between a and b. The integral formulas bound the first and second derivatives on the entire real line. The symmetric quotient and the shifted value a therefore converge uniformly in t. At zero mean the variance and the corrected derivative give the centered coalescence curvature.")),
                    Paragraph(Text("A finite first absolute moment alone can give a divergent normalized determinant. Put total mass proportional to the inverse cube of n at each pair of odd atoms plus and minus (2n + 1) for n at least one, split equally. The law has finite first absolute moment and infinite second moment. Its characteristic function is real and vanishes at lag pi/2. Fatou's lemma applied to one minus the cosine divided by h squared makes the normalized power defect at zero diverge to positive infinity. The first moment bounds the mixed quotient. The determinant thus diverges at lag pi/2 after division by h squared.")),
                    Paragraph(Text("For the Fourier convention with argument 2 pi times the lag, the curvature is evaluated at 2 pi times the lag and multiplied by the square of 2 pi. The determinant is defined for every real probability law. In the scalar determinantal occupation model of intensity one, an occupation density between zero and one gives the determinant the interpretation of a three-point correlation. The result supplies the raw curvature input to spectral moment recovery."))),
                DescribeRole.Theorem))));
}
