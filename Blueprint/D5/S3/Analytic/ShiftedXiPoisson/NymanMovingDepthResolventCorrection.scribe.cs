using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanMovingDepthResolventCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The second correction at a moving depth",
        H("Center the three-node resolvent at its actual evaluation depth"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-depth-integral-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_integral_limit"),
                H("The centered integral has a limit for arbitrary shrinking gaps"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix k, let m = k+1 and N = pq(p+q), and let q tend to zero with 0 < p < q eventually. "
                        + "The evaluation depth x tends to x₀ < 1/2. Put a = 1−x and "
                        + "Gₐ(s) = (1+s)⁻²(a+s)⁻ᵐ. Write Dₐ = −Gₐ′(0) and "
                        + "Hₐ(s) = (Gₐ(s) − Gₐ(0) + sDₐ)/s² for s > 0. "
                        + "The quotient (NI(x) − 2Gₐ(0) + 2pqDₐ)/N tends to the half-line "
                        + "integral of H at a = 1−x₀ against du, with s = u² and prefactor 4/π.")),
                    Paragraph(Text(
                        "The constant and linear subtractions use the zeroth and second moments of the gap kernel. "
                        + "Taylor's theorem bounds H for 0 < s ≤ 1. Positivity and monotonicity of G "
                        + "bound the original difference quotient for s ≥ 1. Together they give a common "
                        + "integrable bound proportional to 1/(1+u²) for a ≥ 1/2. "
                        + "The remaining gap factor lies in [0,1] and tends pointwise to one for u > 0.")),
                    Paragraph(Text(
                        "Changing only Dₐ to D at the limiting depth changes the quotient by "
                        + "2(D at the limiting depth − Dₐ)/(p+q). The normalization therefore distinguishes "
                        + "depth changes on the scale p+q."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("moving-depth-pole-limit"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanMovingDepthResolventCorrection.moving_depth_pole_limit"),
                H("The actual derivative zero has the zero-depth coefficient after centering"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "For odd k, take any eventual family of derivative zeros in the admissible "
                        + "positive depth interval below the lowest upper node. The leading threshold law "
                        + "implies the zeros tend to zero. The exact balance identifies the integral "
                        + "with the scaled pole readout divided by the (k+2)-nd power of the zero. "
                        + "Subtract the constant and first correction at the actual zero. The resulting "
                        + "quotient tends to the same finite central-binomial sum as at fixed zero depth.")),
                    Paragraph(Text(
                        "The limit concerns the centered pole readout at the zero. An expansion of the "
                        + "zero itself as an explicit function of the gaps is a separate problem."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanZeroDepthResolventCorrection"))
        ]));
}
