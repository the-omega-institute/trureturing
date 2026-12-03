using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanVaryingEndpointThresholdCorrectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First correction to the three-node Nyman resolvent",
        H("The first correction for two shrinking endpoint gaps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-resolvent-first-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.scaled_integral_first_correction"),
                H("The normalized resolvent has a first correction of order pq"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "Fix a natural order k. Suppose q tends to zero as ε tends to zero from above, "
                        + "and 0 < p < q eventually. Let the evaluation depth x tend to ξ < 1/2. "
                        + "Write N = pq(p+q) and I for the integral term of the three-node residual, "
                        + "including its factor 4/π. Then [2(1−x)^−(k+1)−NI]/(pq) tends to "
                        + "2[2(1−ξ)^−(k+1)+(k+1)(1−ξ)^−(k+2)].")),
                    Paragraph(Text(
                        "Subtract the smooth factor's value at spectral coordinate u from its value at zero. The difference "
                        + "is the square of the spectral coordinate times a continuous function. The "
                        + "value of that continuous factor at zero follows from a finite geometric sum. "
                        + "Rescale the resulting weighted kernel by q. At r=p/q, its density is "
                        + "(1+r)w²/[(r²+w²)(1+w²)]. It has mass π/2 and is bounded by "
                        + "2/(1+w²). Dominated convergence for the difference from the limiting smooth "
                        + "factor uses this common bound for every ratio in (0, 1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("threshold-pole-first-correction"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdCorrection.pole_balance_first_correction"),
                H("The normalized pole balance at the derivative zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "Take any eventual family of zeros z inside (0, 1−q²) for the k-th derivative "
                    + "of the residual. A zero implies that k is odd because the even-order "
                    + "derivative is strictly negative on this interval. The leading scale "
                    + "forces z to zero. In the first correction, evaluate at x=z and substitute "
                    + "the pole term for the integral by the equality at the zero. In the Lean "
                    + "formula scaledPole includes the factor z^(k+2). The limit is 2(k+3). "
                    + "This compares the two terms in the balance while keeping the actual "
                    + "evaluation depth and both endpoint depths."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanThreeEndpointThresholdScale")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanVaryingEndpointThresholdScale"))
        ]));
}
