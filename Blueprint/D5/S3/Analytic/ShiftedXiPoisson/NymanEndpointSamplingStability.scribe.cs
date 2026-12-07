using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanEndpointSamplingStabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/ShiftedXiPoisson/NymanEndpointSamplingStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Nyman sampling inverse has a nonzero rank-one limit after rescaling near a singular grid.",
        H("Sharp amplification near singular translated Nyman grids"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("translated-nyman-endpoint-coefficient"),
                DeclarationHandle.Create(Module + ".translated_endpoint_sqrt_slope"),
                H("The deepest node gives a positive square-root coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Fix M ≥ 2 strictly increasing offsets starting at zero, with last offset less "
                        + "than one. Let b be one minus the last offset. Let D(t) be the coefficient of "
                        + "degree M minus one in the interpolant of H(r) = (1 + √(1 − r))²/r² on depths "
                        + "t plus those offsets. "
                        + "As t approaches b from below, (D(t) − D(b))/√(b − t) tends to two divided by "
                        + "the product of all gaps between the last offset and each earlier offset. "
                        + "This constant is positive.")),
                    Paragraph(Text(
                        "The barycentric denominators do not change with translation. Writing "
                        + "s = √(b − t), the last numerator is (1 − s) to the power −2 and has derivative "
                        + "two at zero. Every other node stays in the interior and has zero derivative "
                        + "with respect to s at zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("translated-nyman-inverse-rank-one-limit"),
                DeclarationHandle.Create(Module + ".translated_scaled_inverse_limit"),
                H("Rescaling by the interpolation coefficient gives a rank-one operator limit"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences"),
                    LibraryNoteRef.Create("D5/L/Estimation/nist2010interpolation")),
                Blocks(
                    Paragraph(Text(
                        "Take M ≥ 2 ordered offsets as above and a singular admissible translate c "
                        + "with D(c) = 0 and 0 < c ≤ b. The forward map A(t) sends the M signed weights "
                        + "on multiplicities one through M to their Nyman coefficient readings. Its "
                        + "two-sided inverse exists at every admissible translate with D(t) nonzero. "
                        + "Both spaces carry the maximum norm.")),
                    Paragraph(Text(
                        "Let K(t) interpolate H, and let N(t,y) interpolate readings y divided at "
                        + "each node r by (1 + k)r² with k = (1 − √(1 − r))/(1 + √(1 − r)). "
                        + "In polynomial coordinates, the scaled inverse has polynomial "
                        + "L(t,y)(1 + X K(t)) − D(t) X N(t,y), where L(t,y) is the coefficient of "
                        + "degree M minus one in N(t,y). The two terms of degree M cancel.")),
                    Paragraph(Text(
                        "Along regular admissible translates tending to c, D(t) times the inverse "
                        + "converges in operator norm to y mapped to L(c,y) times v. The coordinates "
                        + "of v under the weight-to-polynomial map polynomialCoordinates are the first M "
                        + "coefficients of 1 + X K(c). The constant coefficient is one. Normalized "
                        + "samples of X to the power M minus one show that the functional L(c,·) is nonzero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("translated-nyman-interior-amplification"),
                DeclarationHandle.Create(Module + ".translated_interior_inverse_norm"),
                H("An interior singularity has inverse-distance amplification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "For odd M ≥ 3 and a singular interior translate c, the sampling inverse "
                        + "exists on a punctured neighborhood of c. Its operator norm multiplied by "
                        + "the distance from t to c tends to a strictly positive finite limit. "
                        + "The derivative of D at c has magnitude at least 2M. "
                        + "The limiting constant is the norm of the rank-one limit divided by that "
                        + "derivative magnitude."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("translated-nyman-endpoint-amplification"),
                DeclarationHandle.Create(Module + ".translated_endpoint_inverse_norm"),
                H("A singular right endpoint has inverse-square-root amplification"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(
                    Paragraph(Text(
                        "For M ≥ 2 and a singular right endpoint b, the sampling inverse exists for "
                        + "translates sufficiently close from the left. Its operator norm multiplied "
                        + "by √(b − t) tends to a strictly positive finite limit. The limiting constant "
                        + "is the norm of the rank-one limit divided by the positive square-root "
                        + "coefficient of D. The norms quantify worst-case errors in signed readings "
                        + "at the fixed finite support and fixed offsets."))),
                DescribeRole.Theorem)),
        []));
}
