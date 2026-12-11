using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedCappedCurvatureDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedCurvature";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Bound the joint curvature as the sampling cap shrinks",
        H("Curvature and physical depth errors at small caps"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-capped-curvature-bounds"),
                DeclarationHandle.Create(Module + ".weighted_capped_curvature_bounds"),
                H("The cap determines the fifth-power order of the joint curvature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a positive cap c at most one, nonnegative anchor and outer weights alpha "
                        + "and gamma, and a positive inner weight beta. A joint modulus m means that "
                        + "subtracting m times half the squared Euclidean norm from the transformed "
                        + "cost gives a convex function on the capped triangle. The modulus "
                        + "81 beta / (32 c to the fifth power) works. Every such modulus is at most "
                        + "128 (88 alpha + 256 beta + 16 gamma) / (c to the fifth power).")),
                    Paragraph(Text(
                        "The factors a and b - a in the denominator are each at most c. Normalizing "
                        + "them by c gives an inverse square curvature bound for their negative "
                        + "logarithms. The positive inner summand has a floor of 81 beta / (16 c cubed). "
                        + "The exponential tangent inequality converts the log curvature and the floor "
                        + "to joint curvature for the summand. The other weighted terms are convex.")),
                    Paragraph(Text(
                        "For the upper bound, evaluate the convexity inequality at the midpoint "
                        + "of (c / 4, c) and (c / 2, c). The quadratic term's second difference "
                        + "is proportional to c squared, and each endpoint cost is bounded by "
                        + "(88 alpha + 256 beta + 16 gamma) / c cubed. For fixed weights these "
                        + "bounds determine the small-cap power. The best constant remains open."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-scaled-capped-trial-certificate"),
                DeclarationHandle.Create(Module + ".weighted_scaled_capped_trial_certificate"),
                H("Scaled curvature sharpens the physical depth certificate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a scale t in (0, 1], take c = 1 - sqrt(1 - t) and use "
                        + "m = 81 beta / (32 c to the fifth power) in the capped trial certificate. "
                        + "A verified upper bound R on the adjusted Euclidean gradient and the "
                        + "multiplier times the cap slack control the transformed distance to the "
                        + "attained minimum. The same numerator divided by m bounds each physical "
                        + "depth error.")),
                    Paragraph(Text(
                        "At unit scale the modulus is 81 beta / 32. At the cap the physical "
                        + "error bound is 2 R / m. At scale 3/4 the cap is 1/2 and that bound "
                        + "is 32 times smaller than the bound using the unit-scale modulus "
                        + "with the same R.")),
                    Paragraph(Text(
                        "With weights (1, 1, 0), take t = 3/4 and the trial "
                        + "(3383422951/10000000000, 1/2). The multiplier 5968430041207/10000000000 "
                        + "makes each adjusted partial at most one millionth in absolute value. "
                        + "Exact rational evaluation gives a bound of 1/27000000 for each "
                        + "physical depth error."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedCappedTrial")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual"))
        ]));
}
