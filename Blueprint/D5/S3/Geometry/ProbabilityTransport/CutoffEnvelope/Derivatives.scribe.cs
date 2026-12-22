using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope;

internal sealed class DerivativesDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/Derivatives";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cutoff moment endpoints determine the ordinary one-sided derivatives of the fixed-slope optimum.",
        H("Moment differences and the one-sided slopes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-defect-interval"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_defect_interval"),
                H("All first-moment differences at an attaining pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a slope b for a continuous readout F on a nonempty compact real carrier K "
                        + "and a finite cap carried by K. Choose a point in K maximizing F(x) − b x and "
                        + "let d(x) be the difference between this maximum and the value of the affine readout at x. "
                        + "Feasible addition and removal have equal mass at most B, addition "
                        + "is carried by K, and removal is dominated by the cap.")),
                    Paragraph(Text(
                        "A qualifying cutoff τ is nonnegative. The cap mass where d > τ is at most B. "
                        + "When τ is positive, B is at most the cap mass where d ≥ τ. Use common mass m = B "
                        + "at a positive cutoff and m equal to the smaller of B and the total cap mass at "
                        + "zero cutoff. The removal uses the full strict tail and a dominated level-set fill "
                        + "of mass m minus the strict-tail mass. Its moment is the strict-tail integral of "
                        + "the coordinate plus the fill's moment. The compact carrier and continuity give "
                        + "attainment of the readout maximum and finiteness of the relevant integrals.")),
                    Paragraph(Text(
                        "Let T be the set of maximizers of the corrected readout on K. At mass m, the addition "
                        + "is carried by T and its moment endpoints are m times the least and greatest points "
                        + "of T. The removal endpoints are the strict-tail moment plus the least and greatest "
                        + "moments of a fill with the stated mass. The differences attained at the fixed-slope "
                        + "maximum form the closed interval from the least addition moment minus the greatest "
                        + "removal moment to the greatest addition moment minus the least removal moment. Common "
                        + "padding to m preserves the moment difference and corrected payoff of every slack "
                        + "attainer at zero cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("qualifying-cutoff-derivatives"),
                DeclarationHandle.Create(Gid + ".qualifying_cutoff_derivatives"),
                H("The ordinary left and right derivatives"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With the same compact carrier, readout, cap, budget and qualifying cutoff, the "
                    + "fixed-slope maximum is the envelope of affine payoffs indexed by the compact feasible "
                    + "moment and readout image. The ordinary left derivative is the least removal moment "
                    + "minus the greatest addition moment. The ordinary right derivative is the greatest "
                    + "removal moment minus the least addition moment. Both derivatives are zero when the common mass m specified above is zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("envelope-strong-convex-on"),
                DeclarationHandle.Create(Gid + ".envelope_strongConvexOn"),
                H("Strong convexity of the capped envelope in slope"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use a compact real interval, a finite supported removal cap and a nonnegative "
                        + "budget. Write m for the smaller of the budget and the cap mass. Suppose the "
                        + "readout has derivative g on the carrier and g(x) − g(y) ≤ M(y − x) for "
                        + "ordered coordinates x ≤ y and positive M. On the convex slope set of interest, "
                        + "each slope b has a maximizing coordinate x for F(x) − b x with g(x) = b. "
                        + "An interior maximizer satisfies this equality by Fermat's condition.")),
                    Paragraph(Text(
                        "Pad a maximizing pair at b to common mass m. Concentrate the addition at x "
                        + "and keep the same removal. For another slope c choose its stationary maximizer "
                        + "y. The two payoff comparisons and the derivative bound place x − (c − b)/M "
                        + "between x and y. The function F(t) + M t²/2 is convex on the carrier, so its "
                        + "tangent bound controls the readout at the moved addition atom.")),
                    Paragraph(Text(
                        "This feasible change adds m(c − b)²/(2M) to the affine support bound "
                        + "at b. Subtracting the quadratic with coefficient m/(2M) from the envelope "
                        + "gives a convex function on the slope set. The original envelope is strongly "
                        + "convex there with modulus m/M. The proof applies with zero common mass and "
                        + "allows ties and changes of the optimizing removal measure."))),
                DescribeRole.Theorem))));
}
