using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ReciprocalMassDistanceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/ReciprocalMassDistance";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The essential upper endpoint determines the reciprocal cost of cancelling ordinary mass.",
        H("Reciprocal distance to zero ordinary mass"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("distance-eq-div-essential-endpoint"),
                DeclarationHandle.Create(Gid + ".distance_eq_div_essential_endpoint"),
                H("Exact reciprocal distance for a finite carrier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take a nonzero finite carrier on a strictly positive ray and an integrable "
                        + "density. Its reciprocal distance to densities with zero ordinary integral "
                        + "is the infimum of the reciprocal norms of their differences.")),
                    Paragraph(Text(
                        "For a finite essential upper endpoint, the distance is the absolute ordinary "
                        + "integral divided by that endpoint. Pointwise multiplication by time bounds "
                        + "the ordinary integral from above. A constant correction on each positive "
                        + "upper tail approaches equality. If the upper endpoint is infinite, the "
                        + "infimum is zero. In Lean, ENNReal.toReal sends the infinite endpoint to "
                        + "zero, and real division satisfies x / 0 = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("stable-mass-zero-iff-unrestricted"),
                DeclarationHandle.Create(Gid + ".stable_mass_zero_iff_unrestricted_of_unbounded"),
                H("Conservation preserves the unrestricted comparison on an unbounded carrier"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Assume every open upper ray has positive carrier mass. Take an integrable "
                        + "density and a proposed threshold on a closed band above the positive "
                        + "lower bound of the finite carrier. At every positive reciprocal budget, "
                        + "robustness under all signed integrable errors is equivalent to robustness "
                        + "under those with zero ordinary integral.")),
                    Paragraph(Text(
                        "A far-tail correction removes the ordinary mass at arbitrarily small "
                        + "reciprocal cost. Rescaling preserves the original budget. Each residual "
                        + "gap is continuous in reciprocal norm because its hinge difference is "
                        + "bounded by the distance between the thresholds."))),
                DescribeRole.Theorem))));
}
