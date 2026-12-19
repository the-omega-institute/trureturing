using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class ReciprocalMomentCorrectionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/ReciprocalMomentCorrection";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quantile integrals give the attainable reciprocal moments of a bounded signed profile.",
        H("Reciprocal moments and uniform survival correction"),
        Blocks(
            Describe.Lean(DescribeId.Create("reciprocal-moment-interval"),
                DeclarationHandle.Create(Gid + ".reciprocal_moment_iff"),
                H("Attainable reciprocal moments"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let μ be a finite measure on the real line carried by [b,∞) for b > 0. "
                        + "Fix a nonnegative cap Δ, a signed mass d, and nonnegative budgets P and N "
                        + "for the integrals of the positive and negative parts. Write C = Δ μ(ℝ). "
                        + "A measurable h with |h| ≤ Δ almost everywhere, integral d, part integrals "
                        + "at most P and N, and reciprocal moment r given by the μ-integral of h(w)/w "
                        + "exists exactly when |d| ≤ C, "
                        + "d ≤ P, −d ≤ N, and r lies in the closed interval from −U(−d,N,P) to U(d,P,N).")),
                    Paragraph(Text(
                        "For positive C, let p be the minimum of P, N+d and (C+d)/2, and let n = p−d. "
                        + "The upper endpoint U(d,P,N) is C times the integral of the quantile "
                        + "of the normalized reciprocal law over (1−p/C,1) minus C times its "
                        + "integral over (0,n/C). Under the feasibility inequalities, zero "
                        + "capacity gives only the zero moment.")),
                    Paragraph(Text(
                        "The upper and lower rank bands put positive mass on large reciprocal "
                        + "values and negative mass on small ones. Comparing each part with its "
                        + "band at the corresponding cutoff gives the upper bound. Mapping the "
                        + "signed rank profile to the reciprocal law and then back by inversion "
                        + "attains the bound. An atom can share contributions from both bands, "
                        + "and cancellation only decreases the two part integrals. Sign reversal "
                        + "gives the lower bound. Convex combinations attain the entire interval."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("minimax-window-correction"),
                DeclarationHandle.Create(Gid + ".exists_minimax_correction"),
                H("Least uniform correction on a threshold window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take 0 < a < b and the same support, cap and budgets. Assume the three "
                        + "mass feasibility inequalities. Let r be 2d/(a+b) clipped to the "
                        + "attainable reciprocal-moment interval and put E = max(|d−ar|, |d−br|). "
                        + "A measurable profile exists that obeys the cap, signed mass and "
                        + "part budgets with reciprocal moment r. Its correction, the integral "
                        + "of h(w) max(1−t/w,0), has magnitude at most E across [a,b] and "
                        + "equals E in magnitude at a threshold in that window. Every feasible "
                        + "profile with reciprocal moment s has absolute correction at least E + a |s − r| "
                        + "at some threshold in the window.")),
                    Paragraph(Text(
                        "On this window the support condition makes the correction affine "
                        + "in t. Its largest absolute value occurs at an endpoint. The maximum "
                        + "of the two endpoint magnitudes decreases up to the balancing moment "
                        + "and increases after it, with a change of at least a times the change in moment. "
                        + "Every optimal profile therefore has moment r. Clipping the balancing moment and using the attainable "
                        + "interval gives an optimizing profile. The support condition guarantees the affine "
                        + "formula for t ≤ b, including an atom at b. Above b the positive part "
                        + "can truncate the integrand and the formula can fail.")),
                    Paragraph(Text(
                        "For a fixed window profile and a reference probability law, take μ to "
                        + "be the unnormalized reference measure on the complement in sector time. "
                        + "If the window part integrals are p and n and the global part budget is M, "
                        + "the zero-mean extension requires d = n−p, P = M−p and N = M−n. "
                        + "When these remaining budgets are nonnegative and the complement meets "
                        + "the support condition, E minimizes its own survival contribution."))),
                DescribeRole.Theorem))));
}
