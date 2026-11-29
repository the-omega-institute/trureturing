using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class CubicClockOnePoleToleranceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How much real-clock error can hide a single pole?",
        H("The one-pole tolerance for cubic clocks"),
        Blocks(Describe.Lean(DescribeId.Create("cubic-clock-one-pole-tolerance"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/CubicClockOnePoleTolerance.cubic_clock_one_pole_tolerance"),
            H("Exact tolerance with the conjugate clocks fixed"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let d and n be the consecutive differences of the three real "
                    + "coefficients m0, m1 and m2 in the cubic-clock interpolant. Suppose d, d−n "
                    + "and d+n are positive. A positive one-pole fit with pole in (−1,1) "
                    + "matches the conjugate clocks and meets the real-clock error tolerance "
                    + "exactly when its pole is n/d, its mass is d squared divided by d−n, "
                    + "and the tolerance is at least three times the absolute two-by-two "
                    + "Hankel determinant divided by d−n.")),
                Paragraph(Text("Matching the conjugate readings means matching the two consecutive "
                    + "coefficient differences. The three remaining coefficient errors are equal. "
                    + "Evaluating at 1 adds those three errors, giving three times the difference "
                    + "between the original mass and the fitted mass.")),
                Paragraph(Text("The scalar cube-root example in Omega Unification, Chapter 14, "
                    + "has the exact real-clock threshold 3/272. The conjugate clocks read the same "
                    + "on the one-, two-, and three-pole models in that example."))),
            DescribeRole.Theorem)),
        []));
}
