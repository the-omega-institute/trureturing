using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PowerSeries;

internal sealed class DottieNewtonDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A weighted integral gives the exact Newton error at the cosine fixed point and the sharp quadratic bounds on the unit interval.",
        H("Sharp Newton error for the cosine fixed point"),
        Blocks(Describe.Lean(
            DescribeId.Create("dottie-sharp-newton-error"),
            DeclarationHandle.Create("D5/S3/Analytic/PowerSeries/DottieNewton.sharp_newton_error"),
            H("The exact error factor decreases strictly on the unit interval"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/AnalyticClosure/salov2012dottie"),
                LibraryNoteRef.Create("D5/L/AnalyticClosure/ortega1968newton")),
            Blocks(
                Paragraph(Text("Let α be the unique real fixed point of cosine, supplied by DottieIteration. "
                    + "For the Newton map N(x) = x − (x − cos x)/(1 + sin x), the denominator is at least "
                    + "one on [0, 1]. The error equals Q(x)(x − α)² there, where Q(x) is the integral of "
                    + "t cos(α + t(x − α)) from t = 0 to 1 divided by 1 + sin x. The identity follows by "
                    + "integrating the derivative of (u − α) sin u + cos u along the segment from α to x.")),
                Paragraph(Text("The integrand depends continuously on x and t. The numerator is positive and "
                    + "strictly decreases with x because cosine decreases on [0, 1] and the weight is positive "
                    + "for t > 0. The positive denominator increases, so Q is continuous and strictly decreasing "
                    + "through α, where Q(α) = α/[2(1 + sin α)].")),
                Paragraph(Text("The greatest uniform lower coefficient is Q(1) = (N(1) − α)/(1 − α)². "
                    + "The least uniform upper coefficient is Q(0) = (1 − α)/α². At a nonfixed seed, "
                    + "the lower bound has equality only at 1 and the upper bound only at 0. On [α, 1] "
                    + "the least upper coefficient is Q(α). Every seed strictly above α has a smaller "
                    + "coefficient, and coefficients along the orbit from 1 approach Q(α).")),
                Paragraph(Text("The exact first image of [0, 1] is [α, 1]. The root stays fixed, 0 maps to 1, "
                    + "and every other nonfixed seed lands strictly between α and 1. Above α, the positive "
                    + "residual makes N(x) < x. Every nonfixed orbit stays strictly above α and decreases "
                    + "strictly from its first iterate onward. The bound Q(x) ≤ 1/2 gives convergence, "
                    + "and continuity gives Q(α) as the limit of the successive quadratic error ratios."))),
            DescribeRole.Theorem))));
}
