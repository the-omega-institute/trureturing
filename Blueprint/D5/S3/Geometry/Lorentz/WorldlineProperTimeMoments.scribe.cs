using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class WorldlineProperTimeMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed mean velocity and mean square speed determine a sharp closed interval of proper times for finite causal inertial paths.",
        H("Proper time at prescribed velocity moments"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exact-proper-time-interval"),
                DeclarationHandle.Create("D5/S3/Geometry/Lorentz/WorldlineProperTimeMoments.properTime_moments"),
                H("Exact feasibility, range and endpoint equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Analysis/omegainstitute2026propersegments"),
                    LibraryNoteRef.Create("D5/L/Analysis/kunzingersaemann2018lorentzianlength"),
                    LibraryNoteRef.Create("D5/L/Convexity/rajbawasowicz2011strongconvexity")),
                Blocks(
                    Paragraph(Text("Work in a fixed inertial frame with light speed one. For elapsed time T > 0, a leg of duration t and velocity v contributes t times sqrt(1 - ||v||^2) to Minkowski proper time. Weights t/T sum to one. Conversely, positive weights w give durations Tw, with displacement Tm and proper time T times the weighted mean of the reciprocal Lorentz factor.")),
                    Paragraph(Text("In any nonzero real inner product space let m be the weighted vector mean, let a = ||m||, and let s be the weighted mean square speed. Feasibility is exactly a^2 <= s <= 1. Normalized proper time fills the closed interval from L to sqrt(1 - s). Here L = 1 - s for a <= s, and L = (1 - a) sqrt((1 - s)/(1 - 2a + s)) for s < a.")),
                    Paragraph(Text("The scalar weighted variance identity bounds the proper time above by sqrt(1 - s), with equality exactly at constant speed among positive-duration legs. The square-root chord gives the first lower branch, with equality exactly when each positive-duration leg is at rest or null.")),
                    Paragraph(Text("For s < a set u = (a - s)/(1 - a), so 0 < u <= a < 1. Multiply the tangent of sqrt((1+r)/(1-r)) at u by 1-r. This quadratic supports sqrt(1-r^2) on the closed speed interval. At r = 1 both sides are zero. Away from the null endpoint, strictness off u follows by squaring where the quadratic is positive and factoring out (r-u)^2. Its mean increases strictly with the mean speed, which is at least a. Equality requires every positive-duration speed to equal u or one and every velocity to align with m.")),
                    Paragraph(Text("Use the direction of m or any unit vector when m is zero. For positive s the upper witness uses signed speeds plus and minus sqrt(s), with weights (1 + a/sqrt(s))/2 and its complement. At s = 0 use one rest leg. For a <= s the lower witness uses speeds 0, 1, -1 with weights 1-s, (s+a)/2, (s-a)/2. For s < a it uses u and 1, with weight (1-a)/(1-u) on u. Mixing the endpoint lists preserves both moments and yields every intermediate time with at most five legs after erasing zero weights.")),
                    Paragraph(Text("When s = 1 all positive-duration legs are null and the interval is {0}. When s = a^2, all positive-duration velocities equal m and the time is sqrt(1-s). At a = s the rest-or-null equality criterion applies. The closed causal speed ball permits the null legs in the lower witnesses.")),
                    Paragraph(Text("The two equal-duration legs at velocities plus and minus 3/5 in Quantum Geometry §17.4 have a = 0 and s = 9/25. At T = 10 they attain the upper proper time 8. Rest for 32/5 and use opposite unit speeds for 9/5 each to reach the same displacement and second moment at the lower proper time 32/5.")),
                    Paragraph(Text("Kunzinger and Sämann give the time-separation reverse triangle inequality and causal curve length in §2. Rajba and Wąsowicz give a scalar variance correction to Jensen's inequality in Theorem 2.1. The moment-conditioned interval uses the finite Minkowski length, the quadratic support, and the projection bound for the vector mean."))),
                DescribeRole.Theorem)
        ), []));
}
