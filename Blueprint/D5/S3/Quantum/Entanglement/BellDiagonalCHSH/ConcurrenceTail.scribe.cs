using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.BellDiagonalCHSH;

internal sealed class ConcurrenceTailDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Concurrence tail probabilities and conditional CHSH moments for Bell-diagonal states.",
        H("Strict concurrence tails in the physical Bell tetrahedron"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("concurrence-tail-volume"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_volume_normalized"),
                H("Volume above a concurrence threshold"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("P"), F.Open, F.Id("C"), F.Gt, F.Id("a"), F.Close, F.Eq,
                    F.Frac, F.Grp(F.Id("V"), F.Open, F.Id("A"), F.Underscore, F.Id("a"), F.Close),
                    F.Grp(F.Id("V"), F.Open, F.Id("T"), F.Close)))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("Use three-dimensional correlation volume divided by the volume of the " +
                        "physical Bell tetrahedron. For a nonnegative threshold a below one, the strict " +
                        "concurrence tail consists of four disjoint caps. In each cap the winning Bell weight " +
                        "is strictly greater than (1+a)/2. The four nonnegative weights sum to one.")),
                    Paragraph(Text("Reflect each cap by the signs of its Bell vertex. At concurrence c its " +
                        "projection in the first two coordinates has area (1−c)²/2. The sum of the three " +
                        "coordinates is 1+2c, so the volume of one cap is the integral of (1−c)² from a to " +
                        "one. Thus the normalized volume is 1 for a<0, (1−a)³/2 for 0≤a<1, and 0 for a≥1. " +
                        "Here A is the strict concurrence tail and T is the tetrahedron."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("concurrence-tail-score-second-moment"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/BellDiagonalCHSH/ConcurrenceTail.concurrenceTail_score_second_moment"),
                H("Squared CHSH half-score above a concurrence threshold"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Id("a"), F.Lt, F.D(1), F.Implies, F.Sp, F.Frac,
                    F.Grp(F.Int, F.Underscore, F.Grp(F.Id("A"), F.Underscore, F.Id("a")),
                        F.Id("Q"), F.Thin, F.Id("dV")),
                    F.Grp(F.Id("V"), F.Open, F.Id("A"), F.Underscore, F.Id("a"), F.Close),
                    F.Eq, F.Id("M"), F.Open, F.Id("a"), F.Close))),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/ProcessReconstruction/horodecki1995violating")),
                Blocks(
                    Paragraph(Text("The numerator is the integral of the squared optimized CHSH half-score over " +
                        "the strict concurrence tail. The denominator is the volume of that event and is " +
                        "positive for all thresholds below one.")),
                    Paragraph(Text("For a nonnegative threshold below one, weight the projected slice mean " +
                        "(19c²+22c+13)/27 by (1−c)² and integrate from a to one. The four equal cap " +
                        "contributions cancel in the ratio. The resulting mean M(a) is (19a²+37a+34)/45. " +
                        "A negative threshold gives the ambient " +
                        "tetrahedron mean 47/90."))),
                DescribeRole.Theorem))));
}
