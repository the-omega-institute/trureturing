using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.BanachGeometry;

internal sealed class FiniteCircularProfileDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/BanachGeometry/FiniteCircularProfile.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Convexity/lizhaoli2026circularjordan");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sine profile of consecutive phase sums is maximized in aggregate by balanced part sizes.",
        H("Sine profiles and balanced phase counts"),
        Blocks(
            Paragraph(Text("Let m ≥ 2, α = π/m and ω = exp(2πi/m). Write g(s) = sin(sα)/sin α.")),
            Theorem("consecutive-phase-sum", "consecutive_sum", "Sum of consecutive phases",
                Seq(new Formula.Subscript(Sum, Seq(F.Id("k"), Sp, Lt, Sp, F.Id("s"))), Sp,
                    new Formula.Power(F.Id("e"), Seq(F.Id("i"), F.Id("c"))),
                    new Formula.Power(Omega, F.Id("k")), Sp, Eq, Sp,
                    new Formula.Power(F.Id("e"), Seq(F.Id("i"), Open, F.Id("c"), Plus,
                        Open, F.Id("s"), Minus, D(1), Close, Alpha, Close)),
                    F.Id("g"), Open, F.Id("s"), Close),
                "For every natural size s and real starting angle c, the geometric sum gives the displayed identity. For 0 ≤ s ≤ m, its modulus is g(s)."),
            Theorem("balanced-phase-counts", "profile_sum_le_balanced", "Balanced part sizes",
                Seq(new Formula.Subscript(Sum, F.Id("j")), Sp, F.Id("g"), Open,
                    new Formula.Subscript(F.Id("s"), F.Id("j")), Close, Sp, Leq, Sp,
                    Open, F.Id("n"), Minus, F.Id("r"), Close, F.Id("g"), Open, F.Id("q"), Close,
                    Plus, F.Id("r"), F.Id("g"), Open, F.Id("q"), Plus, D(1), Close),
                "For m ≥ 2 and n ≥ 1, let the n nonnegative integer sizes add to m, with q the integer quotient of m by n and r its remainder. Discrete differences of g decrease over 0 through m. When n > 1, the line through the values at q and q + 1 bounds the discrete profile from above. Summing the line gives the inequality. When n = 1, there is one part of size m.")),
        []));

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
