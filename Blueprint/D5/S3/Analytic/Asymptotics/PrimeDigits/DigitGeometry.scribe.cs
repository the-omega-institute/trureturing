using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Asymptotics.PrimeDigits;

internal sealed class DigitGeometryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/hyman2026leadingdigitsprimes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).",
        H("Decimal decade and significand"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-digits-digitgeometry"),
                DeclarationHandle.Create(Module + ".η_bounds"),
                H("Decimal decade and significand"),
                StatementSource.FromAuthor(Disp(Statement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("K(N) is the natural floor of the base-ten logarithm and equals the integer floor for N at least 1. The significand eta(N) is N divided by 10 to the power K(N).")),
                    Paragraph(Text("The leading-digit weight is the indicator of the union of the half-open intervals from d times 10 to the power j to (d+1) times the same power, for every integer j. Hyman's formulas use m equal to the floor of the significand and f equal to its fractional part. At an integral significand the current partial interval has length zero."))),
                DescribeRole.Theorem))));

    private static Formula Statement() =>
        Seq(Forall, Sp, F.Id("N"), Sp, InMacro, Sp, Seq(Mathbb, Grp(F.Id("R"))), Comma, Sp, Seq(Seq(D(1), Sp,
            Leq, Sp, F.Id("N")), Sp, Longrightarrow, Sp, Seq(D(1), Sp, Leq, Sp, new Formula.Apply(F.Id("eta"),
            [F.Id("N")]), Sp, Lt, Sp, D(1, 0))));
}
