using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.Asymptotic;

internal sealed class HannaA092687Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/Asymptotic/HannaA092687.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/hanna2004a092687");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real nth roots of OEIS A092687 converge to three.",
        H("The root limit of OEIS A092687"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hanna-a092687-sequence"),
                DeclarationHandle.Create(Prefix + "sequence"),
                H("Hanna's recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The natural-valued sequence starts at a(0)=1. For every positive natural n, "
                    + "sum choose(n−k,k) times 2 to the power n−2k times a(k) over the natural indices "
                    + "0 through floor(n/2), inclusive. All those indices are less than n. "
                    + "The triangle A092686 has row n of length n+1. The first entry of its convolved row n "
                    + "aligns with the last entry of the original row n, so the endpoints coincide. "
                    + "The remaining entries give T(n+1,k)=2T(n,k)+T(n,k+1), taking the entry beyond the row to be zero. "
                    + "Expanding toward the diagonal counts k column increments and n−2k same-column steps "
                    + "in choose(n−k,k) orders. This recovers the recurrence for the common endpoints."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hanna-a092687-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The full real root limit"),
                StatementSource.FromAuthor(Disp(LimitFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Let S(n) be the same sum with a(k) replaced by 3 to the power k. "
                        + "Pascal's identity gives S(n+2)=2S(n+1)+3S(n), with S(0)=1 and S(1)=2. "
                        + "Induction gives (2/3) times 3 to the power n at most S(n), and S(n) at most 3 to the power n.")),
                    Paragraph(Text(
                        "Strong induction bounds a(n) from above by 3 to the power n. "
                        + "For n at least two, every summation index satisfies 2(k+1)≤n+2. "
                        + "The inductive lower bounds then give a(n)≥2S(n)/(n+2)≥3 to the power n divided by n+1. "
                        + "Both base indices satisfy the same bounds. Replacing n+1 by 3n+1 in the lower bound "
                        + "permits the existing degree-root limit for that denominator. "
                        + "For positive n the real nth root is between 3 divided by the nth root of 3n+1 and 3."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oeis-a092687-root-limit"), ResolutionKind.Proved)))));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula Cast(Formula value, Formula type) =>
        Parenthesized(Seq(value, Colon, Sp, type));

    private static Formula LimitFormula()
    {
        var n = F.Id("n");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var reals = Seq(Mathbb, Grp(F.Id("R")));
        var value = new Formula.Apply(Named("sequence"), [n]);
        var root = new Formula.Power(Cast(value, reals), new Formula.Fraction(D(1), Cast(n, reals)));
        var function = Parenthesized(Seq(F.Id("fun"), Sp, Cast(n, naturals), Sp, Mapsto, Sp, root));
        return new Formula.Apply(Named("Tendsto"), [function, Named("atTop"), new Formula.Apply(Named("nhds"), [D(3)])]);
    }
}
