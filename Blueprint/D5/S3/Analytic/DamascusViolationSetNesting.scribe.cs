using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class DamascusViolationSetNestingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/DamascusViolationSetNesting.";
    private const string Slug = "sujsuntinukul-chesneau-2026-damascus-violation-set-question-iii";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Estimation/sujsuntinukulchesneau2026damascus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At dimension four, a positive product-one tuple violates the Damascus inequality at exponent eight and satisfies it at exponent nine.",
        H("Nesting of the Damascus violation sets"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("damascus-nesting-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Increasing violation sets in arbitrary dimension"),
                StatementSource.FromAuthor(Disp(Seq(F.Id("claim"), Sp, Eq, Sp, Open, ClaimBody(), Close))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "In Section 5, page 19, Sujsuntinukul and Chesneau ask “In addition to the above, it is natural to ask "
                    + "whether analogous structural properties hold for I_n^m when m is arbitrary. Can one prove or disprove "
                    + "that I_n^m (i) stays uniformly away from 1, (ii) is bounded, or (iii) forms an increasing family in n?” "
                    + "The positive natural numbers m and n range over dimensions and exponents. Adjacent inclusion at every "
                    + "positive n is equivalent by transitivity to inclusion for every pair of positive exponents n ≤ n′ at fixed m. "
                    + "I(n,m) reuses the violation set in DamascusViolationSetBoundedness. Its elements have m positive real "
                    + "coordinates with product one and strictly positive sum of (x^n − 1)/(x^(n+1) + 1)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("damascus-nesting-refutation"), DeclarationHandle.Create(Prefix + "result"),
                H("A counterexample at exponents eight and nine"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The four positive coordinates (5/3, 5/3, 3/8, 24/25) have product one. "
                    + "At n = 8 the sum is 1585862654737336883983/396530971711704874294201 > 0. "
                    + "At n = 9 the sum is −3110526751135746726034186747/837495675580021738641512876201 < 0. "
                    + "The tuple therefore belongs to I(8,4) and fails to belong to I(9,4), refuting the inclusion required "
                    + "at m = 4 and n = 8. "
                    + "The separate three-coordinate Conjecture 5.5 concerns the case m = 3."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(Slug), ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        Formula m = F.Id("m"), n = F.Id("n");
        Formula nat = Seq(Mathbb, Grp(F.Id("N")));
        Formula next = new Formula.Binary(n, FormulaBinaryOperator.Add, D(1));
        return Seq(Forall, Sp, m, Sp, n, Sp, Colon, Sp, nat, Comma, Sp,
            D(1), Sp, Le, Sp, m, Sp, To, Sp,
            D(1), Sp, Le, Sp, n, Sp, To, Sp,
            I(n, m), Sp, Subseteq, Sp, I(next, m));
    }

    private static Formula I(Formula exponent, Formula dimension) =>
        new Formula.FunctionCall(FormulaIdentifier.Create("I"), [exponent, dimension]);
}
