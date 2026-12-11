using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class WesleyFibonacciFourTermAvoidanceDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/wesley2025improved");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Colors = Call("Fin", D(2));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A rotation coloring avoids four-term arithmetic progressions with positive Fibonacci common difference.",
        H("Wesley's four-term Fibonacci-gap conjecture"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("two-coloring"),
                DeclarationHandle.Create("D5/S3/Arith/Additive/WesleyFibonacciFourTermAvoidance.two_coloring"),
                H("One two-coloring for the naturals and every initial interval"),
                StatementSource.FromAuthor(Disp(TwoColoring())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "The second conjunct of Conjecture 1 in §4.3 asserts that n(AP_F, 4; 2) is infinite. "
                        + "One coloring of the naturals with palette Fin 2 supplies both the global color classes and their restrictions to [1,N] for all natural N, including the empty interval at N = 0. "
                        + "The predicate HasAP asks for a positive start and a single gap in fibSet, with all four terms in the displayed color class. "
                        + "The gap set contains exactly the positive Fibonacci values.")),
                    Paragraph(Text(
                        "Let φ be the golden ratio and let α = (2 + φ)/5. The coloring uses the half-open intervals [0,1/2) and [1/2,1) for the fractional part of αn. "
                        + "The residues of 2Fₘ + Fₘ₊₁ modulo 5 repeat as 1, 3, 4, 2 starting at m = 0. "
                        + "The conjugate power estimate for m ≥ 4, together with the separate checks at m = 1, 2, 3, puts every positive-index Fibonacci phase δ strictly between 1/6 and 5/6.")),
                    Paragraph(Text(
                        "Two successive phases in the same half differ by δ if the step does not wrap and by δ − 1 if it wraps. "
                        + "The half-open endpoints force δ < 1/2 in the first case and δ > 1/2 in the second, so a fixed gap forces one case throughout. "
                        + "Three steps then give a displacement in absolute value greater than 1/2, which exceeds the distance between any two points in a color interval. "
                        + "A progression of one color in [1,N] would also lie in that global color class. The restriction therefore gives the finite-interval result."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wesley-2025-four-term-fibonacci-gap"),
                    ResolutionKind.Proved))),
        []));

    private static Formula Named(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Named(name), [.. args]);

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula TwoColoring()
    {
        var interval = new Formula.Apply(Seq(Named("Set"), Dot, Named("Icc")), [D(1), F.Id("N")]);
        var membership = new Formula.Relation(F.Id("n"), FormulaRelationOperator.MemberOf, interval);
        var hasColor = new Formula.Relation(
            new Formula.Apply(F.Id("c"), [F.Id("n")]), FormulaRelationOperator.Equal, F.Id("j"));

        Formula Avoidance(Formula predicate)
        {
            var colorClass = Seq(OpenBrace, F.Id("n"), Sp, Colon, Sp, Nat, Sp, Mid, Sp,
                predicate, CloseBrace);
            return Bind(FormulaQuantifier.ForAll, "j", Colors,
                Seq(Neg, Call("HasAP", Named("fibSet"), colorClass, D(4))));
        }

        var globalAvoidance = Avoidance(hasColor);
        var intervalAvoidance = Bind(FormulaQuantifier.ForAll, "N", Nat,
            Avoidance(Bind(FormulaQuantifier.Exists, "hn", membership, hasColor)));

        return Bind(FormulaQuantifier.Exists, "c", new Formula.TypeArrow(Nat, Colors),
            Seq(Open, globalAvoidance, Close, Sp, Land, Sp, Open, intervalAvoidance, Close));
    }
}
