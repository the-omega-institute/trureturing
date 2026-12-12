using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class WesleyFibonacciFourColoringDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/wesley2025improved");
    private static readonly Formula Nat = Seq(Mathbb, Grp(F.Id("N")));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One four-coloring avoids monochromatic three-term Fibonacci diffsequences.",
        H("Three-term Fibonacci diffsequences in four colors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("result"),
                DeclarationHandle.Create("D5/S3/Arith/Additive/WesleyFibonacciFourColoring.result"),
                H("One four-coloring for every initial interval"),
                StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Wesley's arXiv:2211.05167v1, §4.3, Conjecture 11, p. 13, and INTEGERS 25 (2025), A29, §4.3, Conjecture 1, p. 16, give the statement “∆(F, 3; 4) = n(AP_F, 4; 2) = ∞.” "
                        + "Its first clause asserts that every finite interval [1,N] has an avoiding four-coloring. "
                        + "The theorem supplies a single natural-valued coloring with values 1 through 4. "
                        + "The predicate HasDiffSeq starts at a positive integer and allows independently chosen consecutive gaps from fibSet. "
                        + "Restricting the global color classes to [1,N] preserves avoidance.")),
                    Paragraph(Text(
                        "Put λ = 2 − √5 and α = 1/4 − λ/2. The recurrence u₀ = 0, u₁ = 1, uₘ₊₂ = 4uₘ₊₁ + uₘ gives F₃ₘ = 2uₘ. "
                        + "An auxiliary recurrence with initial values 2 and 1 gives 4αuₘ + 2λᵐ = hₘ, with residues 1 at odd indices and 2 at even indices modulo 4. "
                        + "The fractional displacement of each uₘ for m ≥ 1 lies strictly between 1/4 and 1/2. "
                        + "A step of that size within a single half of the unit circle cannot wrap, and two such steps exceed the width of a half. "
                        + "Combining the half-circle color at ⌊n/2⌋ + 1 with the parity of n forces any monochromatic gaps to be even, so halving them reduces to the uₘ obstruction."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("wesley-2025-three-term-fibonacci-diffsequence"),
                    ResolutionKind.Proved))),
        []));

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        Seq(Open, left, Close, Sp, Land, Sp, Open, right, Close);

    private static Formula ResultFormula()
    {
        var n = F.Id("n");
        var j = F.Id("j");
        var c = new Formula.Apply(F.Id("c"), [n]);
        var range = Bind(FormulaQuantifier.ForAll, "n", Nat, And(Le(D(1), c), Le(c, D(4))));
        var colorClass = Seq(OpenBrace, n, Sp, Colon, Sp, Nat, Sp, Mid, Sp, Eq(c, j), CloseBrace);
        var hasDiffSeq = new Formula.Apply(Seq(Operatorname, Grp(F.Id("HasDiffSeq"))),
            [F.Id("fibSet"), colorClass, D(3)]);
        var avoids = Bind(FormulaQuantifier.ForAll, "j", Nat,
            Seq(Le(D(1), j), Sp, Rightarrow, Sp, Le(j, D(4)), Sp, Rightarrow, Sp, Neg, hasDiffSeq));
        return Bind(FormulaQuantifier.Exists, "c", new Formula.TypeArrow(Nat, Nat), And(range, avoids));
    }
}
