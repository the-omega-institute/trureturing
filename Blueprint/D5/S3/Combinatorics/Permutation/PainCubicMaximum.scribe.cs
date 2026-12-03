using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class PainCubicMaximumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Permutation/PainCubicMaximum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/pain2026cubicmaximum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The maximum signed cubic displacement on a finite symmetric group.",
        H("Pain’s cubic permutation maximum"),
        Blocks(
            Describe.Lean(DescribeId.Create("cubic-permutation-score"),
                DeclarationHandle.Create(Prefix + "score"), H("Cubic displacement"),
                StatementSource.FromAuthor(Disp(ScoreFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The score is the sum of the cubes of row index minus image index. Passing "
                    + "from the published one-based indices to Fin n subtracts one from both indices "
                    + "and preserves each signed difference."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cubic-shift-reverse"),
                DeclarationHandle.Create(Prefix + "IsShiftReverse"), H("The shift and reverse family"),
                StatementSource.FromAuthor(Disp(ShiftReverseFormula())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "The formal definition takes any natural number s. In Pain’s published range "
                    + "1 ≤ s ≤ floor(n/2), the one-line notation lists the images s+1 through n "
                    + "in increasing order, followed by s through 1 in decreasing order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cubic-permutation-maximum"),
                DeclarationHandle.Create(Prefix + "result"), H("Attainment and structure"),
                StatementSource.FromAuthor(Disp(ResultFormula())), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For n at least two, a member of Pain’s family with 1 ≤ s ≤ floor(n/2) "
                        + "attains the global maximum. Every maximizer for n at least three "
                        + "belongs to the family and satisfies 3s ≤ n+1. At n=1 the only score is zero.")),
                    Paragraph(Text(
                        "For rows i<j with images a and b, the gain from swapping the images is "
                        + "3(j−i)(b−a)(i+j−a−b). At a maximum this gain is nonpositive. The resulting "
                        + "pair inequalities force the least remaining image to occur at an endpoint "
                        + "of the remaining interval of rows.")),
                    Paragraph(Text(
                        "When the endpoints coincide, the singleton counts as a left deletion. "
                        + "With distinct endpoints, a right deletion after h earlier right deletions "
                        + "requires at least 2h+2 remaining rows. If a left deletion immediately "
                        + "preceded it, the pair inequality comparing that left row with the current "
                        + "right row would give at most 2h+1 remaining rows. The right deletions "
                        + "therefore form an initial segment. If there are s > 0 right deletions, "
                        + "the last gives 3s ≤ n+1. The s=1 permutation has positive score when "
                        + "n is at least three, which excludes the identity. For n=2 the "
                        + "transposition and identity both score zero."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("pain-2026-cubic-permutation-maximum"), ResolutionKind.Proved)))));

    private static Formula ScoreFormula()
    {
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula i = F.Id("i");
        Formula difference = Subtract(Call("IntCast", Call("val", i)),
            Call("IntCast", Call("val", Call("p", i))));
        Formula sum = Seq(Sum, Sp, Underscore, Grp(i, Sp, InMacro, Sp, Call("Fin", n)), Sp,
            new Formula.Power(Parenthesized(difference), D(3)));
        return All("n", Natural(), All("p", Perm(n), Eq(Call("score", p), sum)));
    }

    private static Formula ShiftReverseFormula()
    {
        Formula n = F.Id("n");
        Formula s = F.Id("s");
        Formula p = F.Id("p");
        Formula i = F.Id("i");
        Formula v = Call("val", i);
        Formula cutoff = Subtract(n, s);
        Formula piecewise = Seq(Begin, Grp(F.Id("cases")),
            Add(v, s), Sp, Amp, Sp, Seq(v, Sp, Lt, Sp, cutoff), RowBreak,
            Subtract(Subtract(n, D(1)), v), Sp, Amp, Sp, Le(cutoff, v),
            End, Grp(F.Id("cases")));
        Formula rows = All("i", Call("Fin", n), Eq(Call("val", Call("p", i)), piecewise));
        Formula definition = new Formula.Logic(Call("IsShiftReverse", s, p),
            FormulaLogicOperator.Iff, Parenthesized(rows));
        return All("n", Natural(), All("s", Natural(), All("p", Perm(n), definition)));
    }

    private static Formula ResultFormula()
    {
        Formula n = F.Id("n");
        Formula s = F.Id("s");
        Formula p = F.Id("p");
        Formula q = F.Id("q");
        Formula family = Call("IsShiftReverse", s, p);
        Formula max = All("q", Perm(n), Le(Call("score", q), Call("score", p)));
        Formula singleton = Imp(Eq(n, D(1)), All("p", Perm(n), Eq(Call("score", p), D(0))));
        Formula existence = Imp(Le(D(2), n), Ex("s", Natural(), And(Le(D(1), s),
            And(Le(s, Call("floor", new Formula.Fraction(n, D(2)))),
                Ex("p", Perm(n), And(family, Parenthesized(max)))))));
        Formula structure = Imp(Le(D(3), n), All("p", Perm(n), Imp(Parenthesized(max),
            Ex("s", Natural(), And(Le(D(1), s),
                And(Le(Multiply(D(3), s), Add(n, D(1))), family))))));
        return All("n", Natural(), And(Parenthesized(singleton),
            And(Parenthesized(existence), Parenthesized(structure))));
    }

    private static Formula Natural() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Perm(Formula n) => Call("Perm", Call("Fin", n));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Ex(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.And, b);
}
