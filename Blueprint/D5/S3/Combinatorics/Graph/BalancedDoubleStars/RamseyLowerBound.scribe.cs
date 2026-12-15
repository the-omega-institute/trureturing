using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class RamseyLowerBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLowerBound";
    private const string Limit = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit";
    private const string Upper = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound";
    private const string Coloring = "D5/S3/Combinatorics/Graph/DoubleStars/StarDominantThreeColor";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The Greenwood–Gleason coloring bounds the balanced three-color double-star threshold from below.",
        H("A lower bound for the balanced double-star Ramsey ratio"),
        Blocks(
            Node("ramsey_ge_sixteen_class", "The finite threshold", FiniteBound(),
                "R(a) is the least complete host order forcing an ordinary copy of D(a,a) "
                + "with one color omitted on all tree edges. For a ≥ 7, take q = floor((2a+1)/14) "
                + "and N = 2a+1+2q. Partition the host by residues modulo sixteen. "
                + "Color between classes by the Greenwood–Gleason cubic-coset coloring of GF(16) "
                + "and use color zero within classes. Since 16q ≤ N, every residue class has at "
                + "least q vertices. For an eligible center edge, distinct center classes have "
                + "two common neighbor classes in the omitted color. Equal center classes have "
                + "five such classes. The centers and at least 2q common neighbors are unavailable "
                + "as leaves. The remaining vertices number at most 2a−1, below the 2a distinct "
                + "leaves needed. This host avoids the copy and gives R(a) ≥ N+1. "
                + "[Greenwood and Gleason, Section 4, Theorem 4](https://doi.org/10.4153/CJM-1955-001-4)."),
            Node("sixteen_sevenths_le_ramsey_ratio_sup", "The bound on the limiting ratio", LimitBound(),
                "The natural quotient in the finite bound gives 16a ≤ 7R(a) for every a ≥ 7. "
                + "Casting that inequality and dividing by 7a bounds the real ratio R(a)/a "
                + "from below by 16/7. The convergence theorem transfers the eventual "
                + "bound to its exact real supremum. Both predecessor subtractions in the "
                + "supremum are in the naturals, before the numerator is cast. "
                + "Together with the upper bound 5/2, this places the limit in [16/7, 5/2]. "
                + "The exact value remains open. "
                + "[Problem 9.2](https://arxiv.org/html/2612.18292v1#S9.Thmtheorem2).")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Limit)),
            DocumentEdge.Dependency.Create(GidRef.Create(Upper)),
            DocumentEdge.Dependency.Create(GidRef.Create(Coloring))
        ]));

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("balanced-double-star-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula FiniteBound()
    {
        var a = F.Id("a");
        var twiceA = Multiply(Num(2), a);
        var floor = new Formula.Floor(new Formula.Fraction(Add(twiceA, Num(1)), Num(14)));
        var bound = Add(Add(twiceA, Num(2)), Multiply(Num(2), floor));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("a"), Naturals,
            new Formula.Logic(AtMost(Num(7), a), FormulaLogicOperator.Implies, AtMost(bound, R(a))));
    }

    private static Formula LimitBound()
    {
        var m = F.Id("m");
        var a = Ascribed(Subtract(m, Num(1)), Naturals);
        var numerator = Ascribed(Subtract(R(a), Num(1)), Naturals);
        var ratio = new Formula.Fraction(Ascribed(numerator, Reals), Ascribed(m, Reals));
        var supremum = new Formula.Apply(Seq(Operatorname, Grp(F.Id("sup"))),
            [Seq(OpenBrace, ratio, Sp, Mid, Sp, m, Sp, InMacro, Sp, Naturals,
                Comma, Sp, AtMost(Num(2), m), CloseBrace)]);
        return AtMost(new Formula.Fraction(Ascribed(Num(16), Reals), Num(7)), supremum);
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Ascribed(Formula value, Formula type) =>
        Seq(Open, value, Sp, Colon, Sp, type, Close);
    private static Formula R(Formula a) => new Formula.Apply(F.Id("R"), [a]);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Multiply(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Subtract(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
