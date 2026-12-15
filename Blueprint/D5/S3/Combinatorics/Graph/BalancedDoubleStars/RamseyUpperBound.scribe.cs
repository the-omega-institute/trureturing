using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BalancedDoubleStars;

internal sealed class RamseyUpperBoundDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyUpperBound";
    private const string LimitModule = "D5/S3/Combinatorics/Graph/BalancedDoubleStars/RamseyLimit";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/EdgeLabeling/khamsehsafareh2026doublestars");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The balanced three-color double-star threshold and its limiting ratio have upper bounds.",
        H("An upper bound for the balanced double-star Ramsey ratio"),
        Blocks(
            Node("ramsey_le_five_halves", "The finite threshold",
                FiniteBound(),
                "For each positive natural a, every three-coloring at order floor(5a/2)+2 contains "
                + "an ordinary D(a,a) with a common omitted color. Write s for the host order minus one "
                + "and k for s−2a. In an avoiding coloring an omitted-color degree above 2a forces every "
                + "neighbor in that graph to have degree at most a. Low-degree sets of different omitted "
                + "colors are disjoint. Two colors with high vertices would require more low vertices "
                + "than the host contains. At a low vertex, the omitted degrees sum to 2s > 5a, so "
                + "some other color must have a high vertex there. Applying this observation to a "
                + "neighbor of that high vertex forces a second high color. Thus every omitted degree "
                + "lies between a+1 and 2a. Each eligible ordered center pair then has at least k "
                + "common neighbors in the original color, by the available-leaf union condition. "
                + "Counting from a fixed endpoint bounds each original color degree below by s/4. "
                + "The three degrees sum to s, so each is at most s/2 and their squares sum to at "
                + "most 3s²/8. Over the whole host the ordered pairs demand at least 2nsk same-color "
                + "two-step walks. The upper count by middle vertices includes coincident endpoints "
                + "and is at most 3ns²/8. Since k ≥ s/5, the bounds contradict each other."),
            Node("ramsey_ratio_sup_le_five_halves", "The bound on the limiting ratio",
                LimitBound(),
                "For every natural m at least two, set a = m−1 in the finite bound. "
                + "Subtract one in the naturals, then coerce to the reals and divide by m. "
                + "Each resulting ratio is at most 5/2, so their real supremum is at most 5/2. "
                + "The convergence theorem identifies this supremum with the limit in Problem 9.2, "
                + "whose exact value remains open. The Reg readout for this theorem still lacks "
                + "a source binding certificate for the shifted ratio. "
                + "[Reg source binding gap](https://github.com/the-omega-institute/trureturing/issues/44353#issuecomment-7718447128).")),
        [DocumentEdge.Dependency.Create(GidRef.Create(LimitModule))]));

    private static DocumentBlock Node(string declaration, string title, Formula formula, string prose) =>
        Describe.Lean(DescribeId.Create("balanced-double-star-" + declaration.Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);

    private static Formula FiniteBound()
    {
        var a = F.Id("a");
        var product = new Formula.Binary(Num(5), FormulaBinaryOperator.Multiply, a);
        var floor = new Formula.Floor(new Formula.Fraction(product, Num(2)));
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("a"), Naturals,
            new Formula.Logic(AtMost(Num(1), a), FormulaLogicOperator.Implies,
                AtMost(R(a), new Formula.Binary(floor, FormulaBinaryOperator.Add, Num(2)))));
    }

    private static Formula LimitBound()
    {
        var m = F.Id("m");
        var a = Ascribed(new Formula.Binary(m, FormulaBinaryOperator.Subtract, Num(1)), Naturals);
        var numerator = Ascribed(new Formula.Binary(R(a), FormulaBinaryOperator.Subtract, Num(1)),
            Naturals);
        var ratio = new Formula.Fraction(Ascribed(numerator, Reals), Ascribed(m, Reals));
        var supremum = new Formula.Apply(Seq(Operatorname, Grp(F.Id("sup"))),
            [Seq(OpenBrace, ratio, Sp, Mid, Sp, m, Sp, InMacro, Sp, Naturals,
                Comma, Sp, AtMost(Num(2), m), CloseBrace)]);
        return AtMost(supremum, new Formula.Fraction(Ascribed(Num(5), Reals), Num(2)));
    }

    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));
    private static Formula Ascribed(Formula value, Formula type) =>
        Seq(Open, value, Sp, Colon, Sp, type, Close);
    private static Formula R(Formula a) => new Formula.Apply(F.Id("R"), [a]);
    private static Formula AtMost(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
}
