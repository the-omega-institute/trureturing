using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Distances;

internal sealed class SignedRootMarginDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/Distances/SignedRootMargin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The squared norm above the signed-pair separation threshold controls displacement from an equally spaced profile.",
        H("Stability of the signed-pair margin"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("pair-margin"),
                DeclarationHandle.Create(Prefix + "HasMargin"),
                H("A margin for signed coordinate sums"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A real vector has margin g if every pair of distinct coordinates has both the absolute value "
                    + "of its sum and the absolute value of its difference at least g."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("margin-stability"),
                DeclarationHandle.Create(Prefix + "margin_stability"),
                H("Excess squared norm bounds the distance from equal spacing"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Order the coordinate magnitudes. For any two real numbers, one of the absolute values "
                        + "of their sum and their difference is the absolute difference between their magnitudes. "
                        + "Consecutive magnitudes in the ordering therefore differ by at least g. "
                        + "Starting at index zero, the magnitude at index i is at least i times g.")),
                    Paragraph(Text(
                        "Write each ordered magnitude as its equally spaced value plus a nonnegative excess. "
                        + "Its square equals the sum of the squares of those two pieces plus their nonnegative "
                        + "cross term. Summing gives the distance estimate. The equally spaced vector satisfies "
                        + "every signed-pair constraint and has zero displacement."))),
                DescribeRole.Theorem))));

    private static Formula Bind(FormulaQuantifier q, string variable, Formula domain, Formula body) =>
        new Formula.Bind(q, FormulaIdentifier.Create(variable), domain, body);

    private static Formula All(string variable, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, variable, domain, body);

    private static Formula And(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.And, b);
    private static Formula Imp(Formula a, Formula b) => new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Apply(Formula f, Formula argument) => new Formula.Apply(f, [argument]);
    private static Formula Square(Formula a) => new Formula.Power(a, Num(2));
    private static Formula Magnitude(Formula a) => new Formula.Absolute(a);

    private static Formula Statement()
    {
        Formula n = Id("n"), x = Id("x"), g = Id("g"), i = Id("i"), j = Id("j"), p = Id("p");
        Formula real = Call("Real"), indices = Call("Fin", Add(n, Num(1)));
        Formula xAt(Formula index) => Apply(x, index);
        Formula yAt(Formula index) => Magnitude(xAt(Apply(p, index)));
        Formula profile(Formula index) => Multiply(index, g);
        Formula sum(Formula term) => F.Seq(new Formula.Subscript(F.Sum, i), F.Open, term, F.Close);
        Formula ordered = All("i", indices, All("j", indices, Imp(Le(i, j), Le(yAt(i), yAt(j)))));
        Formula cost = sum(Add(Square(Subtract(yAt(i), profile(i))), Square(profile(i))));
        Formula sorted = Bind(FormulaQuantifier.Exists, "p", Call("Perm", indices),
            And(ordered, Le(cost, sum(Square(xAt(i))))));
        Formula attained = All("i", indices, All("j", indices, Imp(NotEqual(i, j),
            And(Le(g, Magnitude(Add(profile(i), profile(j)))),
                Le(g, Magnitude(Subtract(profile(i), profile(j))))))));
        return All("n", Call("Nat"), All("x", new Formula.TypeArrow(indices, real), All("g", real,
            Imp(And(Le(Num(0), g), Call("HasMargin", x, g)), And(sorted, attained)))));
    }
}
