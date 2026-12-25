using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Diagonal.Lawvere;

internal sealed class UniversalDiagonalTableDocument : IScribeDocumentDefinition
{
    private const string DeclarationPrefix = "D5/S0/Diagonal/Lawvere/UniversalDiagonalTable.";

    public DocumentDefinition Create()
    {
        var a = Id("a");
        var p = Id("p");
        var y = Id("y");
        var codes = Id("A");
        var values = Id("B");
        var selfMap = new Formula.TypeArrow(values, values);
        var type = new Formula.NamedConstant(FormulaIdentifier.Create("Type"));
        Formula.BoundVariable[] types =
        [
            Bound("A", new Formula.Subscript(type, Id("u"))),
            Bound("B", new Formula.Subscript(type, Id("v"))),
        ];

        var hasFixedPoint = new Formula.BindMany(
            FormulaQuantifier.Exists, [Bound("y", values)], Equal(Call("s", y), y));
        var caught = new Formula.BindMany(
            FormulaQuantifier.Exists, [Bound("p", codes)],
            new Formula.BindMany(
                FormulaQuantifier.ForAll, [Bound("a", codes)],
                Equal(Call("T", p, a), Call("s", Call("T", a, a)))));
        var tableExists = new Formula.BindMany(
            FormulaQuantifier.Exists,
            [Bound("T", new Formula.TypeArrow(codes, FunctionType(codes, values)))],
            new Formula.BindMany(
                FormulaQuantifier.ForAll, [Bound("s", selfMap)],
                new Formula.Logic(
                    F.Seq(F.Open, hasFixedPoint, F.Close), FormulaLogicOperator.Implies, caught)));

        var mapsWithFixedPoint = F.Seq(
            F.OpenBrace, Id("s"), F.Colon, F.Sp, selfMap, F.Sp, F.Mid, F.Sp,
            hasFixedPoint, F.CloseBrace);
        var surjectionExists = F.Seq(
            F.Exists, F.Sp, Id("f"), F.Colon, F.Sp, codes, F.Sp, F.To, F.Sp, mapsWithFixedPoint,
            F.Comma, F.Sp, Call("Surjective", Id("f")));
        var surjectionCriterion = new Formula.BindMany(
            FormulaQuantifier.ForAll, [.. types],
            new Formula.Logic(
                F.Seq(F.Open, tableExists, F.Close), FormulaLogicOperator.Iff,
                F.Seq(F.Open, surjectionExists, F.Close)));

        var size = Call("card", values);
        var bound = Subtract(
            new Formula.Power(size, size),
            new Formula.Power(F.Seq(F.Open, Subtract(size, F.D(1)), F.Close), size));
        var cardinalCriterion = new Formula.BindMany(
            FormulaQuantifier.ForAll, [.. types],
            new Formula.Logic(
                new Formula.Logic(
                    Call("Finite", values), FormulaLogicOperator.And, Call("Nonempty", values)),
                FormulaLogicOperator.Implies,
                F.Seq(
                    F.Open, F.Open, tableExists, F.Close, F.Sp, F.Leftrightarrow, F.Sp,
                    bound, F.Sp, F.Le, F.Sp, Call("ecard", codes), F.Close)));

        return DocumentDefinition.Create(ScribeNode.Create(
            "One table catches every self-map with a fixed point exactly when its codes surject onto those maps.",
            H("A Universal Diagonal Table"),
            Blocks(
                Paragraph(Text(
                    "A table assigns to each code p in A a row, which is a function from A to B. The diagonal of the table "
                    + "sends a to T(a, a), the value of row a at its own code. A row p catches a self-map s of B when "
                    + "it equals s applied to the diagonal: T(p, a) = s(T(a, a)) for every a. Evaluating at a = p "
                    + "shows that a caught self-map has a fixed point, which is Lawvere's observation. The results below "
                    + "answer the converse question of when a single table catches all self-maps with a fixed point.")),
                Paragraph(Text(
                    "The universe levels u and v are arbitrary and independent. Application is curried, so T(p, a) means "
                    + "T p a. The notation card(B) is the natural number Nat.card B, and ecard(A) is ENat.card A, the "
                    + "number of elements of A when A is finite and infinity otherwise. The subtraction takes place "
                    + "in the natural numbers, where the subtracted term never exceeds the first.")),
                Describe.Lean(
                    DescribeId.Create("a-universal-table-is-a-surjection-onto-maps-with-a-fixed-point"),
                    DeclarationHandle.Create(DeclarationPrefix + "exists_universal_table_iff_surjection"),
                    H("A universal table exists exactly when the codes surject onto the maps with a fixed point"),
                    StatementSource.FromAuthor(FormulaDsl.Disp(surjectionCriterion)),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "Suppose the table catches every self-map with a fixed point. The constant map with value y has "
                            + "a fixed point, and a row p that catches it satisfies T(p, p) = y. The diagonal therefore "
                            + "takes every value in B. Two self-maps caught by the same row agree on the diagonal, hence "
                            + "everywhere. Sending each row to the unique self-map it catches, or to the identity if it "
                            + "catches none, is the required surjection.")),
                        Paragraph(Text(
                            "Conversely, let f be a surjection onto the self-maps with a fixed point and choose a fixed "
                            + "point d(a) of each f(a). Put T(p, a) = f(p)(d(a)). The diagonal value at a is d(a), so row "
                            + "p is f(p) applied to the diagonal.")),
                        Paragraph(Text(
                            "Nothing is assumed about A or B. If B is empty, both sides hold for empty A and both fail for "
                            + "nonempty A. If A is empty and B is not, both sides fail."))),
                    DescribeRole.Theorem),
                Describe.Lean(
                    DescribeId.Create("the-least-size-of-a-universal-table"),
                    DeclarationHandle.Create(DeclarationPrefix + "exists_universal_table_iff_card_le"),
                    H("The least number of codes"),
                    StatementSource.FromAuthor(FormulaDsl.Disp(cardinalCriterion)),
                    AssessedProvenance.FromRepo(),
                    Blocks(
                        Paragraph(Text(
                            "Write b for the number of elements of B. A self-map without a fixed point chooses, for each "
                            + "point y, a value different from y, so there are (b - 1) to the power b of them among the "
                            + "b to the power b self-maps. The complement is the number of self-maps with a fixed point. "
                            + "This count is standard. A surjection from A onto this finite nonempty set exists exactly "
                            + "when A has at least as many elements.")),
                        Paragraph(Text(
                            "The hypothesis that B is nonempty is needed. For empty B the left side of the inequality is "
                            + "zero, while a nonempty A admits no table with values in B."))),
                    DescribeRole.Theorem))));
    }

    private static Formula.BoundVariable Bound(string name, Formula type) =>
        new(FormulaIdentifier.Create(name), type);

    private static Formula FunctionType(Formula source, Formula target) =>
        new Formula.TypeArrow(source, target);
}
