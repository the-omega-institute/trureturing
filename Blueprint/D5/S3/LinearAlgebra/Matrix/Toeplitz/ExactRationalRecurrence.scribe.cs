using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix.Toeplitz;

internal sealed class ExactRationalRecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/Toeplitz/ExactRationalRecurrence";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/alekseyevkhomovsky2026structuredrecurrences");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact recurrence order of odd-distance Toeplitz determinants over Q(X).",
        H("Alekseyev–Khomovsky §7"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-distance-order"), DeclarationHandle.Create(Module + ".oddDistanceOrder"),
                H("Order of the recurrence"), StatementSource.FromAuthor(Disp(Bind(FormulaQuantifier.ForAll, "m", Naturals,
                    Rel(Call("oddDistanceOrder", FormulaDsl.Id("m")), FormulaRelationOperator.Equal, OrderExpression(FormulaDsl.Id("m")))))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Equation (122) gives the order bound. The quotient is natural-number division, and the numerator is even."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("odd-distance-exact-recurrence"), DeclarationHandle.Create(Module + ".result"),
                H("Exact order from zero and on every tail"), StatementSource.FromAuthor(Disp(ResultFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The matrix in (108) has diagonal X and entry |i−j| raised to the odd power p away from the diagonal. The empty determinant is one. A monic constant-coefficient recurrence of the stated order holds from size zero over the rational function field. For every starting size N, a recurrence valid at all sizes N+n has at least this order.")),
                    Paragraph(Text("At small positive transcendental parameters, the Day expansion has distinct nonzero signed bases and nonzero polynomial envelopes of exact degree. The complex shift relation descends along an embedding of the rational function field by a linear retraction of its scalar line. Any proposed smaller rational recurrence specializes on its original tail away from finitely many poles, contradicting the scalar lower bound.")),
                    Paragraph(Text("The orders at exponents 1, 3, and 5 are 5, 41, and 257, as in Theorem 5.15. The section 7 question concerns all higher odd powers."))),
                DescribeRole.Theorem))));

    private static Formula Naturals => Seq(Mathbb, Grp(FormulaDsl.Id("N")));
    private static Formula Field => Call("RatFunc", Seq(Mathbb, Grp(FormulaDsl.Id("Q"))));
    private static Formula Num(int n) => new Formula.Number(n);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(FormulaDsl.Id(name))), [..args]);
    private static Formula Binary(Formula a, FormulaBinaryOperator op, Formula b) => new Formula.Binary(a, op, b);
    private static Formula Add(Formula a, Formula b) => Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Mul(Formula a, Formula b) => Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula Rel(Formula a, FormulaRelationOperator op, Formula b) => new Formula.Relation(a, op, b);
    private static Formula P(Formula formula) => Seq(Open, formula, Close);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula OrderExpression(Formula m) => Call("NatDiv",
        Add(Mul(P(Add(Mul(Num(2), Mul(m, m)), Num(1))), new Formula.Power(Num(3), m)), Num(1)),
        Num(2));
    private static Formula Solves(Formula e, Formula m, Formula index)
    {
        var exponent = Binary(Mul(Num(2), m), FormulaBinaryOperator.Subtract, Num(1));
        var term = Call("originalDet", P(exponent), index, FormulaDsl.Id("X"));
        var sequence = P(Seq(FormulaDsl.Id("n"), Colon, Sp, Naturals, Sp, Mapsto, Sp, term));
        return Call("IsSolution", e, sequence);
    }

    private static Formula ResultFormula()
    {
        var m = FormulaDsl.Id("m");
        var e = FormulaDsl.Id("E");
        var n = FormulaDsl.Id("n");
        var order = Call("order", e);
        var d = Call("oddDistanceOrder", m);
        var recurrence = Call("LinearRecurrence", Field);
        var upper = Bind(FormulaQuantifier.Exists, "E", recurrence,
            new Formula.Logic(Rel(order, FormulaRelationOperator.Equal, d),
                FormulaLogicOperator.And, Solves(e, m, n)));
        var lower = Bind(FormulaQuantifier.ForAll, "E", recurrence,
            Bind(FormulaQuantifier.ForAll, "N", Naturals,
                new Formula.Logic(Solves(e, m, P(Add(FormulaDsl.Id("N"), n))),
                    FormulaLogicOperator.Implies, Rel(d, FormulaRelationOperator.LessThanOrEqual, order))));
        return Bind(FormulaQuantifier.ForAll, "m", Naturals,
            new Formula.Logic(Rel(Num(0), FormulaRelationOperator.LessThan, m),
                FormulaLogicOperator.Implies, P(new Formula.Logic(P(upper), FormulaLogicOperator.And, P(lower)))));
    }
}
