using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class CauchySchwarzEqualityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/CauchySchwarzEquality";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("i"), j = F.Id("j"), s = F.Id("s"), t = F.Id("t"), u = F.Id("u"), v = F.Id("v");
        Formula equality = Eq(Sq(C("dot", u, v)), Times(C("dot", u, u), C("dot", v, v)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Equality holds in the Cauchy-Schwarz inequality for finite rational vectors exactly when all two by two minors vanish, equivalently when the vectors are linearly dependent.",
            H("The equality case of the Cauchy–Schwarz inequality"),
            Blocks(
                Paragraph(Text("The vectors u and v have the same finite number of rational entries, which may be zero, and are given as one sequence of pairs. The number dot(u, v) is the sum of the products of their entries. Rational numbers are exact finite ratios compared by value. The positions i < j run over all pairs with the first before the second.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("equality-iff-minors-vanish", "equality_iff_minors_vanish", "Equality by minors",
                    All(Vars(u, v), Same(equality, All(Lt(i, j), Eq(Times(At(u, i), At(v, j)), Times(At(u, j), At(v, i)))))),
                    "This is Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff."),
                Law("equality-iff-dependent", "equality_iff_dependent", "Equality by linear dependence",
                    All(Vars(u, v), Same(equality, Some(Vars(s, t), And(Not(And(Eq(s, D(0)), Eq(t, D(0)))), All(i, Eq(Times(s, At(u, i)), Times(t, At(v, i)))))))),
                    "The multipliers s and t are rational. This covers the case in which one of the vectors is zero.",
                    "This is Omega.LagrangeSchur.rational_cauchy_schwarz_eq_iff_dependent."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula body) => new Formula.Not(Grp(Seq(Open, body, Close)));
    private static Formula Times(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Sq(Formula term) => new Formula.Power(term, D(2));
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);
    private static Formula At(Formula family, Formula index) => new Formula.Subscript(family, index);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
