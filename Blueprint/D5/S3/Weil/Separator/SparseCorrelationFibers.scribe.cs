using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Separator;

internal sealed class SparseCorrelationFibersDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The same five source profiles realize every integer dyadic correlation.",
        H("Common profiles for five-cell Weil correlations"),
        Blocks(Describe.Lean(
            DescribeId.Create("five-cell-common-correlation-fibers"),
            DeclarationHandle.Create(
                "D5/S3/Weil/Separator/SparseCorrelationFibers.correlation_eq_five_fiber_pairs"),
            H("All lattice correlations on one common interval"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Let h=log 2 and let the support of an even smooth compact complex test f "
                        + "lie in the five closed cells centered at (i-2)h, for i from zero to four. "
                        + "If 2e<h, the cells are disjoint. Write p_i(t)=f(t+(i-2)h) "
                        + "on the common interval [-e,e]. Every integer shift kh has the exact "
                        + "complex correlation integral displayed below, with the pairing i-j=k.")),
                Paragraph(Text(
                    "Partition only the first factor of the native correlation integral by its "
                        + "source cell, then translate that cell onto [-e,e]. Indices are interpreted as integers. If the shifted "
                        + "second factor is nonzero, its cell index j satisfies |(i-j-k)h|<=2e<h. "
                        + "The integer i-j-k must therefore vanish. All other pairs contribute zero. "
                        + "Continuity on the compact interval justifies integrating the finite sum.")),
                Paragraph(Text(
                    "The index condition gives the four forward dyadic correlations when k is "
                        + "one through four, the common-profile squared mass when k is zero, and "
                        + "zero when the absolute value of k exceeds four. It retains conjugation "
                        + "and the mixed phases of the original test. No profile is assumed even "
                        + "or smoothly extended by zero. Nonpositive half-widths are included. "
                        + "Combined with the four-sample prime localization, this supplies the "
                        + "actual source realization needed for a common matrix estimate. "
                        + "The identity itself makes no positivity assertion."))),
            DescribeRole.Theorem)),
        []));

    private static Formula Statement()
    {
        Formula f = F.Id("f");
        Formula e = F.Id("e");
        Formula k = F.Id("k");
        Formula i = F.Id("i");
        Formula j = F.Id("j");
        Formula t = F.Id("t");
        Formula h = Call("log", D(2));
        Formula Value(Formula index) => Call("f", Add(t, Multiply(Subtract(index, D(2)), h)));
        Formula pairing = new Formula.Relation(Subtract(i, j), FormulaRelationOperator.Equal, k);
        Formula product = Multiply(Value(i), Call("conj", Value(j)));
        Formula summand = Call("ite", pairing, product, D(0));
        Formula indices = Seq(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp,
            D(2), Comma, Sp, D(3), Comma, Sp, D(4), CloseBrace);
        Formula SumOver(Formula index, Formula body) => Seq(Sum, Underscore,
            Grp(new Formula.Relation(index, FormulaRelationOperator.MemberOf, indices)),
            Sp, body);
        Formula interval = Call("Icc", Seq(Minus, e), e);
        Formula integral = Seq(Int, Underscore,
            Grp(new Formula.Relation(t, FormulaRelationOperator.MemberOf, interval)), Sp,
            SumOver(i, SumOver(j, summand)), Sp, Call("d", t));
        Formula equality = new Formula.Relation(
            Call("convolutionSquare", f, Multiply(k, h)), FormulaRelationOperator.Equal, integral);
        Formula width = new Formula.Relation(Multiply(D(2), e), FormulaRelationOperator.LessThan, h);
        Formula support = new Formula.Relation(Call("tsupport", f), FormulaRelationOperator.SubsetOf,
            Call("fiveClusterSupport", e));
        return Disp(new Formula.BindMany(FormulaQuantifier.ForAll,
            [Bound("f", F.Id("WeilTestFunction")), Bound("e", F.Id("Real")),
                Bound("k", F.Id("Int"))],
            Seq(Open, width, Sp, Land, Sp, support, Close, Sp, Rightarrow, Sp, equality)));
    }

    private static Formula.BoundVariable Bound(string name, Formula domain) =>
        new(FormulaIdentifier.Create(name), domain);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
