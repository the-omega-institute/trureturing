using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.ZeitlinSixJ;

internal sealed class GridNormalizationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact weighted orthogonality and normalization of the rational Racah grid.",
        H("Racah Grid Normalization"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("racah-grid-orthogonality"),
                DeclarationHandle.Create("D5/S3/Quantum/Algebra/ZeitlinSixJ/GridNormalization.racah_grid_orthogonality"),
                H("Weighted orthogonality and squared norms"),
                StatementSource.FromAuthor(OrthogonalityFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The grid points are i(i+1) for i from zero through k-1, with weight 2i+1. Distinct Racah ranks have zero weighted pairing. Rank n has squared norm k squared divided by 2n+1, which gives 1 divided by 2n+1 after normalizing the weights to mass one. The same identity gives squared norm one at the single point for k=1.")),
                    Paragraph(Text("The rational recurrence turns the antisymmetric pairing into a telescoping sum whose boundary fluxes vanish. The factorial expression for each Newton term gives self-duality of the value matrix. The weighted value matrix then has diagonal square, and commutation with its square identifies each diagonal entry with the one at rank zero.")),
                    Paragraph(Text("The finite norm and the Racah parameters are described in Books #10412, equation (2) and the weighted norm derivation, and in DLMF 18.25.9–12 and 18.26.3."))),
                DescribeRole.Theorem))));

    private static Formula OrthogonalityFormula()
    {
        var size = N("k");
        var n = N("n");
        var m = N("m");
        var i = N("i");
        var summand = Multiply(Multiply(Weight(i), Call("racahPolynomial", size, n, i)),
            Call("racahPolynomial", size, m, i));
        var pairing = Seq(Sum, Underscore, Grp(Seq(i, InMacro, Call("range", size))),
            Parenthesized(summand));
        var squaredNorm = Call("div", new Formula.Power(Parenthesized(Call("rat", size)), D(2)),
            Weight(n));
        var equation = new Formula.Relation(pairing, FormulaRelationOperator.Equal,
            Call("ite", new Formula.Relation(n, FormulaRelationOperator.Equal, m), squaredNorm, D(0)));
        return Disp(All("k", All("n", All("m", Implies(Less(n, size), Implies(Less(m, size), equation))))));
    }

    private static Formula N(string name) => new Formula.Symbol(FormulaIdentifier.Create(name));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(new Formula.NamedConstant(FormulaIdentifier.Create(name)), [.. args]);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), N("Nat"), body);
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Implies(Formula condition, Formula body) =>
        new Formula.Logic(condition, FormulaLogicOperator.Implies, body);
    private static Formula Multiply(Formula left, Formula right) =>
        new Formula.Binary(Parenthesized(left), FormulaBinaryOperator.Multiply, Parenthesized(right));
    private static Formula Weight(Formula index) =>
        new Formula.Binary(Multiply(D(2), Call("rat", index)), FormulaBinaryOperator.Add, D(1));
}
