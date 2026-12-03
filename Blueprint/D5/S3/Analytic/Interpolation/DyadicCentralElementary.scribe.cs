using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Interpolation;

internal sealed class DyadicCentralElementaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An even list of nodes congruent to one modulo four has a nonzero middle elementary symmetric sum in a characteristic-zero domain where two is a nonunit.",
        H("Dyadic nonvanishing of the middle elementary symmetric sum"),
        Blocks(Describe.Lean(
            DescribeId.Create("middle-elementary-nonzero"),
            DeclarationHandle.Create("D5/S3/Analytic/Interpolation/DyadicCentralElementary.central_elementary_ne_zero"),
            H("Nonvanishing for indexed nodes"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let R be a characteristic-zero commutative integral domain in which 2 is a nonunit. For every natural d, take any family u indexed by the integers from 0 to 2d−1. The sum is over d-element subsets of these indices, so repeated node values retain their multiplicities. At d = 0 the empty product is 1.")),
                Paragraph(Text("Expand each product in powers of 4. A fixed set of h perturbed indices occurs in exactly choose(2d−h,d−h) products. Write b(n) for its binary digit sum and V for the exponent of 2 in choose(2d,d). Kummer’s formula gives V = b(d). The difference between V and the exponent of 2 in choose(2d−h,d−h) is b(2d−h) − b(d−h), at most b(h) because 2d−h = 2(d−h)+h. Consequently every term with h ≥ 1 is divisible by 2^(V+1).")),
                Paragraph(Text("The constant contribution is 2^V times an odd integer. If the entire sum vanished, cancellation in R would make that odd integer divisible by 2. Its difference from 1 is even, which would make 2 a unit. This proves the asserted nonvanishing."))),
            DescribeRole.Theorem))));

    private static Formula Number(byte n) => D(n);
    private static Formula Statement()
    {
        var d = F.Id("d");
        var i = F.Id("i");
        var s = F.Id("S");
        var r = F.Id("R");
        var u = F.Id("u");
        var n = new Formula.Binary(Number(2), FormulaBinaryOperator.Multiply, d);
        var index = new Formula.Apply(F.Id("Fin"), [n]);
        var subsets = new Formula.Apply(F.Id("powersetCard"),
            [new Formula.Apply(F.Id("univ"), [index]), d]);
        var factor = new Formula.Binary(Number(1), FormulaBinaryOperator.Add,
            new Formula.Binary(Number(4), FormulaBinaryOperator.Multiply, new Formula.Apply(u, [i])));
        var product = Seq(Prod, Underscore, Grp(i, InMacro, Sp, s), Sp, Open, factor, Close);
        var sum = Seq(Sum, Underscore, Grp(s, InMacro, Sp, subsets), Sp, product);
        var nonzero = new Formula.Relation(sum, FormulaRelationOperator.NotEqual, Number(0));
        return Seq(Forall, Sp, d, Colon, Sp, Mathbb, Grp(F.Id("N")), Comma, Sp,
            Forall, Sp, u, Colon, Sp, new Formula.TypeArrow(index, r), Comma, Sp, nonzero);
    }
}
