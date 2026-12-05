using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class TernaryIntegralFrameLengthsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which numbers of equal-length integer columns can form a tight frame in three dimensions?",
        H("Lengths of three-dimensional equal-norm tight integer frames"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ternary-integral-frame-lengths"),
                DeclarationHandle.Create("D5/S3/QuantumBounds/Designs/TernaryIntegralFrameLengths.result"),
                H("The four exceptional lengths"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every integer m at least three, consider integer matrices U with "
                        + "three rows and m columns. The columns have the same positive squared norm n, "
                        + "and three times the product of U with its transpose equals mn times "
                        + "the three-dimensional identity matrix. Repeated columns are allowed.")),
                    Paragraph(Text("Reduce a single column modulo eight. When its squared norm is one "
                        + "modulo four, count the unique odd coordinate in each row. When the norm is "
                        + "two modulo four, count the unique even coordinate. In both cases, summing the "
                        + "column congruences and using row orthogonality gives incompatible counts at "
                        + "the four exceptional lengths. For a norm of three modulo four the sum of "
                        + "the three off-diagonal products gives another contradiction. The remaining "
                        + "norms force all entries to be even. Division by two preserves the frame "
                        + "equations and divides the positive squared norm by four, yielding descent.")),
                    Paragraph(Text("A scaled coordinate basis, the tetrahedron, and length-eleven and "
                        + "length-sixteen frames give the initial lengths. The latter two have squared "
                        + "column norm nine, so a coordinate basis scaled by three can be adjoined "
                        + "arbitrarily often. Two copies of the tetrahedron give length eight."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula m = F.Id("m");
        Formula n = F.Id("n");
        Formula u = F.Id("U");
        Formula j = F.Id("j");
        Formula i = F.Id("i");
        Formula three = D(3);
        Formula finM = Call("Fin", m);
        Formula finThree = Call("Fin", three);
        Formula Z = Seq(Mathbb, Grp(F.Id("Z")));
        Formula N = Seq(Mathbb, Grp(F.Id("N")));
        Formula columnNorm = Seq(Sum, Underscore, Grp(i, Sp, InMacro, Sp, finThree), Sp,
            new Formula.Power(Call("U", i, j), D(2)));
        Formula col = All("j", finM, Equal(columnNorm, n));
        Formula gram = Equal(Seq(three, Sp, u, Sp, new Formula.Power(u, F.Id("T"))),
            Seq(m, Sp, n, Sp, F.Id("I"), Underscore, Grp(three)));
        Formula system = new Formula.Logic(col, FormulaLogicOperator.And, gram);
        Formula pos = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        Formula exists = Exists("n", N, Exists("U", Call("Matrix", finThree, finM, Z), new Formula.Logic(pos, FormulaLogicOperator.And, system)));
        Formula lengths = new Formula.Not(Seq(m, Sp, InMacro, Sp, OpenBrace, D(5), Comma, D(7), Comma,
            D(1, 0), Comma, D(1, 3), CloseBrace));
        Formula condition = new Formula.Relation(three, FormulaRelationOperator.LessThanOrEqual, m);
        return Disp(All("m", N, new Formula.Logic(condition,
            FormulaLogicOperator.Implies, new Formula.Logic(exists, FormulaLogicOperator.Iff, lengths))));
    }

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Exists(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), type, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Sp, Grp(F.Id(name))), [.. args]);
    private static Formula Equal(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);
}
