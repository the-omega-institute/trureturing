using StrataLint.Engine;

using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.DirichletInverse;

internal sealed class SchmidtBoundedCorrectionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/DirichletInverse/SchmidtBoundedCorrection";
    private const string Digest =
        "For the input with values 2 and 10, c₁[g](n) and (−1)ⁿ c₂[g](n) each take both strict signs beyond every cutoff.";

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(name switch
        {
            "c_1" => new Formula.Subscript(F.Id("c"), D(1)),
            "c_2" => new Formula.Subscript(F.Id("c"), D(2)),
            _ => F.Id(name)
        }, [.. args]);

    private static Formula ResultFormula()
    {
        var f = F.Id("f");
        var g = F.Id("g");
        var n = F.Id("n");
        var cutoff = F.Id("N");
        var sign = F.Id("s");
        var nat = Seq(Mathbb, Grp(F.Id("N")));
        var real = Seq(Mathbb, Grp(F.Id("R")));
        var arithmeticFunctions = Call("ArithmeticFunction", real);
        var c1 = Apply("c_1", g, n);
        var c2 = Apply("c_2", g, n);
        var c2Next = Apply("c_2", g, Add(n, D(1)));
        var grows = new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n);
        var afterCutoff = new Formula.Relation(cutoff, FormulaRelationOperator.LessThanOrEqual, n);
        var magnitude = Seq(F.Id("q"), Caret, Grp(Star));
        var alternates = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("N"), nat,
            new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
                new Formula.Logic(afterCutoff, FormulaLogicOperator.Implies,
                    Equal(Call("sgn", c2Next), new Formula.Negate(Call("sgn", c2))))));
        var constant = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("N"), nat,
            new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("s"), real,
                new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
                    new Formula.Logic(afterCutoff, FormulaLogicOperator.Implies,
                        Equal(Call("sgn", c1), sign)))));
        var bounds = new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("n"), nat,
            new Formula.Logic(grows, FormulaLogicOperator.Implies,
                new Formula.Relation(Apply("f", n), FormulaRelationOperator.LessThanOrEqual,
                    Multiply(D(1, 0), Call("abs", new Formula.Apply(magnitude, [n]))))));
        var parity = new Formula.Power(Seq(Open, new Formula.Negate(D(1)), Close), n);
        var conditions = new Formula.Aligned([
            Seq(Equal(Apply("f", D(1)), D(2)), Sp, Land, Sp,
                Equal(Apply("f", D(2)), D(1, 0)), Sp, Land, Sp, Seq(Open, bounds, Close)),
            Seq(Equal(Seq(f, Sp, Star, Sp, g), D(1)), Sp, Land, Sp,
                Equal(Seq(g, Sp, Star, Sp, f), D(1))),
            Seq(Call("BothSigns", Apply("c_1", g)), Sp, Land, Sp,
                Call("BothSigns", Call("Sequence", n, Multiply(parity, c2)))),
            Seq(new Formula.Not(Seq(Open, alternates, Close)), Sp, Land, Sp,
                new Formula.Not(Seq(Open, constant, Close)))
        ]);
        return Disp(new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("f"),
            arithmeticFunctions, new Formula.Bind(FormulaQuantifier.Exists,
                FormulaIdentifier.Create("g"), arithmeticFunctions, conditions)));
    }

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest,
        H("An elementary bounded counterexample to Schmidt’s Theorem 1.4"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("schmidt-bounded-sign-smoothing-correction"),
                DeclarationHandle.Create(Gid + ".theorem_1_4_A_and_B_fail"),
                H("The bounded input refutes both eventual sign conclusions"),
                StatementSource.FromAuthor(ResultFormula()),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Algebra/schmidt2026magicpartitions")),
                Blocks(
                    Paragraph(Text("The input equals two at odd positive indices and ten at even positive indices. "
                        + "It takes both values and satisfies the magnitude growth bound with constant ten from three onward. "
                        + "The inverse is for Dirichlet convolution and has magnitude at most the square of the index.")),
                    Paragraph(Text("The first ordinary convolution uses the coefficients of the distinct-part "
                        + "Euler product. The second uses those of its reciprocal. The sum defining each convolution "
                        + "starts at one. At zero the source sign function is plus one, and elsewhere it is absolute "
                        + "value divided by the argument.")),
                    Paragraph(Text("Summing the Abel series over all positive odd dilations cancels every coefficient "
                        + "away from powers of two. For sufficiently large sample indices, the even and odd subsequences "
                        + "have opposite signs and a quadratic lower bound on their magnitudes in the reciprocal sample scale. "
                        + "A one-sided bound on the original Abel series would give a linear bound on that side for "
                        + "the dilation sum. The positive partition kernels then transfer oscillation to the first "
                        + "convolution and to the parity-twisted "
                        + "second convolution.")),
                    Paragraph(Text("Both sequences take both strict signs beyond every cutoff. Eventual alternation "
                        + "of the untwisted second sign would make its sign times the parity factor constant there. "
                        + "At nonzero coefficients that product is the sign of the twisted coefficient.")),
                    Paragraph(Text("[Elementary proof in the correction dossier]"
                        + "(../../../../../Problems/schmidt-2026-bounded-sign-smoothing-correction.md)"))),
                DescribeRole.Theorem)),
        anchors: [Anchor.ParseCanonical("lit/schmidt2026magicpartitions")]));
}
