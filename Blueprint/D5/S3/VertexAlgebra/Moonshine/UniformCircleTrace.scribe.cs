using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.Moonshine;

// Intended mirror: Blueprint/D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace.scribe.cs.
// Inputs in /Users/macstudio/omega/trureturing-01a124be:
// D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace.lean:15, :67, :70, :96, :108.
// AGENTS.md:257, :266, :320; docs/develop/spec/golden-ledger-repo-spec.md:340.
// Blueprint/D5/S3/VertexAlgebra/Moonshine/OriginalWeightSixCompositionSpectrum.scribe.cs:8.
// tools/StrataLint.Scribe/Ast/Describe.cs:218; Projection/StatementProjection.cs:191.
// Authored presentation follows the current projector boundary for Finset.prod;
// the integrating owner must still run the normal compiled-report reconciliation.
internal sealed class UniformCircleTraceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/VertexAlgebra/Moonshine/UniformCircleTrace";
    private const string RegisteredSource =
        "https://github.com/the-omega-institute/trureturing-requests/issues/1669#issuecomment-7463099715";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Row and column products control every squared chord on an arbitrary finite rectangle.",
        H("Uniform chord recovery on finite rectangles"),
        Blocks(
            Paragraph(Text("Let alpha and beta be independently chosen finite types, with "
                + "m and n elements respectively and m,n at least two. A table z assigns a unit "
                + "complex phase to every pair of labels. Assume that the product in each row "
                + "and each column is one. The entries may depend on both labels; no translation "
                + "equivariance or constancy of the phases is assumed.")),
            Describe.Lean(
                DescribeId.Create("uniform-circle-rectangle-chord-recovery"),
                DeclarationHandle.Create(Module + ".rectangle_chord_recovery"),
                H("Every coordinate is controlled by the total chord defect"),
                StatementSource.FromAuthor(RecoveryFormula()), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For every designated i in alpha and j in beta, put "
                        + "q(i,j)=norm(z(i,j)-1) squared and S=sum over all a,b of q(a,b). "
                        + "The declaration proves mn q(i,j) <= (m-1)(n-1) S. Thus with the "
                        + "uniform mean squared chord D=S/(mn), every q(i,j) is at most "
                        + "(m-1)(n-1)D. The quantifiers cover every finite rectangle of side "
                        + "lengths at least two, including unequal lengths, at the two independent "
                        + "universe levels of the Lean index types.")),
                    Paragraph(Text("The proof expands a product of unit phases one factor at "
                        + "a time and applies finite Cauchy-Schwarz to its chord lengths. The "
                        + "remaining entries in the selected row, in the selected column, and "
                        + "in their complementary rectangle have products inverse, inverse, "
                        + "and equal to the selected phase. Their sizes are n-1, m-1, and "
                        + "(m-1)(n-1). The three resulting estimates and the selected entry "
                        + "combine to give the stated factor mn. This is a finite scalar "
                        + "estimate for complex phases."))), DescribeRole.Theorem),
            Paragraph(Text("For the nine marked sectors of the research application, m=n=3 "
                + "gives 9q(i,j)<=4S. If an actual sector-diagonal unitary W acts by phases "
                + "Phi(i,j), the oriented reference zeta has zeta cubed equal to one, and "
                + "z(i,j)=conjugate(zeta)Phi(i,j) satisfies these normalizations, then the "
                + "uniform trace defect delta=(1/9)sum(1-Re z(i,j)) equals S/18. After "
                + "identifying the operator norm with the maximum sector chord, the estimate "
                + "gives norm(W-zeta I) squared <= 8 delta. These carrier, trace, and norm "
                + "identifications are application inputs; they are not conclusions of the "
                + "scalar Lean declaration. A state supported on only one sector does not "
                + "supply the uniform trace used in this argument.")),
            Paragraph(Text("The original problem is the marked four-arc Leech-Monster CFT "
                + "sewing comparison. Applying this estimate there still requires identification "
                + "of the original bounded collar coefficient maps and oriented insertion with "
                + "the same circle sectors and the specified pure arrow normalizations. "
                + "This theorem does not settle that geometric identification or the original "
                + "CFT comparison. The optional angle-minimization profile, extremizing "
                + "sequence, and analytic optimality argument in the research discussion are "
                + "outside this declaration; no Lean certification of them is asserted.")),
            Paragraph(Text("The mathematical provenance is the repository derivation recorded "
                + "in the registered source: " + RegisteredSource + ". The accompanying Reg "
                + "source is a mathematical registration candidate. Its kernel compilation, "
                + "public source-bound Contract, and inspector binding evidence remain to be "
                + "checked; no completed escape audit is asserted here.")))));

    private static Formula N(long n) => new Formula.Number(n);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.Equal, y);
    private static Formula Leq(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.LessThanOrEqual, y);
    private static Formula And(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.And, y);
    private static Formula Then(Formula x, Formula y) => new Formula.Logic(x, FormulaLogicOperator.Implies, y);
    private static Formula Mul(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Multiply, y);
    private static Formula Sub(Formula x, Formula y) => new Formula.Binary(x, FormulaBinaryOperator.Subtract, y);
    private static Formula SquaredChord(Formula z, Formula a, Formula b) =>
        new Formula.Power(new Formula.Norm(Sub(Call("apply", z, a, b), N(1))), N(2));
    private static Formula Indexed(Formula symbol, Formula i, Formula type, Formula term) =>
        Seq(symbol, Underscore, Grp(i, Sp, InMacro, Sp, type), Sp, Seq(Open, term, Close));
    private static Formula Bracket(Formula x) => Seq(OpenBracket, x, CloseBracket);

    private static Formula RecoveryFormula()
    {
        Formula alpha = F.Id("alpha"), beta = F.Id("beta"), z = F.Id("z");
        Formula a = F.Id("a"), b = F.Id("b"), i = F.Id("i"), j = F.Id("j");
        var m = Call("card", alpha);
        var n = Call("card", beta);
        var unit = All("a", alpha, All("b", beta,
            Eq(new Formula.Norm(Call("apply", z, a, b)), N(1))));
        var rows = All("a", alpha, Eq(Indexed(Prod, b, beta, Call("apply", z, a, b)), N(1)));
        var columns = All("b", beta, Eq(Indexed(Prod, a, alpha, Call("apply", z, a, b)), N(1)));
        var premises = And(unit, And(rows, And(columns, And(Leq(N(2), m), Leq(N(2), n)))));
        var total = Indexed(Sum, a, alpha, Indexed(Sum, b, beta, SquaredChord(z, a, b)));
        var estimate = Leq(Mul(Mul(m, n), SquaredChord(z, i, j)),
            Mul(Mul(Sub(m, N(1)), Sub(n, N(1))), total));
        return Disp(All("alpha", Call("Type"), All("beta", Call("Type"),
            Seq(Bracket(Call("Fintype", alpha)), Comma, Sp, Bracket(Call("Fintype", beta)), Comma, Sp,
                All("z", Seq(alpha, To, beta, To, Seq(Mathbb, Grp(F.Id("C")))),
                    Then(premises, All("i", alpha, All("j", beta, estimate))))))));
    }
}
