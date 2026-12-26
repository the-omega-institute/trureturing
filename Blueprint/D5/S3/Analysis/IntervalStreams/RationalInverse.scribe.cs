using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class RationalInverseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/RationalInverse";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("I");
        Formula j = F.Id("J");
        Formula n = F.Id("n");
        Formula e = F.Id("e");
        Formula d = F.Id("d");
        Formula mu = F.Id("mu");
        Formula big = F.Id("N");
        Formula li = C("lower", i, n);
        Formula ui = C("upper", i, n);
        Formula inverse = C("inverse", i);
        Formula one = C("const", D(1));
        Formula same = Or(Grp(Seq(Open, And(Lt(D(0), li), Lt(D(0), ui)), Close)), Grp(Seq(Open, And(Lt(li, D(0)), Lt(ui, D(0))), Close)));
        Formula nought = And(Eq(li, D(0)), Eq(ui, D(0)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Away from zero, inverting a ratio-interval stream keeps and reflects its structure.",
            H("Inverses of rational interval streams"),
            Blocks(
                Paragraph(Text("Endpoints are exact finite ratios, compared by value. The inverse of an interval stream I has lower endpoint 1/upper(I, n) and upper endpoint 1/lower(I, n), with 1/0 = 0. The stream avoids zero, written avoidsZero(I), when at every level both endpoints are positive or both are negative. The other notions are those of the modules on levelwise overlap and on the arithmetic of rational interval streams.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs. The module on inverses of interval streams states the same laws for linear ordered fields.")),
                Law("rational-interval-stream-inverse", "inverse_laws", "Laws of the inverse",
                    And(All(i, And(If(C("ordered", i), Same(C("ordered", inverse), All(n, Or(Grp(Seq(Open, same, Close)), Grp(Seq(Open, nought, Close)))))),
                            Same(C("overlap", Times(i, inverse), one), All(n, new Formula.Not(Grp(Seq(Open, nought, Close))))))),
                        All(Vars(i, j), If(And(C("avoidsZero", i), C("avoidsZero", j)),
                            Same(C("overlap", inverse, C("inverse", j)), C("overlap", i, j)))),
                        All(i, If(C("avoidsZero", i), And(Same(C("ordered", inverse), C("ordered", i)),
                            Same(C("nested", inverse), C("nested", i)), Same(C("keeps", inverse), C("keeps", i)))))),
                    "The first clause concerns ordered streams. The other clauses assume no order of endpoints.",
                    "At each level this theorem applies Omega.RatioInterval.ordered_inv_iff_of_ordered, overlap_mul_inv_one_iff, overlap_inv_iff, ordered_inv_iff and inside_inv_iff. The clause on kept bounds is Omega.RatioInterval.Sequence.keeps_inv_iff."),
                Law("rational-interval-stream-inverse-modulus", "inverse_modulus", "An explicit modulus of the inverse",
                    All(Vars(i, mu, d, big), If(And(C("modulus", mu, i), Lt(D(0), d), All(n, If(Le(big, n), And(Le(d, new Formula.Absolute(li)), Le(d, new Formula.Absolute(ui)))))),
                        All(e, If(Lt(D(0), e), All(n, If(Le(C("max", big, C("mu", Times(Times(d, d), e))), n),
                            Le(C("absWidth", inverse, n), e))))))) ,
                    "As in the arithmetic of streams, modulus(μ, I) says that for every ratio e > 0 and every level n ≥ μ(e) the absolute width of I is at most e, and mu is written for μ. The endpoints may have different signs.",
                    "This is the direct application of Omega.RatioInterval.Sequence.modulus_inv to the levels of I."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
