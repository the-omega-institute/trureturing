using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class WeightedGramDeterminantsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Matrix/WeightedGramDeterminants";

    public DocumentDefinition Create()
    {
        Formula vb = F.Id("b");
        Formula vc = F.Id("c");
        Formula vm = F.Id("m");
        Formula vn = F.Id("n");
        Formula vp = F.Id("p");
        Formula vw = F.Id("w");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vz = F.Id("z");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Determinants of matrices of quotients 1/(x+y), and of weighted sums of products of quotients 1/(p-z), are products of weights and differences divided by all denominators, over every commutative ring.",
            H("Determinants of matrices of quotients over a commutative ring"),
            Blocks(
                Paragraph(Text("Let R be a commutative ring. det(n, m) is the determinant of the n by n array m. diffs(n, f) is the product of f(k) - f(j) over j < k < n, and den(n, f) the product of the entries f(i, j) over i, j < n. A quotient 1/s stands for an element u with u s = 1, so R need not be a field.")),
                Paragraph(Text("sum(n, f) is the sum and prod(n, f) the product of f(j) over j < n. cauchy(x, y) has the entries 1/(x(i) + y(j)). gram(n, b, w, c) has the entries b(i, 0) w(0) c(k, 0) + ... with one summand for each of the n points. transpose(c) exchanges rows and columns. at(z) is the function 1/(p(j) - z) of the point j. border(z) has a first row of ones and the rows at(z(1)), ..., at(z(n)). For the last theorem the probes are z(1), ..., z(n). gaps(n, z) is the product of z(k) - z(j) over 1 <= j < k <= n, and grid(n, p, z) the product of p(j) - z(i) over 1 <= i <= n and 0 <= j <= n.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("quotient-matrix-determinant", "quotient_matrix_determinant", "The determinant of the reciprocals of sums",
                    All(Vars(vn, vx, vy), Eq(Times(C("det", vn, C("cauchy", vx, vy)), C("den", vn,
                        Plus(vx, vy))), Times(C("diffs", vn, vx), C("diffs", vn, vy)))),
                    "The nodes may repeat. In that case both sides are zero.",
                    "This is Omega.Determinant.det_cauchy."),
                Law("weighted-gram-determinant", "weighted_gram_determinant", "The determinant of a weighted sum of products",
                    All(Vars(vn, vb, vw, vc), And(Eq(C("det", vn, C("gram", vn, vb, vw, vc)),
                        Times(Times(C("prod", vn, vw), C("det", vn, vb)), C("det", vn, C("transpose",
                        vc)))), All(vm, If(Lt(vn, vm), Eq(C("det", vm, C("gram", vn, vb, vw, vc)),
                        D(0)))))),
                    "The second clause says that n points cannot give a determinant other than zero with more than n rows.",
                    "These are Omega.Determinant.det_weighted_gram and det_weighted_gram_of_few."),
                Law("weighted-quotients-divided-difference", "weighted_quotients_divided_difference", "Divided differences of the readings",
                    All(Vars(vn, vp, vw, vy, vz), Eq(Times(C("sum", vn, Times(Times(C("at", vy),
                        vw), C("at", vz))), Minus(vy, vz)), Minus(C("sum", vn, Times(C("at", vy), vw)),
                        C("sum", vn, Times(C("at", vz), vw))))),
                    "The equation holds also for y = z, where it says nothing about the sum itself.",
                    "This is Omega.Determinant.divided_difference."),
                Law("bordered-weighted-determinant", "bordered_weighted_determinant", "One row of total weight saves one probe",
                    All(Vars(vn, vp, vw, vy, vz), Eq(Times(Times(C("det", Plus(vn, D(1)), C("gram",
                        Plus(vn, D(1)), C("border", vy), vw, C("border", vz))), C("grid", vn, vp, vy)),
                        C("grid", vn, vp, vz)), Times(Times(Times(C("prod", Plus(vn, D(1)), vw),
                        Pow(C("diffs", Plus(vn, D(1)), vp), D(2))), C("gaps", vn, vy)), C("gaps", vn,
                        vz)))),
                    "The first row and column contain the total weight and the readings at the probes, so n probes on each side serve n + 1 points. For n = 0 both sides are the total weight.",
                    "This is Omega.Determinant.det_weighted_products."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
