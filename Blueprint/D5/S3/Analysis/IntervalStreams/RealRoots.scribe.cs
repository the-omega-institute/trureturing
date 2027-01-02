using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class RealRootsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/RealRoots";

    public DocumentDefinition Create()
    {
        Formula va = F.Id("a");
        Formula vd = F.Id("d");
        Formula vi = F.Id("i");
        Formula vj = F.Id("j");
        Formula vk = F.Id("k");
        Formula vm = F.Id("m");
        Formula vp = F.Id("p");
        Formula vu = F.Id("u");
        Formula vv = F.Id("v");
        Formula vx = F.Id("x");
        Formula vy = F.Id("y");
        Formula vI = F.Id("I");
        Formula vJ = F.Id("J");
        Formula vK = F.Id("K");
        Formula vX = F.Id("X");
        Formula vY = F.Id("Y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A computed list of rational intervals isolates all real roots of a nonzero rational polynomial, with their number, their multiplicities, the factorization of the polynomial by these multiplicities, a distance between the roots and their elementary symmetric functions.",
            H("All real roots of a rational polynomial"),
            Blocks(
                Paragraph(Text("A polynomial p is a finite list of rational coefficients, constant coefficient first. A real number is a sequence of rational intervals x(k) that are ordered, nested and at most 2^-k wide. Two real numbers are equal when x(k) and y(k) meet at every level k, and x = y is used in this sense. A rational number stands for the constant sequence. isRoot(p, x) says that the value of p at the real number x is zero.")),
                Paragraph(Text("list(p) is a list of intervals computed from the coefficients of p, and root(p, I) is the real number found by bisection in the interval I. Bisection looks for the sign change of the separable part of p.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("all-real-roots-isolated", "all_real_roots_isolated", "All real roots of a polynomial",
                    All(vp, If(Not(Eq(vp, D(0))), And(C("ascending", C("list", vp)), All(vI,
                    If(C("in", vI, C("list", vp)), And(Lt(C("lower", vI), C("upper", vI)),
                    C("isRoot", vp, C("root", vp, vI)), C("within", C("root", vp, vI), vI), All(vx,
                    If(And(C("isRoot", vp, vx), C("meets", vx, vI)), Eq(vx, C("root", vp,
                    vI))))))), All(vx, If(C("isRoot", vp, vx), Some(vI, And(C("in", vI, C("list",
                    vp)), Eq(vx, C("root", vp, vI)), All(vJ, If(And(C("in", vJ, C("list", vp)),
                    Eq(vx, C("root", vp, vJ))), Eq(vJ, vI)))))))))),
                    "ascending says that each interval lies strictly to the left of all later ones, and meets(x, I) that every interval of x meets I. Multiple roots are found as well.",
                    "This is Omega.RatioPolynomial.realRoots_spec."),
                Law("sign-changes-of-separable-part", "sign_changes_of_separable_part", "Where the signs change",
                    All(vp, If(Not(Eq(vp, D(0))), And(C("divides", C("sep", vp), vp), All(vx,
                    Same(C("isRoot", C("sep", vp), vx), C("isRoot", vp, vx))), All(vI, If(C("in",
                    vI, C("list", vp)), And(C("inside", vI, C("interval", Neg(C("bound", C("sep",
                    vp))), C("bound", C("sep", vp)))), Lt(C("lower", vI), C("upper", vI)),
                    C("strictChange", C("sep", vp), vI))))))),
                    "sep(p) is the separable part of p, the quotient of p by the greatest common divisor of p and its derivative. bound(q) is the bound of Cauchy for the roots of q, and strictChange(q, I) says that q has nonzero values of opposite signs at the ends of I. The polynomial p itself need not change its sign there.",
                    "These are Omega.RatioPolynomial.separablePart_divides, isRoot_separablePart_iff and realRoots_change."),
                Law("number-of-real-roots", "number_of_real_roots", "The number of real roots",
                    All(vp, If(Not(Eq(vp, D(0))), And(All(vX, If(C("allRootsOnce", vp, vX),
                    Eq(C("length", vX), C("length", C("list", vp))))), All(vY, If(And(C("rootsOf",
                    vp, vY), C("different", vY)), Le(C("length", vY), C("length", C("list",
                    vp))))), Le(C("length", C("list", vp)), C("degree", C("sep", vp))),
                    Le(C("length", C("list", vp)), C("degree", vp))))),
                    "allRootsOnce(p, X) says that the list X consists of real roots of p and contains each of them once up to equality, and rootsOf(p, Y) with different(Y) that Y consists of real roots no two of which are equal. The theorem states the last two parts with the number of coefficients, which is the degree plus one.",
                    "These are Omega.RatioPolynomial.IsRootList.length_eq_realRoots, length_le_realRoots and length_realRoots_lt_size."),
                Law("roots-equal-or-separated", "roots_equal_or_separated", "Two real roots are equal or a computed distance apart",
                    All(vp, If(Not(Eq(vp, D(0))), And(Lt(D(0), C("gap", vp)), All(Vars(vx, vy),
                    If(And(C("isRoot", vp, vx), C("isRoot", vp, vy)), Or(Eq(vx, vy), Or(Le(Plus(vx,
                    C("gap", vp)), vy), Le(Plus(vy, C("gap", vp)), vx)))))))),
                    "gap(p) is a rational number computed from the coefficients. A comparison of two real numbers holds at every level, between the lower end on the left and the upper end on the right.",
                    "These are Omega.RatioPolynomial.Separation.gap_pos and IsRoot.overlap_or_rootGap."),
                Law("multiplicities-computed", "multiplicities_computed", "The computed multiplicities",
                    All(vp, If(Not(Eq(vp, D(0))), And(All(vI, If(C("in", vI, C("list", vp)),
                    C("hasMultiplicity", vp, C("root", vp, vI), C("mult", vp, vI)))), All(Vars(vx,
                    vm), Same(C("hasMultiplicity", vp, vx, Plus(vm, D(1))), And(C("divides",
                    Pow(Minus(vX, vx), Plus(vm, D(1))), vp), Not(C("divides", Pow(Minus(vX, vx),
                    Plus(vm, D(2))), vp)))))))),
                    "mult(p, I) is a natural number computed from the coefficients. hasMultiplicity(p, x, m) says that the derivatives of p of all orders below m vanish at x, and that the one of order m has an interval value at x that avoids zero. Divisibility is that of polynomials with real coefficients, and X is their variable.",
                    "These are Omega.RatioPolynomial.hasMultiplicity_realRoot and hasMultiplicity_iff_divides."),
                Law("factorization-by-multiplicity", "factorization_by_multiplicity", "The factorization by multiplicity",
                    All(vp, If(Not(Eq(vp, D(0))), And(Eq(vp, Times(C("lead", vp), C("powers",
                    vp))), All(vi, And(Eq(C("lead", C("factor", vp, vi)), D(1)), All(vd,
                    If(C("divides", Times(vd, vd), C("factor", vp, vi)), C("divides", vd,
                    D(1)))))), All(Vars(vi, vj), If(Not(Eq(vi, vj)), Some(Vars(vu, vv),
                    Eq(Plus(Times(vu, C("factor", vp, vi)), Times(vv, C("factor", vp, vj))),
                    D(1))))), All(Vars(vx, vi), Same(C("isRoot", C("factor", vp, vi), vx),
                    C("hasMultiplicity", vp, vx, Plus(vi, D(1)))))))),
                    "factor(p, i) is the entry with the index i, counted from zero, of a list of polynomials with rational coefficients computed from p, and one beyond the end of the list. powers(p) is the product of the powers of factor(p, i) with the exponents i + 1, and lead(p) is the highest coefficient of p. So p is a constant times q1 times the square of q2 times the cube of q3 and so on. The polynomials d, u and v have rational coefficients.",
                    "These are Omega.RatioPolynomial.eqv_powerProduct, isSeparableDecomposition and isRoot_separableFactor_iff, with separable_iff_squares, IsSeparableDecomposition.lead_eq_one, IsSeparableDecomposition.separable_entry and IsSeparableDecomposition.comaximal of Omega.FieldPolynomial."),
                Law("total-multiplicity", "total_multiplicity", "The sum of the multiplicities",
                    All(vp, If(Not(Eq(vp, D(0))), And(Le(C("total", vp), C("degree", vp)),
                    Same(Eq(C("total", vp), C("degree", vp)), Some(Vars(va, vK), Eq(vp, Times(va,
                    C("linearFactors", vK)))))))),
                    "total(p) is the sum of mult(p, I) over the list, a is a real number, and linearFactors(K) is the product of X - x over the members x of a finite list K of real numbers.",
                    "These are Omega.RatioPolynomial.total_multiplicity_le_degree and total_multiplicity_eq_degree_iff."),
                Law("symmetric-functions-of-roots", "symmetric_functions_of_roots", "The elementary symmetric functions of the roots",
                    All(Vars(vp, vk, vj), If(And(Not(Eq(vp, D(0))), Eq(C("total", vp), C("degree",
                    vp)), Eq(Plus(vk, vj), C("degree", vp))), Eq(C("symmetric", vj, C("repeated",
                    vp)), Times(Pow(Neg(D(1)), vj), Frac(C("coeff", vp, vk), C("coeff", vp,
                    C("degree", vp))))))),
                    "repeated(p) lists the computed real roots, each as often as its multiplicity, and symmetric(j, K) is the elementary symmetric function of degree j of the members of K. For j = 1 it is the sum and for j equal to the degree the product of the roots.",
                    "This is Omega.RatioPolynomial.elementarySymmetric_repeatedRoots."))));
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
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Not(Formula value) => new Formula.Not(value);
    private static Formula Neg(Formula value) => new Formula.Negate(value);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula left, Formula right) => new Formula.Power(left, right);
    private static Formula Frac(Formula top, Formula bottom) => new Formula.Fraction(top, bottom);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
