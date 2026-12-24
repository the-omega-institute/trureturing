using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class ArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/Arithmetic";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("I");
        Formula j = F.Id("J");
        Formula k = F.Id("K");
        Formula p = F.Id("P");
        Formula q = F.Id("Q");
        Formula n = F.Id("n");
        Formula m = F.Id("m");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula z = F.Id("z");
        Formula a = F.Id("A");
        Formula b = F.Id("B");
        Formula e = F.Id("e");
        Formula d = F.Id("d");
        Formula mu = F.Id("mu");
        Formula nu = F.Id("nu");
        Formula big = F.Id("N");
        Formula li = C("lower", i, n);
        Formula ui = C("upper", i, n);
        Formula product = Times(i, j);
        Formula inverse = C("inverse", i);
        Formula wi = C("absWidth", i, n);
        Formula wj = C("absWidth", j, n);
        Formula mi = C("magnitude", i, n);
        Formula mj = C("magnitude", j, n);
        Formula twoOrdered = And(C("ordered", i), C("ordered", j));
        Formula one = C("const", D(1));
        Formula zero = C("const", D(0));
        Formula away = Or(Lt(D(0), li), Lt(ui, D(0)));
        Formula nought = And(Eq(li, D(0)), Eq(ui, D(0)));
        Formula sumSide = Plus(product, Times(i, k));
        Formula factored = Times(i, Plus(j, k));
        Formula half = new Formula.Fraction(e, D(2));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Interval streams compute: exact products, ring laws up to overlap, explicit moduli.",
            H("Arithmetic of interval streams"),
            Blocks(
                Paragraph(Text("Let α be a linear ordered field; the statements on products, sums and negatives that involve no division hold over a linear ordered commutative ring. An interval stream I has endpoints lower(I, n) and upper(I, n) in α. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.")),
                Paragraph(Text("The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative −I has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The inverse has lower endpoint 1/upper(I, n) and upper endpoint 1/lower(I, n), with 1/0 = 0. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, magnitude(I, n) is the larger of the absolute values of the two endpoints, and avoidsZero(I) means that at every level 0 < lower(I, n) or upper(I, n) < 0.")),
                Law("interval-stream-congruence", "overlap_congruence", "Overlap respects sums, negatives and products",
                    All(Vars(i, j, p, q), If(And(C("overlap", i, p), C("overlap", j, q)),
                        And(C("overlap", Plus(i, j), Plus(p, q)), C("overlap", C("neg", i), C("neg", p)), C("overlap", product, Times(p, q))))),
                    "Here neg(I) is −I. No order of endpoints is assumed. Overlap itself forces enough of it: if one of two overlapping intervals has its endpoints in the wrong order, then both endpoints lie in the other interval.",
                    "So at each level the points between the endpoints of I and those between the endpoints of P have a common member x, and J and Q have a common member y. The number xy lies in the product interval of I and J and in that of P and Q, and two intervals with a common member overlap."),
                Law("interval-stream-ring-laws", "ring_laws", "The laws of a commutative ring without a quotient",
                    And(All(Vars(i, j), And(Eq(Plus(i, j), Plus(j, i)), Eq(product, Times(j, i)))),
                        All(Vars(i, j, k), And(Eq(Plus(Grp(Seq(Open, Plus(i, j), Close)), k), Plus(i, Grp(Seq(Open, Plus(j, k), Close)))),
                            Eq(Times(Grp(Seq(Open, product, Close)), k), Times(i, Grp(Seq(Open, Times(j, k), Close)))))),
                        All(i, And(Eq(Plus(zero, i), i), Same(Eq(Times(one, i), i), C("ordered", i)),
                            Same(C("overlap", Plus(i, C("neg", i)), zero), C("ordered", i)))),
                        All(Vars(i, j, k), And(All(n, And(Le(C("lower", sumSide, n), C("lower", factored, n)),
                            Le(C("upper", factored, n), C("upper", sumSide, n)))), C("overlap", factored, sumSide))),
                        All(i, Same(All(Vars(j, k), If(And(C("ordered", j), C("ordered", k)), Eq(factored, sumSide))),
                            All(n, Eq(li, ui))))),
                    "Commutativity, associativity and the law of zero are equalities of streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams. The last two clauses describe distributivity: the interval of I(J + K) always lies in that of IJ + IK, so the two streams overlap, and the two sides agree for all ordered J and K exactly when each interval of I is a single point. Together with the congruence above and the equivalence laws of overlap, the regular streams satisfy the laws of a commutative ring with overlap in the place of equality.",
                    "Each endpoint of (IJ)K is a product xyz of points of the three intervals, hence lies in I(JK), and the reverse inclusion is the same argument read backwards; no order of endpoints enters. An endpoint of I(J + K) is x(y + z) = xy + xz, which lies in IJ + IK. The converse of the last clause comes from J = const(1) and K = const(−1): then I(J + K) is constantly zero, while the lower endpoint of IJ + IK is the smaller minus the larger endpoint of I."),
                Law("interval-stream-nesting", "nesting_preserved", "Order and nesting under the operations",
                    And(All(Vars(i, j), And(C("ordered", product), If(twoOrdered, C("ordered", Plus(i, j))))),
                        All(i, And(If(C("ordered", i), C("ordered", C("neg", i))), If(C("nested", i), And(C("nested", C("neg", i)),
                            If(C("ordered", i), All(Vars(n, m), If(Le(n, m), Le(C("magnitude", i, m), C("magnitude", i, n))))))))),
                        All(Vars(i, j), If(And(C("nested", i), C("nested", j)), And(C("nested", Plus(i, j)),
                            If(twoOrdered, C("nested", product)))))),
                    "A product is ordered whatever its factors are, because it runs from a least to a greatest number. For ordered nested factors, later intervals lie inside earlier ones, so their products do too. The clause on magnitudes says that the magnitude at level 0 bounds all later ones."),
                Law("interval-stream-product-width", "width_mul", "The exact width of a product",
                    All(Vars(i, j, n), Eq(C("width", product, n), C("max", Times(mi, wj), Times(mj, wi),
                        Minus(Plus(Times(mi, wj), Times(mj, wi)), Times(wi, wj))))),
                    "The formula holds for all streams. In particular the width of IJ is at most magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and at least each of the two terms. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.",
                    "Let a, b be the endpoints of I and c, d those of J. The width is the largest difference of two of the products ac, ad, bc, bd. Products with a common factor differ by an endpoint times the width of the other interval, which gives the first two terms. For the opposite pairs, 2(bd − ac) = (b − a)(c + d) + (a + b)(d − c) and 2(bc − ad) = (b − a)(c + d) − (a + b)(d − c), so the larger absolute value of the two differences is half of |b − a| |c + d| + |a + b| |d − c|. Since |a + b| + |b − a| is twice the larger of |a| and |b|, this is the third term."),
                Law("interval-stream-product-range", "product_range", "The product interval contains nothing but products",
                    All(Vars(i, j, n, z), Same(And(Le(C("lower", product, n), z), Le(z, C("upper", product, n))),
                        Some(Vars(x, y), And(In(x, C("between", li, ui)), In(y, C("between", C("lower", j, n), C("upper", j, n))), Eq(Times(x, y), z))))),
                    "Here α is a linear ordered field and between(a, b) is the closed interval whose endpoints are a and b in either order. The Lean statement is the equality of the product interval with the pointwise product of the two sets.",
                    "One inclusion holds over ordered rings. For the other, walk around the four corners of the box: along an edge one factor is fixed, so by division every number between the products at the two ends of the edge is attained. If z lay between no two neighbouring corner products, it would be strictly below all four of them or strictly above all four. No completeness of α is used. Over the integers the statement fails: [2, 2] times [0, 1] is [0, 2], but 1 is not a product. This example is not formalized here."),
                Law("interval-stream-moduli", "explicit_moduli", "Explicit moduli",
                    All(Vars(i, j, mu, nu), If(And(C("modulus", mu, i), C("modulus", nu, j)),
                        And(All(e, If(Lt(D(0), e), All(n, If(Le(C("max", C("mu", half), C("nu", half)), n), Le(C("absWidth", Plus(i, j), n), e))))),
                            All(Vars(a, b), If(All(n, And(Le(mi, a), Le(mj, b))), All(e, If(Lt(D(0), e), All(n, If(
                                Le(C("max", C("mu", new Formula.Fraction(e, Times(D(2), b))), C("nu", new Formula.Fraction(e, Times(D(2), a)))), n),
                                Le(C("absWidth", product, n), e))))))),
                            All(Vars(d, big), If(And(Lt(D(0), d), All(n, If(Le(big, n), And(Le(d, new Formula.Absolute(li)), Le(d, new Formula.Absolute(ui)))))),
                                All(e, If(Lt(D(0), e), All(n, If(Le(C("max", big, C("mu", Times(Times(d, d), e))), n),
                                    Le(C("absWidth", inverse, n), e)))))))))),
                    "Here modulus(μ, I) says that for every e > 0 and every level n ≥ μ(e) the absolute width of I is at most e. The sum, the product and the inverse of streams with moduli μ and ν have the displayed moduli; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. For nested ordered streams the magnitudes at level 0 do so, by the result on nesting. When A or B is zero, division by zero gives the argument 0; the bound still holds, because a stream of magnitude zero contributes no width.",
                    "For a product the width formula leaves magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and each term is at most e/2. For an inverse the width is width(I, n)/(lower(I, n) upper(I, n)), and the denominator has absolute value at least d². Only the size of the endpoints matters here; if they have opposite signs, the inverse has its endpoints in the wrong order but its absolute width obeys the same bound.",
                    "The bound on the magnitudes cannot be omitted. Over the rationals, the intervals [n, n] have width zero and the intervals [0, 1/(n + 1)] shrink, but their product [0, n/(n + 1)] does not. This example is not formalized here."),
                Law("interval-stream-kept-bounds", "bounds_preserved", "Kept bounds under the operations",
                    And(All(i, If(C("keeps", i), C("keeps", C("neg", i)))),
                        All(Vars(i, j), If(And(C("keeps", i), C("keeps", j)), And(C("keeps", Plus(i, j)), If(twoOrdered, C("keeps", product)))))),
                    "Keeping bounds is the condition under which overlap is transitive through a shrinking stream, so this result keeps computations inside the class where overlap is an equivalence relation.",
                    "For a product, let t lie strictly below the lower endpoint of IJ at level n. Then t also lies strictly below all products of points of two slightly larger intervals, and the kept bounds place all later endpoints of I and J in these larger intervals. The upper endpoint follows from the lower one by −(IJ) = (−I)J."),
                Law("interval-stream-order-needed", "order_not_removable", "The order of endpoints cannot be omitted for products",
                    All(Vars(x, y), If(Lt(x, y), Some(i, And(Eq(C("lower", i, D(0)), y), Eq(C("upper", i, D(0)), x),
                        C("nested", i), C("keeps", i), new Formula.Not(C("nested", Times(one, i))), new Formula.Not(C("keeps", Times(one, i))))))),
                    "Every interval with its endpoints in the wrong order starts such a stream: take lower endpoint y + 1 and upper endpoint x − 1 at all later levels. The product with const(1) puts the endpoints in order, so its intervals grow from [x, y] to [x − 1, y + 1]."),
                Law("interval-stream-inverse", "inverse_laws", "Laws of the inverse",
                    And(All(i, And(If(C("ordered", i), Same(C("ordered", inverse), All(n, Or(Grp(Seq(Open, away, Close)), Grp(Seq(Open, nought, Close)))))),
                            Same(C("overlap", Times(i, inverse), one), All(n, new Formula.Not(Grp(Seq(Open, nought, Close))))))),
                        All(Vars(i, j), If(And(C("avoidsZero", i), C("avoidsZero", j)),
                            And(If(C("overlap", i, j), C("overlap", inverse, C("inverse", j))),
                                If(And(twoOrdered, C("overlap", inverse, C("inverse", j))), C("overlap", i, j))))),
                        All(i, If(And(C("avoidsZero", i), C("ordered", i)), And(If(C("nested", i), C("nested", inverse)), If(C("keeps", i), C("keeps", inverse)))))),
                    "A stream that avoids zero only from some level on is covered by dropping the earlier levels. For streams that avoid zero, overlapping intervals lie on the same side of zero, and taking reciprocals reverses the order there.",
                    "Avoiding zero cannot be omitted from the congruence. An ordered stream overlaps itself; by the first clause, its inverse overlaps itself only if every interval lies on one side of zero or is [0, 0]."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Lt(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThan, right);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula In(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
