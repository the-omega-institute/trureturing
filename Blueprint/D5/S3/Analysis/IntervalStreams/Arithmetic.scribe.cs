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
        Formula mu = F.Id("mu");
        Formula nu = F.Id("nu");
        Formula li = C("lower", i, n);
        Formula ui = C("upper", i, n);
        Formula product = Times(i, j);
        Formula wi = C("absWidth", i, n);
        Formula wj = C("absWidth", j, n);
        Formula mi = C("magnitude", i, n);
        Formula mj = C("magnitude", j, n);
        Formula twoOrdered = And(C("ordered", i), C("ordered", j));
        Formula one = C("const", D(1));
        Formula zero = C("const", D(0));
        Formula sumSide = Plus(product, Times(i, k));
        Formula factored = Times(i, Plus(j, k));
        Formula half = new Formula.Fraction(e, D(2));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Interval streams compute: exact products, ring laws up to overlap, explicit moduli.",
            H("Arithmetic of interval streams"),
            Blocks(
                Paragraph(Text("Let α be a commutative ring with a compatible linear order; the order need not be strict, so products of positive elements may vanish. The results on congruence, the laws of addition and multiplication, distributivity, preserved structure, the order of endpoints and the size of a product hold at this generality. The last three results, on the range of a product, on moduli and on the kept bounds of a product, are stated for linear ordered fields. An interval stream I has endpoints lower(I, n) and upper(I, n) in α. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.")),
                Paragraph(Text("The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative neg(I) has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, and magnitude(I, n) is the larger of the absolute values of the two endpoints.")),
                Law("interval-stream-congruence", "overlap_congruence", "Overlap respects sums, negatives and products",
                    And(All(Vars(i, j), Same(C("overlap", C("neg", i), C("neg", j)), C("overlap", i, j))),
                        All(Vars(i, j, p, q), If(And(C("overlap", i, p), C("overlap", j, q)),
                            And(C("overlap", Plus(i, j), Plus(p, q)), C("overlap", product, Times(p, q)))))),
                    "No order of endpoints is assumed. Overlap itself forces enough of it: if one of two overlapping intervals has its endpoints in the wrong order, then both endpoints lie in the other interval.",
                    "So at each level the points between the endpoints of I and those between the endpoints of P have a common member x, and J and Q have a common member y. The number xy lies in the product interval of I and J and in that of P and Q, and two intervals with a common member overlap."),
                Law("interval-stream-ring-laws", "ring_laws", "Laws of addition and multiplication without a quotient",
                    And(All(Vars(i, j), And(Eq(Plus(i, j), Plus(j, i)), Eq(product, Times(j, i)), Eq(Times(C("neg", i), j), C("neg", product)))),
                        All(Vars(i, j, k), And(Eq(Plus(Grp(Seq(Open, Plus(i, j), Close)), k), Plus(i, Grp(Seq(Open, Plus(j, k), Close)))),
                            Eq(Times(Grp(Seq(Open, product, Close)), k), Times(i, Grp(Seq(Open, Times(j, k), Close)))))),
                        All(i, And(Eq(Plus(zero, i), i), Eq(Times(zero, i), zero), Same(Eq(Times(one, i), i), C("ordered", i)),
                            Same(C("overlap", Plus(i, C("neg", i)), zero), C("ordered", i))))),
                    "Commutativity, associativity, the two laws of zero and the rule for the negative of a product are equalities of streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams.",
                    "Each endpoint of (IJ)K is a product xyz of points of the three intervals, hence lies in I(JK), and the reverse inclusion is the same argument read backwards; no order of endpoints enters."),
                Law("interval-stream-distributivity", "distributivity", "Distributivity is an inclusion",
                    And(All(Vars(i, j, k), And(All(n, And(Le(C("lower", sumSide, n), C("lower", factored, n)),
                            Le(C("upper", factored, n), C("upper", sumSide, n)))), C("overlap", factored, sumSide))),
                        All(i, Same(Grp(All(Vars(j, k), If(And(C("ordered", j), C("ordered", k)), Eq(factored, sumSide)))),
                            All(n, Eq(li, ui))))),
                    "The interval of I(J + K) always lies in that of IJ + IK, so the two streams overlap. The two sides agree for all ordered J and K exactly when each interval of I is a single point.",
                    "An endpoint of I(J + K) is x(y + z) = xy + xz, which lies in IJ + IK. The converse of the last clause comes from J = const(1) and K = const(−1): then I(J + K) is constantly zero, while the lower endpoint of IJ + IK is the smaller minus the larger endpoint of I. The order of J and K is needed there: with I = const(1), J = [0, 1] and K with lower endpoint 1 and upper endpoint 0, the left side is [1, 1] and the right side is [0, 2]. This example is not formalized here."),
                Law("interval-stream-structure", "structure_preserved", "Order, nesting and kept bounds under the operations",
                    And(All(i, And(Same(C("ordered", C("neg", i)), C("ordered", i)), Same(C("nested", C("neg", i)), C("nested", i)),
                            Same(C("keeps", C("neg", i)), C("keeps", i)), If(And(C("nested", i), C("ordered", i)),
                                All(Vars(n, m), If(Le(n, m), Le(C("magnitude", i, m), C("magnitude", i, n))))))),
                        All(Vars(i, j), And(If(twoOrdered, C("ordered", Plus(i, j))),
                            If(And(C("nested", i), C("nested", j)), C("nested", Plus(i, j))),
                            If(And(C("keeps", i), C("keeps", j)), C("keeps", Plus(i, j))), C("ordered", product),
                            If(And(C("nested", i), C("ordered", i), C("nested", j), C("ordered", j)), C("nested", product))))),
                    "A product is ordered whatever its factors are, because it runs from a least to a greatest number. For ordered nested factors, later intervals lie inside earlier ones, so their products do too. The clause on magnitudes says that the magnitude at level 0 bounds all later ones.",
                    "For the kept bounds of a sum, let x lie strictly below a + b, where a and b are the lower endpoints at level n, and put g = a + b − x. If some e lies strictly between 0 and g, the later endpoints eventually exceed a − e and b − (g − e), and their sum exceeds x. If there is no such e, an endpoint above a − g is at least a, and the sum again exceeds x. So no division is needed."),
                Law("interval-stream-order-needed", "order_not_removable", "The order of endpoints cannot be omitted for products",
                    All(Vars(x, y), If(Lt(x, y), Some(i, And(Eq(C("lower", i, D(0)), y), Eq(C("upper", i, D(0)), x),
                        C("nested", i), C("keeps", i), new Formula.Not(C("nested", Times(one, i))), new Formula.Not(C("keeps", Times(one, i))))))),
                    "Every interval with its endpoints in the wrong order starts such a stream: take lower endpoint y + 1 and upper endpoint x − 1 at all later levels. The product with const(1) puts the endpoints in order, so its intervals grow from [x, y] to [x − 1, y + 1]."),
                Law("interval-stream-product-size", "magnitude_width_mul", "The exact size of a product",
                    All(Vars(i, j, n), And(Eq(C("magnitude", product, n), Times(mi, mj)),
                        Eq(C("width", product, n), C("max", Times(mi, wj), Times(mj, wi),
                            Minus(Plus(Times(mi, wj), Times(mj, wi)), Times(wi, wj)))))),
                    "Both formulas hold for all streams. In particular the width of IJ is at most magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and at least each of the two terms. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.",
                    "Let a, b be the endpoints of I and c, d those of J. The width is the largest difference of two of the products ac, ad, bc, bd. Products with a common factor differ by an endpoint times the width of the other interval, which gives the first two terms. For the opposite pairs, 2(bd − ac) = (b − a)(c + d) + (a + b)(d − c) and 2(bc − ad) = (b − a)(c + d) − (a + b)(d − c), so the larger absolute value of the two differences is half of |b − a| |c + d| + |a + b| |d − c|. Since |a + b| + |b − a| is twice the larger of |a| and |b|, this is the third term."),
                Law("interval-stream-product-range", "product_range", "The product interval contains nothing but products",
                    All(Vars(i, j, n, z), Same(And(Le(C("lower", product, n), z), Le(z, C("upper", product, n))),
                        Some(Vars(x, y), And(In(x, C("between", li, ui)), In(y, C("between", C("lower", j, n), C("upper", j, n))), Eq(Times(x, y), z))))),
                    "Here α is a linear ordered field and between(a, b) is the closed interval whose endpoints are a and b in either order. The Lean statement is the equality of the product interval with the pointwise product of the two sets.",
                    "One inclusion holds over ordered rings. For the other, walk around the four corners of the box: along an edge one factor is fixed, so by division every number between the products at the two ends of the edge is attained. If z lay between no two neighbouring corner products, it would be strictly below all four of them or strictly above all four. No completeness of α is used. Over the integers the statement fails: [2, 2] times [0, 1] is [0, 2], but 1 is not a product. This example is not formalized here."),
                Law("interval-stream-moduli", "explicit_moduli", "Explicit moduli of sums and products",
                    All(Vars(i, j, mu, nu), If(And(C("modulus", mu, i), C("modulus", nu, j)),
                        And(All(e, If(Lt(D(0), e), All(n, If(Le(C("max", C("mu", half), C("nu", half)), n), Le(C("absWidth", Plus(i, j), n), e))))),
                            All(Vars(a, b), If(All(n, And(Le(mi, a), Le(mj, b))), All(e, If(Lt(D(0), e), All(n, If(
                                Le(C("max", C("mu", new Formula.Fraction(e, Times(D(2), b))), C("nu", new Formula.Fraction(e, Times(D(2), a)))), n),
                                Le(C("absWidth", product, n), e)))))))))),
                    "Here α is a linear ordered field, and modulus(μ, I) says that for every e > 0 and every level n ≥ μ(e) the absolute width of I is at most e. The sum and the product of streams with moduli μ and ν have the displayed moduli; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. For nested ordered streams the magnitudes at level 0 do so, by the result on preserved structure. When A or B is zero, division by zero gives the argument 0; the bound still holds, because a stream of magnitude zero contributes no width.",
                    "For a product the width formula leaves magnitude(I) absWidth(J) + magnitude(J) absWidth(I), and each term is at most e/2. Since magnitudes multiply, AB bounds the magnitude of IJ, so the rule can be applied again to products of several streams.",
                    "The bound on the magnitudes cannot be omitted. Over the rationals, the intervals [n, n] have width zero and the intervals [0, 1/(n + 1)] shrink, but their product [0, n/(n + 1)] does not. This example is not formalized here."),
                Law("interval-stream-kept-bounds", "product_keeps_bounds", "A product keeps its bounds",
                    All(Vars(i, j), If(And(C("keeps", i), C("ordered", i), C("keeps", j), C("ordered", j)), C("keeps", product))),
                    "Here α is a linear ordered field. In the module on levelwise overlap, keeping bounds is a sufficient condition on the outer streams for overlap to be transitive through a middle stream that traps no gap. This result shows that products of ordered streams satisfy that condition again.",
                    "Let t lie strictly below the lower endpoint of IJ at level n. Then t also lies strictly below all products of points of two slightly larger intervals, and the kept bounds place all later endpoints of I and J in these larger intervals. The upper endpoint follows from the lower one by −(IJ) = (−I)J.",
                    "The field cannot be replaced by an ordered ring. Take the polynomials in X over the rationals, ordered so that X exceeds every rational. Let I be [1, 1] at level zero and [1 − 1/m, 1] at level m ≥ 1, and let J be constantly [X, X]. Both are ordered and keep their bounds, since every element below 1 is below some 1 − 1/m. The product has lower endpoint X at level zero and X − X/m at level m, which lies below X − 1. This example is not formalized here."))));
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
