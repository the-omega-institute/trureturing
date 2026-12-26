using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class RationalArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/RationalArithmetic";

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
            "Interval-stream sums, negatives and products over exact ratios: laws, bounds, moduli.",
            H("Arithmetic of rational interval streams"),
            Blocks(
                Paragraph(Text("Endpoints are exact finite ratios: an integer numerator over a positive natural denominator. Equality and order compare ratios by value, so an equation between streams says that lower endpoints and upper endpoints agree as ratios at every level. An interval stream I has endpoints lower(I, n) and upper(I, n), in either order unless a statement says otherwise. As in the module on levelwise overlap, ordered(I) means lower(I, n) ≤ upper(I, n) for all n, nested(I) means that lower endpoints never decrease and upper endpoints never increase, keeps(I) means that every strict bound given by an endpoint holds for all endpoints of the same kind from some later level on, and overlap(I, J) means lower(I, n) ≤ upper(J, n) and lower(J, n) ≤ upper(I, n) for all n.")),
                Paragraph(Text("The operations act level by level. The sum adds lower endpoints and upper endpoints. The negative neg(I) has lower endpoint −upper(I, n) and upper endpoint −lower(I, n). The product runs from the least to the greatest of the four products of an endpoint of I and an endpoint of J. The stream const(c) has all endpoints equal to c. Further, width(I, n) = upper(I, n) − lower(I, n), absWidth(I, n) is its absolute value, and magnitude(I, n) is the larger of the absolute values of the two endpoints.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, which proves each law for one interval or one sequence of intervals of exact ratios. The theorems below apply those proofs. The module on the arithmetic of interval streams states the same laws for linear ordered rings and fields.")),
                Law("rational-interval-stream-congruence", "overlap_congruence", "Overlap respects sums, negatives and products",
                    And(All(Vars(i, j), Same(C("overlap", C("neg", i), C("neg", j)), C("overlap", i, j))),
                        All(Vars(i, j, p, q), If(And(C("overlap", i, p), C("overlap", j, q)),
                            And(C("overlap", Plus(i, j), Plus(p, q)), C("overlap", product, Times(p, q)))))),
                    "No order of endpoints is assumed.",
                    "This theorem applies Omega.RatioInterval.overlap_neg_iff, overlap_add and overlap_mul at each level."),
                Law("rational-interval-stream-ring-laws", "ring_laws", "Laws of addition and multiplication without a quotient",
                    And(All(Vars(i, j), And(Eq(Plus(i, j), Plus(j, i)), Eq(product, Times(j, i)), Eq(Times(C("neg", i), j), C("neg", product)))),
                        All(Vars(i, j, k), And(Eq(Plus(Grp(Seq(Open, Plus(i, j), Close)), k), Plus(i, Grp(Seq(Open, Plus(j, k), Close)))),
                            Eq(Times(Grp(Seq(Open, product, Close)), k), Times(i, Grp(Seq(Open, Times(j, k), Close)))))),
                        All(i, And(Eq(Plus(zero, i), i), Eq(Times(zero, i), zero), Same(Eq(Times(one, i), i), C("ordered", i)),
                            Same(C("overlap", Plus(i, C("neg", i)), zero), C("ordered", i))))),
                    "Commutativity, associativity, the two laws of zero and the rule for the negative of a product hold for all streams. The law of one and, up to overlap, the law of the negative hold exactly for the ordered streams.",
                    "This theorem applies Omega.RatioInterval.add_comm, mul_comm, neg_mul, add_assoc, mul_assoc, zero_add, zero_mul, one_mul_iff and overlap_add_neg_iff at each level."),
                Law("rational-interval-stream-distributivity", "distributivity", "Distributivity is an inclusion",
                    And(All(Vars(i, j, k), And(All(n, And(Le(C("lower", sumSide, n), C("lower", factored, n)),
                            Le(C("upper", factored, n), C("upper", sumSide, n)))), C("overlap", factored, sumSide))),
                        All(i, Same(Grp(All(Vars(j, k), If(And(C("ordered", j), C("ordered", k)), Eq(factored, sumSide)))),
                            All(n, Eq(li, ui))))),
                    "The endpoints of I(J + K) lie between those of IJ + IK, so the two streams overlap. The two sides agree for all ordered J and K exactly when the two endpoints of I are equal at every level.",
                    "This theorem applies Omega.RatioInterval.mul_add_inside, overlap_mul_add and mul_add_same_iff at each level. For the last clause, the hypothesis on streams is used at constant streams J and K."),
                Law("rational-interval-stream-structure", "structure_preserved", "Order, nesting and kept bounds under the operations",
                    And(All(i, And(Same(C("ordered", C("neg", i)), C("ordered", i)), Same(C("nested", C("neg", i)), C("nested", i)),
                            Same(C("keeps", C("neg", i)), C("keeps", i)), If(And(C("nested", i), C("ordered", i)),
                                All(Vars(n, m), If(Le(n, m), Le(C("magnitude", i, m), C("magnitude", i, n))))))),
                        All(Vars(i, j), And(If(twoOrdered, C("ordered", Plus(i, j))),
                            If(And(C("nested", i), C("nested", j)), C("nested", Plus(i, j))),
                            If(And(C("keeps", i), C("keeps", j)), C("keeps", Plus(i, j))), C("ordered", product),
                            If(And(C("nested", i), C("ordered", i), C("nested", j), C("ordered", j)), C("nested", product))))),
                    "A product is ordered whatever its factors are. The clause on magnitudes says that the magnitude at level 0 of a nested ordered stream bounds all later ones.",
                    "At each level this theorem applies Omega.RatioInterval.ordered_neg_iff, inside_neg_iff, magnitude_le_of_inside, ordered_add, inside_add, ordered_mul and mul_inside. The clauses on kept bounds are Omega.RatioInterval.Sequence.keeps_neg_iff and keeps_add."),
                Law("rational-interval-stream-kept-bounds", "product_keeps_bounds", "A product keeps its bounds",
                    All(Vars(i, j), If(And(C("keeps", i), C("ordered", i), C("keeps", j), C("ordered", j)), C("keeps", product))),
                    "In the module on levelwise overlap, keeping bounds is a sufficient condition on the outer streams for overlap to be transitive through a middle stream that traps no gap. Products of ordered streams that keep their bounds satisfy that condition again.",
                    "This is the direct application of Omega.RatioInterval.Sequence.keeps_mul to the levels of I and J."),
                Law("rational-interval-stream-order-needed", "order_not_removable", "The order of endpoints cannot be omitted for products",
                    All(Vars(x, y), If(Lt(x, y), Some(i, And(Eq(C("lower", i, D(0)), y), Eq(C("upper", i, D(0)), x),
                        C("nested", i), C("keeps", i), new Formula.Not(C("nested", Times(one, i))), new Formula.Not(C("keeps", Times(one, i))))))),
                    "Every interval with its endpoints in the wrong order starts such a stream. The first two equations hold for the ratios as written, numerator and denominator included.",
                    "This is Omega.RatioInterval.Sequence.exists_nested_mul_not_keeps, with its sequence of intervals read as a stream."),
                Law("rational-interval-stream-product-size", "magnitude_width_mul", "The exact size of a product",
                    All(Vars(i, j, n), And(Eq(C("magnitude", product, n), Times(mi, mj)),
                        Eq(C("width", product, n), C("max", Times(mi, wj), Times(mj, wi),
                            Minus(Plus(Times(mi, wj), Times(mj, wi)), Times(wi, wj)))))),
                    "Both formulas hold for all streams. The Lean statement takes the maximum of the first two terms first. For two copies of [−1, 1] the three terms are 2, 2 and 0 and the width is 2; for two copies of [1, 2] they are 2, 2 and 3 and the width is 3.",
                    "This theorem applies Omega.RatioInterval.magnitude_mul and width_mul at each level."),
                Law("rational-interval-stream-product-range", "product_range", "The product interval contains nothing but products",
                    All(Vars(i, j, n, z), Same(And(Le(C("lower", product, n), z), Le(z, C("upper", product, n))),
                        Some(Vars(x, y), And(In(x, C("between", li, ui)), In(y, C("between", C("lower", j, n), C("upper", j, n))), Eq(Times(x, y), z))))),
                    "Here between(a, b) is the set of ratios from the smaller to the larger of a and b. No completeness is used.",
                    "This is the direct application of Omega.RatioInterval.mul_range to the intervals at level n."),
                Law("rational-interval-stream-moduli", "explicit_moduli", "Explicit moduli of sums and products",
                    All(Vars(i, j, mu, nu), If(And(C("modulus", mu, i), C("modulus", nu, j)),
                        And(All(e, If(Lt(D(0), e), All(n, If(Le(C("max", C("mu", half), C("nu", half)), n), Le(C("absWidth", Plus(i, j), n), e))))),
                            All(Vars(a, b), If(All(n, And(Le(mi, a), Le(mj, b))), All(e, If(Lt(D(0), e), All(n, If(
                                Le(C("max", C("mu", new Formula.Fraction(e, Times(D(2), b))), C("nu", new Formula.Fraction(e, Times(D(2), a)))), n),
                                Le(C("absWidth", product, n), e)))))))))),
                    "Here modulus(μ, I) says that for every ratio e > 0 and every level n ≥ μ(e) the absolute width of I is at most e; mu and nu are written for μ and ν. The numbers A and B bound the magnitudes of I and J at all levels. The reciprocal of zero is zero, so mu is read at 0 when B is zero, nu is read at 0 when A is zero, and the bound still holds.",
                    "The two clauses are Omega.RatioInterval.Sequence.modulus_add and modulus_mul."))));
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
