using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class RealArithmeticDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/RealArithmetic";

    public DocumentDefinition Create()
    {
        Formula i = F.Id("I");
        Formula j = F.Id("J");
        Formula n = F.Id("n");
        Formula big = F.Id("N");
        Formula x = F.Id("x");
        Formula y = F.Id("y");
        Formula z = F.Id("z");
        Formula frame = And(C("keeps", i), C("ordered", i), C("keeps", j), C("ordered", j));
        Formula pair = And(C("liesIn", x, i), C("liesIn", y, j));
        Formula product = Times(i, j);
        Formula inverse = C("inverse", i);
        Formula away = Or(Grp(Seq(Open, And(Lt(D(0), C("lower", i, n)), Lt(D(0), C("upper", i, n))), Close)), Grp(Seq(Open, And(Lt(C("lower", i, n), D(0)), Lt(C("upper", i, n), D(0))), Close)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "Operations on rational interval streams compute the operations on their reals.",
            H("Rational interval streams and real arithmetic"),
            Blocks(
                Paragraph(Text("Streams here have rational endpoints. For a real number r, liesIn(r, I) says that r belongs to every interval of I. The operations and the width are those of the module on the arithmetic of interval streams, and the inverse and avoidsZero, which asks that both endpoints have the same sign at every level, are those of the module on inverses; ordered, keeps, nested and overlap are those of the module on levelwise overlap. A stream is regular when it is ordered, keeps its bounds and for every rational e > 0 has a level of width below e.")),
                Law("interval-stream-real-operations", "lies_in_operations", "The reals in a product are the products of the reals",
                    And(All(Vars(i, j), If(frame, All(z, And(
                            Same(C("liesIn", z, product), Some(Vars(x, y), And(pair, Eq(Times(x, y), z)))),
                            Same(C("liesIn", z, Plus(i, j)), Some(Vars(x, y), And(pair, Eq(Plus(x, y), z)))))))),
                        All(Vars(i, z), And(Same(C("liesIn", z, C("neg", i)), C("liesIn", new Formula.Negate(z), i)),
                            If(C("avoidsZero", i), Same(C("liesIn", z, inverse), C("liesIn", new Formula.Fraction(D(1), z), i)))))),
                    "The widths need not shrink: a stream may close in on a real interval, and the operations then act on these intervals as sets. In the last clause 1/z is 0 for z = 0, which does not lie in I. The clauses on negatives and inverses need neither the order of endpoints nor kept bounds.",
                    "If I is ordered and keeps its bounds, its lower endpoints converge to their supremum L, its upper endpoints to their infimum U, and the reals in all intervals form [L, U]. If z lies in all intervals of IJ, it lies between the limits of their endpoints, which are the least and the greatest corner product of [L, U] and the corresponding interval for J. By the theorem on the range of a product, applied over the reals, z is a product of a point of each. For sums the two points are chosen directly.",
                    "For products and sums neither hypothesis can be omitted. The product of any stream I with const(0) is constantly [0, 0] and contains 0, so the first equivalence fails whenever I has no real number in common to all its intervals. An example that is ordered but does not keep its bounds alternates between [0, 1] and [2, 3]; an example that keeps its bounds but is not ordered has constant lower endpoint 1 and upper endpoint 0. For sums, add to the first example the stream alternating between [4, 5] and [2, 3], which gives constantly [4, 6], and to the second the constant stream [0, 1], which gives constantly [1, 1]. For the inverse, the constant stream [−1, 1] contains 1/2, but its inverse contains no real number. These examples are not formalized here."),
                Law("interval-stream-real-field", "regular_streams_are_reals", "Regular streams up to overlap are the real numbers",
                    And(All(x, Some(i, And(C("nested", i), All(n, Eq(C("width", i, n), new Formula.Fraction(D(1), new Formula.Power(D(2), n)))), C("regular", i), C("liesIn", x, i)))),
                        All(i, If(C("regular", i), Grp(Seq(Open, Exists, Bang, Sp, x, Comma, Sp, C("liesIn", x, i), Close)))),
                        All(Vars(i, x), If(And(C("regular", i), C("liesIn", x, i)), And(C("regular", C("neg", i)), C("liesIn", new Formula.Negate(x), C("neg", i)),
                            Same(new Formula.Relation(x, FormulaRelationOperator.NotEqual, D(0)), Some(big, All(n, If(Le(big, n), away)))),
                            If(C("avoidsZero", i), And(C("regular", inverse), C("liesIn", new Formula.Fraction(D(1), x), inverse)))))),
                        All(Vars(i, j, x, y), If(And(C("regular", i), C("regular", j), pair), And(Same(C("overlap", i, j), Eq(x, y)),
                            C("regular", Plus(i, j)), C("liesIn", Plus(x, y), Plus(i, j)), C("regular", product), C("liesIn", Times(x, y), product))))),
                    "Each regular stream has one real number, every real number occurs, already for nested streams of width 1/2 to the power n at level n, and overlap is equality of these numbers. Sums, negatives, products and, for nonzero numbers after dropping finitely many levels, inverses of streams carry the corresponding real numbers. So overlap can be used as equality in computations with streams, without forming a quotient type: every polynomial identity that holds for real numbers holds for regular streams up to overlap. This packaged form is not a separate Lean declaration. Regularity prescribes no rate; the rates of sums, products and inverses are given by the explicit moduli in the two preceding modules.",
                    "For a real x the stream with lower endpoint ⌊2ⁿx⌋/2ⁿ and upper endpoint (⌊2ⁿx⌋ + 1)/2ⁿ is nested. Overlap of two regular streams gives a common real, which must be the one real of each. Regularity of a product follows from the previous theorem: its only common real is xy, and a stream that keeps its bounds and has exactly one common real has arbitrarily small widths. If x is nonzero, some interval is narrower than |x| and therefore lies on one side of zero; the kept bounds extend this to all later levels."))));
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
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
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
