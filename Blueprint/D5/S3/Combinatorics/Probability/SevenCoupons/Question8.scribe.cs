using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.SevenCoupons;

internal sealed class Question8Document : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/zderzhikovshabanov2026groupdrawings");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The maximum probability of collecting all seven coupons in three independent triple draws is one third, with equality exactly for the star laws.",
        H("Seven coupons in three triple draws"),
        Blocks(Describe.Lean(
            DescribeId.Create("seven-coupon-three-draw-maximum"),
            DeclarationHandle.Create(
                "D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_three_draw_maximum"),
            H("Three-draw maximum and attainment"),
            StatementSource.FromAuthor(Disp(Statement())),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text(
                    "This settles the optimal value and exhibits an attaining law for the k = 3 case " +
                    "of Section 8 for (a, b) = (7, 4), with seven coupons and three coupons drawn each time. " +
                    "The simplex consists of all nonnegative real weights on the 35 triples " +
                    "with total mass one. P sums the products of the three weights over all " +
                    "ordered draws whose union is the entire coupon set.")),
                Paragraph(Text(
                    "A maximizer of smallest support has a supported completion for every pair " +
                    "of supported triples. Two-sided variation excludes rectangles in this support. " +
                    "The stationary equations force a disjoint pair, which can be moved to the fixed " +
                    "pair by a coupon permutation. The checked search covers every such support " +
                    "and supplies its relabeling to one of nine covering types.")),
                Paragraph(Text(
                    "The certificate tensor evaluates to one minus three times P on the simplex. " +
                    "The star type has an analytic sum-of-squares bound. For each of the other " +
                    "eight types, cone subdivision covers the nonnegative orthant. Every leaf " +
                    "has nonnegative integer coefficients and strictly positive diagonal coefficients.")),
                Paragraph(Text(
                    "An attaining law puts mass one third on a fixed triple and mass one sixth " +
                    "on each of the four triples of its complement. There are six choices of a " +
                    "pair of distinct complement triples and six orderings per choice."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("seven-coupon-three-draw-equality"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Probability/SevenCoupons/Question8.seven_coupon_probability_eq_third_iff_starLaw"),
                H("All maximizing laws"),
                StatementSource.FromAuthor(Disp(EqualityStatement())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "T is the set of the 35 triples. StarLaw(x,A) means that x assigns " +
                        "one third to A, one sixth to each triple disjoint from A, and zero " +
                        "to every other triple. Each of the 35 choices of A gives a distinct law.")),
                    Paragraph(Text(
                        "At equality, strict positivity rules out the eight non-star types. " +
                        "In the star type, the vanishing squares force the four leaf weights " +
                        "to coincide and the center to carry half their total mass.")),
                    Paragraph(Text(
                        "For an arbitrary maximizer, an uncovered supported pair permits an " +
                        "objective-preserving transfer that removes one of the two triples. " +
                        "Induction on support size reduces to the pair-complete case. A " +
                        "directional gap at the star excludes a last transfer into it."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var x = F.Id("x");
        var y = F.Id("y");
        var simplex = Delta;
        var attainment = Equal(Probability(x), new Formula.Fraction(D(1), D(3)));
        var upperBound = new Formula.Relation(
            Probability(y), FormulaRelationOperator.LessThanOrEqual, Probability(x));
        return new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create("x"), simplex,
            new Formula.Logic(
                attainment,
                FormulaLogicOperator.And,
                Seq(Open, new Formula.Bind(FormulaQuantifier.ForAll,
                    FormulaIdentifier.Create("y"), simplex, upperBound), Close)));
    }

    private static Formula EqualityStatement()
    {
        var x = F.Id("x");
        var center = F.Id("A");
        var value = Equal(Probability(x), new Formula.Fraction(D(1), D(3)));
        var starLaw = Seq(Operatorname, Grp(F.Id("StarLaw")), Open, x, Comma, center, Close);
        var centerExists = new Formula.Bind(FormulaQuantifier.Exists,
            FormulaIdentifier.Create("A"), F.Id("T"), starLaw);
        return new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create("x"), Delta,
            new Formula.Logic(value, FormulaLogicOperator.Iff, Seq(Open, centerExists, Close)));
    }

    private static Formula Probability(Formula weights) => Seq(F.Id("P"), Open, weights, Close);
}
