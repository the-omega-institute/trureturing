using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Additive;

internal sealed class HouZhaoFirstOrderRangeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Additive/HouZhaoFirstOrderRange.";
    private const string ProblemSlug = "hou-zhao-2026-ternary-first-order-distance-range";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Hamming/hou2026sumfreedom");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every input dimension at least two, the attainable minimum weights of the original "
            + "ternary first-order Hou–Zhao codes are four and five. Minimum weight at least five forces full parity rank.",
        H("Minimum weight of ternary first-order Hou–Zhao codes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("first-order-distance-range"),
                DeclarationHandle.Create(Prefix + "houZhaoFirstOrderRange"),
                H("Attainable minimum weights"),
                StatementSource.FromAuthor(Disp(RangeFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In v1, §4.2, printed p. 14, Hou and Zhao ask for the ranges of "
                        + "dimension and minimum weight immediately after Theorem 4.6. Version 2 "
                        + "retains the code in (4.7) and omits the question paragraph. Here the field "
                        + "is ternary and the sum-freedom order is one. The input dimension n is any "
                        + "natural number at least two, and d ranges over all extended naturals.")),
                    Paragraph(Text("SumFree requires a nonzero sum of the map values on every affine "
                        + "line. The original code is the kernel of the rows 1, the n input coordinates "
                        + "and the n output coordinates, evaluated on all N = 3ⁿ points. "
                        + "The minimum weight is the infimum of the Hamming weights of nonzero kernel "
                        + "words and has value infinity for the zero code.")),
                    Paragraph(Text("The constant and input-coordinate checks exclude weights one and "
                        + "two. At weight three the constant check forces three equal coefficients. "
                        + "The input points then sum to zero and form an affine line. The output "
                        + "check would make the sum on that line zero, contrary to sum-freedom.")),
                    Paragraph(Text("On m positions, the ternary words of weight at most two number "
                        + "1 + 2m². If the minimum weight is at least six, discard one position, "
                        + "extend the remaining words by zero and take syndromes modulo the span of "
                        + "the discarded column. That column is nonzero by the constant row. A "
                        + "collision would give a nonzero kernel word of weight at most five. The "
                        + "quotient has size at most 3^(2n) = N², which is smaller than "
                        + "1 + 2(N−1)² for N ≥ 9.")),
                    Paragraph(Text("Coordinatewise squaring is sum-free and has a signed rectangle "
                        + "of weight four on two coordinate axes. For distance five, identify the "
                        + "coordinate space linearly with the field of 3ⁿ elements and square there. "
                        + "The line sum in direction v is −v². A word of weight four would have two coefficients "
                        + "of each sign after scaling, making the two corresponding pairs of support points "
                        + "agree in their sum and sum of squares. In characteristic three this "
                        + "determines their product and forces the pairs to share a point."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create(ProblemSlug), ResolutionKind.Proved)),
            Describe.Lean(
                DescribeId.Create("first-order-dimension-at-least-five"),
                DeclarationHandle.Create(Prefix + "houZhaoFirstOrderDimensionAtLeastFive"),
                H("Kernel dimension at minimum weight at least five"),
                StatementSource.FromAuthor(Disp(DimensionFormula())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural n and every map on the corresponding ternary "
                        + "coordinate space, minimum weight at least five implies the displayed dimension. "
                        + "The threshold is in the extended naturals and includes infinity for the zero code. "
                        + "The dimension formula uses natural-number subtraction.")),
                    Paragraph(Text("When the minimum weight is at least five, the syndromes of distinct words of weight at "
                        + "most two on all N positions are distinct. There are 1 + 2N² such words. "
                        + "A parity rank of at most 2n would give at most N² syndromes. Thus the "
                        + "rank is 2n + 1 and rank–nullity gives the original kernel dimension."))),
                DescribeRole.Theorem))));

    private static Formula RangeFormula()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        var h = F.Id("h");
        var witness = Bind(FormulaQuantifier.Exists, "h", Map(n),
            Logic(Call("SumFree", Field(), D(1), h), FormulaLogicOperator.And, Eq(Weight(n, h), d)));
        var possibilities = Logic(Eq(d, D(4)), FormulaLogicOperator.Or, Eq(d, D(5)));
        var iff = Logic(Paren(witness), FormulaLogicOperator.Iff, Paren(possibilities));
        var distance = All("d", Name("ENat"), iff);
        var bound = new Formula.Relation(D(2), FormulaRelationOperator.LessThanOrEqual, n);
        return All("n", Name("Nat"), Logic(bound, FormulaLogicOperator.Implies, Paren(distance)));
    }

    private static Formula DimensionFormula()
    {
        var n = F.Id("n");
        var h = F.Id("h");
        var parityRankWithoutConstant = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, n);
        var difference = new Formula.Binary(new Formula.Power(D(3), n), FormulaBinaryOperator.Subtract,
            parityRankWithoutConstant);
        var dimension = new Formula.Binary(difference, FormulaBinaryOperator.Subtract, D(1));
        var consequence = Eq(Call("codeDim", n, D(1), h), dimension);
        var threshold = new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, Weight(n, h));
        return All("n", Name("Nat"), All("h", Map(n),
            Logic(threshold, FormulaLogicOperator.Implies, consequence)));
    }

    private static Formula Field() => Call("ZMod", D(3));
    private static Formula Map(Formula n)
    {
        var point = new Formula.TypeArrow(Call("Fin", n), Field());
        return new Formula.TypeArrow(Paren(point), Paren(point));
    }
    private static Formula Weight(Formula n, Formula h) => Call("minimumWeight", Field(), n, D(1), h);
    private static Formula Name(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(left, op, right);
    private static Formula Paren(Formula formula) => Seq(Open, formula, Close);
}
