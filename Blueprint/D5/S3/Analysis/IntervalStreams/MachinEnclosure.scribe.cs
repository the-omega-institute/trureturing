using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis.IntervalStreams;

internal sealed class MachinEnclosureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analysis/IntervalStreams/MachinEnclosure";

    public DocumentDefinition Create()
    {
        Formula m = F.Id("M"), e = F.Id("e"), next = Plus(m, D(1)), odd = Plus(Times(D(2), m), D(1));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The rational intervals between consecutive partial sums of the Machin combination have an explicit width, are strictly nested, shrink by more than a factor of twenty-five at every step, and are shorter than any given positive rational number from a computable index on.",
            H("Rational intervals from the Machin combination"),
            Blocks(
                Paragraph(Text("Let A(M) be the sum of (−1)^k x^(2k+1)/(2k+1) over all k below M for x = 1/5, and let B(M) be the same sum for x = 1/239. The interval with index M has the lower endpoint L(M) = 16 min(A(M), A(M+1)) − 4 max(B(M), B(M+1)) and the upper endpoint U(M) = 16 max(A(M), A(M+1)) − 4 min(B(M), B(M+1)). Its width is W(M) = U(M) − L(M).")),
                Paragraph(Text("All values are exact finite ratios, and the theorems hold from M = 0 on. They do not mention the number π, and they do not say to which real number the intervals shrink.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("machin-interval-width", "machin_width", "The width of an interval",
                    All("N", ["M"], Eq(C("W", m), Plus(
                        Over(D(1, 6), Times(Pow(D(5), odd), Paren(odd))), Over(D(4), Times(Pow(D(2, 3, 9), odd), Paren(odd)))))),
                    "The two summands are the first omitted terms of the two alternating sums, multiplied by 16 and by 4.",
                    "This is Omega.Arithmetic.Machin.machinEnclosure_width."),
                Law("machin-interval-nesting", "machin_strictly_nested", "The intervals are strictly nested",
                    All("N", ["M"], And(Lt(C("L", m), C("L", next)), Lt(C("L", next), C("U", next)), Lt(C("U", next), C("U", m)))),
                    "Every interval lies in the interior of the preceding one, and no interval is a single point.",
                    "This is Omega.Arithmetic.Machin.machinEnclosure_strict."),
                Law("machin-interval-contraction", "machin_width_ratio", "Each step shrinks the width by more than a factor of twenty-five",
                    All("N", ["M"], Lt(C("W", next), Over(C("W", m), D(2, 5)))),
                    "The theorem bounds the quotient of consecutive widths from above. It does not state the limit of these quotients.",
                    "This is Omega.Arithmetic.Machin.machinEnclosure_width_succ_lt."),
                Law("machin-interval-precision", "machin_width_below", "A computable index for every precision",
                    All("PositiveRationals", ["e"], All("N", ["M"], If(Le(C("index", e), m), Lt(C("W", m), e)))),
                    "For e = a/b the index is log₂(4b/a)/4 + 1. The quotients and the logarithm are those of natural numbers, rounded down.",
                    "This is Omega.Arithmetic.Machin.machinEnclosure_precision."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
