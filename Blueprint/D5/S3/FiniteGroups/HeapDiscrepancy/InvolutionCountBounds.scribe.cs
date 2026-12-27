using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class InvolutionCountBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/InvolutionCountBounds";

    public DocumentDefinition Create()
    {
        Formula g = F.Id("G"), h = F.Id("H"), p = F.Id("p"), n = F.Id("n"), failures = C("failures", p);
        Formula a = C("involutions", g), b = C("involutions", h), size = C("size", g), two = D(2);
        return DocumentDefinition.Create(ScribeNode.Create(
            "A bijection between two finite groups with different numbers of elements of order two fails to preserve x y⁻¹ z on at least a quarter of all triples.",
            H("Bijections between groups with different numbers of elements of order two"),
            Blocks(
                Paragraph(Text("The letters G and H stand for finite groups, and p stands for a map from G to H. Equality in each group is a relation that comes with its operations. The number involutions(G) counts the elements of order two, which differ from the unit and have the unit as their square. The number failures(p) counts the triples (x, y, z) in G for which p(x y⁻¹ z) differs from p(x) p(y)⁻¹ p(z).")),
                Paragraph(Text("The Lean statements take these numbers as hypotheses of the form that exactly n elements have a property. The last theorem says that the numbers exist.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("involution-gap-bound", "involution_gap_bound", "The difference of the numbers of involutions bounds the failures",
                    All(p, If(C("bijective", p), Le(Times(new Formula.Absolute(Less(a, b)), Pow(size, two)), Times(two, failures)))),
                    "In the Lean statement the absolute difference is the sum of the two truncated differences, of which at least one is 0. The bijection comes with its inverse.",
                    "This is Omega.HeapDiscrepancy.heap_discrepancy_involution_gap."),
                Law("quarter-bound", "quarter_bound", "At least a quarter of all triples fail",
                    All(p, If(And(C("bijective", p), Ne(a, b)), Le(Pow(size, D(3)), Times(D(4), failures)))),
                    "The bound does not depend on how different the two numbers are. For groups with equal numbers of involutions there may be no failure at all, for instance when p is an isomorphism.",
                    "This is Omega.HeapDiscrepancy.heap_discrepancy_quarter."),
                Law("counts-exist", "counts_exist", "The two numbers exist",
                    And(Le(a, size), All(p, Le(failures, Times(size, Paren(Times(size, size)))))),
                    "The statement says that there is a number of involutions, which is at most the number of elements, and a number of failures for every map p that respects the relations, which is at most the number of triples. No equality test has to be given, because it follows from a list of all elements without repetition.",
                    "The clauses are Omega.HeapDiscrepancy.exists_involution_count and exists_failure_count."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
