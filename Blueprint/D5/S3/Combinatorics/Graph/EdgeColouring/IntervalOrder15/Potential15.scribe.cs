using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalOrder15;

internal sealed class Potential15Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite differences of the comparison table are bounded by 15 times the step.",
        H("The order-15 integer comparison table"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalorder15-potential15-comparison"),
                DeclarationHandle.Create(Prefix + "comparison"), H("The comparison values"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The table multiplies the order-15 comparison function in Lin’s §3 by 15. The values at 0 and 15 are zero. The values at 1 and 14 are both 31. The definition returns zero outside the table."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalorder15-potential15-comparison-diff"),
                DeclarationHandle.Create(Prefix + "comparison_diff"), H("All admissible second differences"),
                StatementSource.FromAuthor(Disp(ComparisonDiffStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For natural x,b with x ≤ 15, b ≤ x and x + b ≤ 15, the second difference is at most 15b. The finite check covers all 72 admissible pairs, including zero steps."))), DescribeRole.Theorem))));

    private static Formula ComparisonDiffStatement() =>
        All("x", V("Nat"), All("b", V("Nat"), Imp(And(Le(V("x"), Num(15)), And(Le(V("b"),
            V("x")), Le(Add(V("x"), V("b")), Num(15)))), Le(Sub(Sub(Mul(Num(2),
            App(V("comparison"), V("x"))), App(V("comparison"), Sub(V("x"), V("b")))),
            App(V("comparison"), Add(V("x"), V("b")))), Mul(Num(15), Call("Int",
            V("b")))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.And, Seq(Open, b, Close));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));
}
