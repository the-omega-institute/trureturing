using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeColouring.IntervalColoring;

internal sealed class PotentialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/EdgeLabeling/lin2026takagi");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A triangular cut profile bounds the sum of the two interior endpoint values of an integer comparison table.",
        H("The discrete cut-potential comparison"),
        Blocks(
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-weight"),
                DeclarationHandle.Create(Prefix + "weight"), H("The contribution of one color"),
                StatementSource.FromAuthor(Disp(WeightStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The weight at cut x with step b for a color at y is max(b − |x − y|, 0) in the integers."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-iscutprofile"),
                DeclarationHandle.Create(Prefix + "IsCutProfile"), H("Cut profiles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every color has an interior coordinate. At each interior cut x, either no color has coordinate x, or there is a positive b with b ≤ x and x + b ≤ n and the sum of the triangular weights is at most b(2b − 1). The sum counts colors with equal coordinates separately."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-comparison-endpoint-bound"),
                DeclarationHandle.Create(Prefix + "comparison_endpoint_bound"), H("The endpoint bound"),
                StatementSource.FromAuthor(Disp(ComparisonEndpointBoundStatement())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Take n ≥ 2 and a nonnegative integer k. The comparison V is nonpositive at 0 and n. At every admissible pair x,b its second difference is at most knb. The least minimizer of the difference from the normalized cut potential cannot be negative. At an empty cut use step one. Adding the inequalities at 1 and n − 1 gives V(1) + V(n − 1) ≤ kn(2n − 2 − span), with the final subtraction in the integers."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-potential"),
                DeclarationHandle.Create(Prefix + "potential"), H("The cut potential"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The quadratic cut term is reduced by the sum of positive ramps over all colors."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-normalized"),
                DeclarationHandle.Create(Prefix + "normalized"), H("The scaled normalized potential"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Subtract the potential from its endpoint chord and scale by the integer factors."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-difference"),
                DeclarationHandle.Create(Prefix + "potential_diff"), H("Triangular second differences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The sum of triangular weights measures the second difference of the ramp terms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-pointwise"),
                DeclarationHandle.Create(Prefix + "comparison_pointwise_bound"), H("Pointwise comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The least-minimizer argument applies at every cut, with step one at an empty cut."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-endpoints"),
                DeclarationHandle.Create(Prefix + "potential_endpoints"), H("Endpoint values and slope"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The potential vanishes at zero and one. The slope at the last cut counts every color once."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-window"),
                DeclarationHandle.Create(Prefix + "potential_window"), H("Extracting window multiplicity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The difference of boundary slopes equals twice the window length minus the number of colors in the closed window."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("intervalcoloring-potential-lower"),
                DeclarationHandle.Create(Prefix + "potential_lower"), H("Scalar lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every ramp is at most x−1, so all span many ramps give the stated bound."))), DescribeRole.Theorem))));

    private static Formula WeightStatement() =>
        All("x", V("Nat"), All("b", V("Nat"), All("y", V("Nat"), Eq(Call("weight", V("x"),
            V("b"), V("y")), Call("max", Sub(Call("Int", V("b")), Call("abs", Sub(Call("Int",
            V("x")), Call("Int", V("y"))))), Num(0))))));

    private static Formula ComparisonEndpointBoundStatement() =>
        All("s", V("Nat"), All("n", V("Nat"), All("k", V("Int"), All("V", Arrow(V("Nat"),
            V("Int")), All("coord", Arrow(Call("Fin", V("s")), V("Nat")), Imp(And(Le(Num(2),
            V("n")), And(Le(Num(0), V("k")), And(Call("IsCutProfile", V("n"),
            V("coord")), And(Le(App(V("V"), Num(0)), Num(0)), And(Le(App(V("V"),
            V("n")), Num(0)), All("x", V("Nat"), All("b", V("Nat"), Imp(And(Le(V("x"),
            V("n")), And(Le(V("b"), V("x")), Le(Add(V("x"), V("b")), V("n")))),
            Le(Sub(Sub(Mul(Num(2), App(V("V"), V("x"))), App(V("V"), Sub(V("x"),
            V("b")))), App(V("V"), Add(V("x"), V("b")))), Mul(Mul(V("k"), Call("Int",
            V("n"))), Call("Int", V("b")))))))))))), Le(Add(App(V("V"), Num(1)),
            App(V("V"), Sub(V("n"), Num(1)))), Mul(Mul(V("k"), Call("Int", V("n"))),
            Sub(Sub(Mul(Num(2), Call("Int", V("n"))), Num(2)), Call("Int", V("s")))))))))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Num(long value) => new Formula.Number(value);
    private static Formula App(Formula f, params Formula[] args) => new Formula.Apply(f, [.. args]);
    private static Formula Call(string name, params Formula[] args) => App(new Formula.NamedConstant(FormulaIdentifier.Create(name)), args);
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Arrow(Formula a, Formula b) => new Formula.TypeArrow(a, b);
    private static Formula Eq(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.Equal, b);
    private static Formula Le(Formula a, Formula b) => new Formula.Relation(a, FormulaRelationOperator.LessThanOrEqual, b);
    private static Formula Add(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Add, b);
    private static Formula Sub(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Subtract, b);
    private static Formula Mul(Formula a, Formula b) => new Formula.Binary(a, FormulaBinaryOperator.Multiply, b);
    private static Formula And(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.And, Seq(Open, b, Close));
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));
}
