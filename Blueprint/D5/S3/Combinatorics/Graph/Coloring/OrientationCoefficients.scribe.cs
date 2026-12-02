using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class OrientationCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/OrientationCoefficients.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Covers recover the tree edges.",
        H("Chromatic coefficients of tree orientations"),
        Blocks(
            Describe.Lean(DescribeId.Create("orientation-top-coefficient"), DeclarationHandle.Create(Prefix + "top_coefficient"),
                H("The coefficient at the edge count"), StatementSource.FromAuthor(Disp(topcoefficientFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At the edge count every arc must be an ascent. The corresponding colorings increase along every oriented edge."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orientation-matching-orientation"), DeclarationHandle.Create(Prefix + "matching_orientation"),
                H("Detecting an outward orientation"), StatementSource.FromAuthor(Disp(matchingorientationFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equality of the coefficient tables gives equal vertex counts by summing the color exponents. Both graphs are trees, so the edge counts agree. The largest first-color exponent in the top ascent coefficient identifies the unique source of the matching orientation. Every vertex is reached from that source."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Graphs(Formula body) =>
        All("V", V("Type"), All("W", V("Type"),
            Seq(OpenBracket, Call("Fintype", V("V")), CloseBracket, Sp,
                OpenBracket, Call("Fintype", V("W")), CloseBracket, Sp,
                All("G", Call("SimpleGraph", V("V")), All("H", Call("SimpleGraph", V("W")), body)))));
    private static Formula Trees(Formula body) =>
        Implies(Call("IsTree", V("G")), Implies(Call("IsTree", V("H")), body));

    private static Formula topcoefficientFormula() =>
        All("V", V("Type"), Seq(OpenBracket, Call("Fintype", V("V")), CloseBracket, Sp,
            All("G", Call("SimpleGraph", V("V")), All("D", Call("Orientation", V("G")),
                Equal(Call("chromaticCoefficients", V("D"), Call("edgeCount", V("G"))),
                    Call("strictCoefficients", V("D")))))));

    private static Formula matchingorientationFormula() =>
        Graphs(Trees(All("r", V("V"), All("E", Call("Orientation", V("H")),
            Implies(Equal(Call("chromaticCoefficients", Call("away", V("G"), V("r"))),
                Call("chromaticCoefficients", V("E"))),
                Bind(FormulaQuantifier.Exists, "s", V("W"),
                    And(All("b", V("W"), Iff(Call("IsSource", V("E"), V("b")), Equal(V("b"), V("s")))),
                        And(Equal(V("E"), Call("away", V("H"), V("s"))),
                            Equal(Call("strictCoefficients", Call("away", V("G"), V("r"))),
                                Call("strictCoefficients", V("E")))))))))));
}
