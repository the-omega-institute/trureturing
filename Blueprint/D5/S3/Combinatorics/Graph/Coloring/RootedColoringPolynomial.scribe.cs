using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class RootedColoringPolynomialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/RootedColoringPolynomial.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict coefficient tables determine the rooted order.",
        H("Strict coloring polynomials of rooted orders"),
        Blocks(
            Describe.Lean(DescribeId.Create("rootedcompletenessatalphabet"), DeclarationHandle.Create(Prefix + "rootedCompletenessAtAlphabet"),
                H("A bounded strict-coloring polynomial determines the rooted order"), StatementSource.FromAuthor(Disp(rootedCompletenessAtAlphabetFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assigning the new least color forces it to occur exactly once at the root. The remaining assignment splits over the child branches. Without that color the polynomial restricts to the old palette. Reconstruction matches the child branches and glues their order isomorphisms."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rootedcompleteness"), DeclarationHandle.Create(Prefix + "rootedCompleteness"),
                H("Strict coefficient tables determine the rooted order"), StatementSource.FromAuthor(Disp(rootedCompletenessFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The coefficient of a monomial counts the strict colorings with that exponent profile. Equality at every palette yields equality at the sufficient palette, which gives an isomorphism of the ancestor orders."))),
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
    private static Formula Graphs(Formula body) =>
        All("V", V("Type"), All("W", V("Type"),
            Seq(OpenBracket, Call("Fintype", V("V")), CloseBracket, Sp,
                OpenBracket, Call("Fintype", V("W")), CloseBracket, Sp,
                All("G", Call("SimpleGraph", V("V")), All("H", Call("SimpleGraph", V("W")), body)))));
    private static Formula Trees(Formula body) =>
        Implies(Call("IsTree", V("G")), Implies(Call("IsTree", V("H")), body));

    private static Formula rootedCompletenessAtAlphabetFormula() =>
        Graphs(Trees(All("r", V("V"), All("s", V("W"),
            Implies(Call("Proportional", Call("coloringPolynomial", Call("Ancestor", V("G"), V("r"))),
                Call("coloringPolynomial", Call("Ancestor", V("H"), V("s"))),
                Call("alphabetBound", Call("max", Call("card", V("V")), Call("card", V("W"))))),
                Call("Nonempty", Call("RelIso", Call("Ancestor", V("G"), V("r")),
                    Call("Ancestor", V("H"), V("s")))))))));

    private static Formula rootedCompletenessFormula() =>
        Graphs(Trees(All("r", V("V"), All("s", V("W"),
            Implies(Equal(Call("strictRootedCoefficients", V("G"), V("r")),
                          Call("strictRootedCoefficients", V("H"), V("s"))),
                Call("Nonempty", Call("RelIso", Call("Ancestor", V("G"), V("r")),
                    Call("Ancestor", V("H"), V("s")))))))));
}
