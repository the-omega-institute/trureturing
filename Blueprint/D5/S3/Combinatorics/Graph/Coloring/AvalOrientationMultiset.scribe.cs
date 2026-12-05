using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class AvalOrientationMultisetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/AvalOrientationMultiset.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The orientation multiset determines a finite tree.",
        H("Aval–Djenabou–McNamara Question 5.5"),
        Blocks(
            Describe.Lean(DescribeId.Create("papermultiset-eq-iff"), DeclarationHandle.Create(Prefix + "paperMultiset_eq_iff"),
                H("Full coefficients and finite palettes give the same multiset comparison"), StatementSource.FromAuthor(Disp(paperMultiseteqiffFormula())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphInvariants/avaldjenaboumcnamara2023quasisymmetric")),
                Blocks(Paragraph(Text("Any coloring contributing to a fixed monomial uses only colors in that monomial. Padding a finite profile gives the same fiber count and every finitely supported profile is padded from some initial palette. Both directions preserve multiplicity."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The orientation multiset determines a finite tree"), StatementSource.FromAuthor(Disp(resultFormula())),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/GraphInvariants/avaldjenaboumcnamara2023quasisymmetric")),
                Blocks(Paragraph(Text("Choose a root and orient the first tree away from it. Multiset equality supplies a matching orientation of the second tree. The highest ascent coefficient detects its unique source and gives equality of strict rooted coefficient tables. The resulting isomorphism of ancestor orders preserves covers and hence the original edges."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("aval-djenabou-mcnamara-2023-orientation-multiset"),
                    ResolutionKind.Proved)))));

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
    private static Formula Iff(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Graphs(Formula body) =>
        All("V", V("Type"), All("W", V("Type"),
            Seq(OpenBracket, Call("Fintype", V("V")), CloseBracket, Sp,
                OpenBracket, Call("Fintype", V("W")), CloseBracket, Sp,
                All("G", Call("SimpleGraph", V("V")), All("H", Call("SimpleGraph", V("W")), body)))));
    private static Formula Trees(Formula body) =>
        Implies(Call("IsTree", V("G")), Implies(Call("IsTree", V("H")), body));

    private static Formula paperMultiseteqiffFormula() =>
        Graphs(Iff(
            Equal(Call("paperMultiset", V("G")), Call("paperMultiset", V("H"))),
            Equal(Call("orientationMultiset", V("G")), Call("orientationMultiset", V("H")))));

    private static Formula resultFormula() =>
        Graphs(Trees(
            Implies(Equal(Call("paperMultiset", V("G")), Call("paperMultiset", V("H"))),
                Call("Nonempty", Call("GraphIso", V("G"), V("H"))))));
}
