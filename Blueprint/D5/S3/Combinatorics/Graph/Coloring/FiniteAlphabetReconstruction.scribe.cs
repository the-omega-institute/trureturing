using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class FiniteAlphabetReconstructionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/FiniteAlphabetReconstruction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reconstruction from proportional coloring polynomials.",
        H("Finite-alphabet reconstruction"),
        Blocks(
            Describe.Lean(DescribeId.Create("reconstruct"), DeclarationHandle.Create(Prefix + "reconstruct"),
                H("Reconstruction from proportional coloring polynomials"), StatementSource.FromAuthor(Disp(reconstructFormula())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Splitting off two least colors expresses the child product as a product of linear factors. Their constant terms are nonzero at the palettes supplied by the size bounds. Matching the normalized slopes in the fraction field preserves multiplicity. Prefix evaluation and cancellation give proportionality at the smaller palette, where induction applies."))),
                DescribeRole.Theorem))));

    private static Formula V(string name) => FormulaDsl.Id(name);
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);
    private static Formula All(string name, Formula domain, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, domain, body);
    private static Formula Implies(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Arrow(Formula domain, Formula output) =>
        Seq(domain, Sp, To, Sp, output);

    private static Formula reconstructFormula() =>
        All("T", V("Type"), All("S", V("Type"),
            All("E", Call("ColorSystem", V("T")), All("F", Call("ColorSystem", V("S")),
                All("Iso", Arrow(V("T"), Arrow(V("S"), V("Prop"))),
                    Implies(Call("HasLeastColorRecurrence", V("E")),
                    Implies(Call("HasLeastColorRecurrence", V("F")),
                    Implies(All("x", V("T"), All("y", V("S"),
                        Implies(Call("MultisetRel", V("Iso"), Call("children", V("E"), V("x")),
                            Call("children", V("F"), V("y"))), Call("Iso", V("x"), V("y"))))),
                    All("n", Seq(Mathbb, Grp(V("N"))), All("t", V("T"), All("s", V("S"),
                        Implies(new Formula.Relation(Call("size", V("E"), V("t")), FormulaRelationOperator.LessThanOrEqual, V("n")),
                        Implies(new Formula.Relation(Call("size", V("F"), V("s")), FormulaRelationOperator.LessThanOrEqual, V("n")),
                        Implies(Call("Proportional", Call("P", V("E"), V("t")), Call("P", V("F"), V("s")),
                            Call("alphabetBound", V("n"))), Call("Iso", V("t"), V("s"))))))))))))))));
}
