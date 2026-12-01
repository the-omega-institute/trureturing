using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Adinkra;

internal sealed class AdinkraSmithRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Adinkra/AdinkraSmithRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/igaklivanskostiukyuen2022adinkras");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The five-color prism refutes the sufficiency of the integral Smith factors.",
        H("Conjecture 3 on the polynomial Smith form of Adinkras"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("Conjecture 3"), StatementSource.FromAuthor(Disp(Formula1())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Definition 3 supplies the graph domain. The integral factor list is one on the first half and N(N−1) on the second. The polynomial list is one on the first half and 2(N−1)X+(N−1)(N−2) on the second. The source numbers the indeterminate color first. In the displayed indexing that color is last, and N is q+1. Both factor predicates require unit-determinant left and right multipliers and the complete chain of divisibility."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The conjecture is false"), StatementSource.FromAuthor(Disp(Formula2())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the five-color prism of Example 6 and assign the indeterminate to its matching. The integral Smith factors are eight ones and eight twenties. The polynomial determinant has degree eight, and the characteristic-two ranks at zero and one are four and eight. Because twelve exceeds eight, those ranks rule out any polynomial Smith form."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("iga-klivans-kostiuk-yuen-adinkra-smith-conjecture-three"),
                    ResolutionKind.Refuted)))));

    private static Formula Round(Formula value) => Seq(Open, value, Close);
    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(F.Id(name), [.. arguments]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Formula1() =>
        new Formula.Logic(Round(F.Id("claim")), FormulaLogicOperator.Iff, Round(Bind(FormulaQuantifier.ForAll, "W", F.Id("Type"), Seq(OpenBracket, Call("Fintype", F.Id("W")), CloseBracket, Sp, Seq(OpenBracket, Call("DecidableEq", F.Id("W")), CloseBracket, Sp, Bind(FormulaQuantifier.ForAll, "q", Seq(Mathbb, Grp(F.Id("N"))), Bind(FormulaQuantifier.ForAll, "G", Call("SimpleGraph", F.Id("W")), Bind(FormulaQuantifier.ForAll, "s", Call("Function", Call("Fin", Seq(F.Id("q"), Sp, Plus, Sp, D(1))), F.Id("W"), F.Id("W")), Bind(FormulaQuantifier.ForAll, "d", Call("Function", Call("Fin", Seq(F.Id("q"), Sp, Plus, Sp, D(1))), F.Id("W"), Seq(Mathbb, Grp(F.Id("Z")))), Bind(FormulaQuantifier.ForAll, "h", Call("Function", F.Id("W"), Seq(Mathbb, Grp(F.Id("Z")))), Bind(FormulaQuantifier.ForAll, "e", Call("Equiv", F.Id("W"), Call("Fin", Call("card", F.Id("W")))), new Formula.Logic(Round(Call("IsAdinkra", F.Id("G"), F.Id("s"), F.Id("d"), F.Id("h"))), FormulaLogicOperator.Implies, Round(new Formula.Logic(Round(Call("HasSmithFactors", Call("reindex", F.Id("e"), Call("signedLaplacian", F.Id("s"), F.Id("d"))), Call("integerFactors", Call("card", F.Id("W")), Seq(F.Id("q"), Sp, Plus, Sp, D(1))))), FormulaLogicOperator.Implies, Round(Call("HasSmithFactors", Call("reindex", F.Id("e"), Call("polynomialLaplacian", F.Id("s"), F.Id("d"), Call("last", F.Id("q")))), Call("polynomialFactors", Call("card", F.Id("W")), Seq(F.Id("q"), Sp, Plus, Sp, D(1)))))))))))))))))));

    private static Formula Formula2() =>
        new Formula.Not(Round(F.Id("claim")));
}
