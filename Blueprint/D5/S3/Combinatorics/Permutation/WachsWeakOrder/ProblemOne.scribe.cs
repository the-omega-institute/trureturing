using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsProblemOneDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Brenti and Sentinelli Problem 1", H("Brenti and Sentinelli Problem 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-problemone-iswachs-iff-paper"),
                DeclarationHandle.Create(Root + "isWachs_iff_paper"), H("The one-based Wachs predicate"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Conjugation by the shift from zero-based positions to one-based labels identifies the two paired-value maps and preserves inverse-position distances."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-problemone-leftweakle-iff-paper"),
                DeclarationHandle.Create(Root + "leftWeakLE_iff_paper"), H("The one-based left weak comparison"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The same shift preserves inversion count and composition. The resulting relation on the one-based permutations uses the type-A Coxeter length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-problemone-problem-one"),
                DeclarationHandle.Create(Root + "problem_one"), H("Odd Wachs permutations form a lattice"),
                StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The order isomorphism transfers the join and meet to the one-based Wachs permutations in every odd degree. Each bound is taken within that set. Degree one gives the singleton lattice."))), DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("brenti-sentinelli-wachs-left-weak-lattice"), ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var m = F.Id("m");
        var u = F.Id("u");
        var v = F.Id("v");
        var j = F.Id("j");
        var k = F.Id("k");
        var size = Seq(D(2), Sp, Times, Sp, m, Sp, Plus, Sp, D(1));
        var wachs = Call("Wachs", size);
        var pair = Seq(OpenBrace, u, Comma, Sp, v, CloseBrace);
        return Bind(FormulaQuantifier.ForAll, "m", Seq(Mathbb, Grp(F.Id("N"))),
            Bind(FormulaQuantifier.ForAll, "u", wachs,
                Bind(FormulaQuantifier.ForAll, "v", wachs,
                    new Formula.Logic(
                        Seq(Open, Bind(FormulaQuantifier.Exists, "j", wachs, Call("IsLUB", pair, j)), Close),
                        FormulaLogicOperator.And,
                        Seq(Open, Bind(FormulaQuantifier.Exists, "k", wachs, Call("IsGLB", pair, k)), Close)))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
}
