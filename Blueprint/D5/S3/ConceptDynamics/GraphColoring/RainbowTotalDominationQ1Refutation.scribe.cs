using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.GraphColoring;

internal sealed class RainbowTotalDominationQ1RefutationDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/ConceptDynamics/GraphColoring/RainbowTotalDominationQ1Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/erves2026rainbow");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite simple graph with five colors refutes Question 1 on rainbow total domination.",
        H("Rainbow total domination and twice the domination number"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rainbow-total-domination-question-one"),
                DeclarationHandle.Create(Module + "claim"),
                H("Section 4, Question 1"),
                StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "“Is it true that for every graph G and every integer k ≥ 5 "
                            + "we have γₖᵣₜ(G) ≥ 2γ(G)?” Here G is a finite simple graph. "
                            + "The formula uses the natural number k.toNat for the number of colors, "
                            + "which agrees with k when k ≥ 5.")),
                    Paragraph(Text(
                        "The domination number is the least size of a vertex set that has "
                            + "a neighbor at every vertex outside it. The weight of a labeling "
                            + "is the sum of its label sizes. An empty label must see every color "
                            + "on a neighbor, and a singleton label must see its color on a neighbor. "
                            + "Labels of size at least two impose no further constraint. When k ≥ 5, "
                            + "assigning both colors 0 and 1 to every vertex gives a feasible labeling. "
                            + "The set of feasible weights is therefore a nonempty set of natural "
                            + "numbers, so its infimum is attained and equals the minimum."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("rainbow-total-domination-question-one-refuted"),
                DeclarationHandle.Create(Module + "result"),
                H("Question 1 is false"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take an adjacent pair for each binary word p of length zero through "
                            + "four and a leaf vertex for each binary word x of length five. "
                            + "The leaf x is adjacent to endpoint b of pair p precisely when pb "
                            + "is a prefix of x. These and the pair edges give the full graph.")),
                    Paragraph(Text(
                        "Give both endpoints of each pair the singleton color indexed by "
                            + "the length of its prefix and give each leaf the empty label. "
                            + "Each leaf sees one endpoint at each of the five depths, and each "
                            + "singleton sees its color at its partner. The 31 pairs give total "
                            + "weight 62.")),
                    Paragraph(Text(
                        "If a dominating set selects a positive number t of leaves, each pair "
                            + "with neither endpoint selected needs a selected leaf in each child subtree. "
                            + "The trie of the selected leaves has at most t minus one such "
                            + "branch nodes, so the set has at least 32 vertices. If it selects "
                            + "no leaves and has size at most 31, it must select one endpoint per "
                            + "pair. Following the unselected endpoint at each depth yields an "
                            + "undominated leaf.")),
                    Paragraph(Text(
                        "Thus the five-color minimum is at most 62, while twice the domination "
                            + "number is at least 64."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("erves-2026-rainbow-total-domination-q1"),
                    ResolutionKind.Refuted)))));

    private static Formula ClaimFormula()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var k = F.Id("k");
        var bound = new Formula.Relation(
            Seq(D(2), Sp, Cdot, Sp, Call("dominationNumber", g)),
            FormulaRelationOperator.LessThanOrEqual,
            Call("rainbowTotalNumber", g, Call("toNat", k)));
        return Disp(Seq(
            F.Id("claim"), Sp, Iff, Sp, Open,
            Forall, Sp, v, Colon, Sp, F.Id("Type"), Comma, Sp,
            OpenBracket, Call("Fintype", v), CloseBracket, Comma, Sp,
            g, Colon, Sp, Call("SimpleGraph", v), Comma, Sp,
            k, Colon, Sp, Mathbb, Grp(F.Id("Z")), Comma, Sp,
            new Formula.Relation(D(5), FormulaRelationOperator.LessThanOrEqual, k), Sp,
            Rightarrow, Sp, bound, Close));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
