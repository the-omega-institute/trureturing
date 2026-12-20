using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.UnorderedTrees;

internal sealed class SignedTreeRatioRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/UnorderedTrees/SignedTreeRatioRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RecurrenceAlgebraic/cho2021enumeration");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A decrease from 3 to 7/3 refutes global monotonicity of the signed rooted-tree ratios.",
        H("Consecutive ratios of signed rooted-tree counts"), Blocks(
            Entry("orbits", "PaperTrees", "The signed rooted-tree quotient", OrbitQuotient(),
                "The vertex set is Fin n. Every nonroot vertex records the sign of its edge to its "
                + "parent. The root carries a fixed dummy sign. The quotient is by finite chains "
                + "of signed rooted isomorphisms and single-vertex flips. A flip changes all signs "
                + "on edges to the children of the chosen vertex and leaves its incoming edge alone.",
                DescribeRole.Definition),
            Entry("classes", "paperTreesEquivClasses", "Equivalence with the recursive codes",
                All("n", Seq(Call("paperTreesEquivClasses", F.Id("n")), Colon, Sp,
                    Equivalent(Call("PaperTrees", F.Id("n")), Call("Classes", F.Id("n"))))),
                "The encoding records the two child forests as an unordered pair of multisets. "
                + "Child occurrences retain multiplicity. Realization makes a new root and one "
                + "copy of each child occurrence. Every labeled tree can be realized from a "
                + "presentation of height at most n, since the parent path to the root has "
                + "distinct vertices. A signed isomorphism after parent flips restricts to "
                + "matched child subtrees and either preserves or swaps the two sign bins at "
                + "the root. Conversely, matching the bins and their child codes builds such "
                + "an isomorphism and a flip mask. The equivalence preserves the vertex count.",
                DescribeRole.Definition),
            Entry("count", "t", "Counting the orbits", Count(),
                "The count is the cardinality of the source quotient. To compute it, recursively "
                + "list both child forests for each split of the size left after the root, "
                + "filter by vertex count, and count each unordered pair only once.",
                DescribeRole.Definition),
            Entry("ratio", "ratio", "Consecutive ratios", Ratio(),
                "The quotient is taken in the rationals. Index zero gives t₂/t₁. In the "
                + "indexing of Question 4.5, the numerator has index i + 2.",
                DescribeRole.Definition),
            Entry("claim", "claim", "Global weak monotonicity", Claim(),
                "This is the weak reading of the increasing condition for the connected-tree "
                + "sequence in Question 4.5.", DescribeRole.Definition),
            Entry("result", "result", "The tree ratios decrease from index one to index two",
                new Formula.Not(F.Id("claim")),
                "Table 1 gives t₂ = 1, t₃ = 3, and t₄ = 7. The formal proof derives "
                + "the same counts by exhaustive enumeration and the size-preserving equivalence "
                + "with the source quotient. Thus the ratio at index 2 is 7/3, strictly below 3 "
                + "at index 1. The same decrease also rules out global strict increase.",
                DescribeRole.Theorem),
            Paragraph(Text("The forest-ratio monotonicity clause, the upper bound of 4 for "
                + "either sequence, and eventual monotonicity are separate statements.")))));

    private static DocumentBlock Entry(
        string id, string declaration, string title, Formula formula, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("signed-tree-ratio-" + id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.FromAuthor(Disp(formula)),
            declaration == "claim" ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);

    private static Formula OrbitQuotient()
    {
        var n = F.Id("n");
        return All("n", Equal(Call("PaperTrees", n),
            Call("Quotient", Call("EdgeSigned", Call("Fin", n)), Call("ReflTransGen", F.Id("Move")))));
    }

    private static Formula Count()
    {
        var n = F.Id("n");
        return All("n", Equal(Call("t", n), Call("NatCard", Call("PaperTrees", n))));
    }

    private static Formula Ratio()
    {
        var i = F.Id("i");
        return All("i", Equal(Call("ratio", i),
            new Formula.Fraction(Call("t", Seq(i, Plus, D(2))), Call("t", Seq(i, Plus, D(1))))));
    }

    private static Formula Claim()
    {
        var i = F.Id("i");
        var j = F.Id("j");
        var comparisons = new Formula.Logic(Le(i, j), FormulaLogicOperator.Implies,
            Le(Call("ratio", i), Call("ratio", j)));
        return new Formula.Logic(F.Id("claim"), FormulaLogicOperator.Iff,
            All("i", All("j", comparisons)));
    }

    private static Formula All(string name, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name),
            Seq(Mathbb, Grp(F.Id("N"))), body);

    private static Formula Equivalent(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
