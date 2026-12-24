using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permanental;

internal sealed class PanSkanderaWangThreeBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permanental/PanSkanderaWangThreeBlocks";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/pan2026permanentalbruhat");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The three closed intervals at two shared cuts dominate the three residue classes in a unit interval order.",
        H("Pan–Skandera–Wang’s three-block inequality"),
        Blocks(
            Paragraph(Text(
                "Number the elements of a unit interval order in the source’s canonical labeling. "
                + "In row i, the antiadjacency matrix A equals one through column bᵢ and zero afterwards. "
                + "The endpoints bᵢ are nondecreasing and satisfy i ≤ bᵢ ≤ n. Write p(S) for the real "
                + "permanent of A on the principal index set S. The empty principal permanent is one.")),
            Describe.Lean(
                DescribeId.Create("principal-permanent-row-factor-product"),
                DeclarationHandle.Create(Module + ".principalPermanent_eq_rowFactor_prod"),
                H("Factors of any principal permanent"),
                StatementSource.FromAuthor(F.Disp(RowFactorization())),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For every principal index set S, c(i,S) counts the columns j in S with i ≤ j ≤ bᵢ. "
                    + "In row order, every column chosen by an earlier row is present in the current row’s "
                    + "allowed prefix. Subtracting the number of earlier rows gives exactly c(i,S) choices "
                    + "independent of the earlier selections. The factors are natural counts cast to the reals."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("three-block-permanent-inequality"),
                DeclarationHandle.Create(Module + ".conjecture_10_1"),
                H("Conjecture 10.1"),
                StatementSource.FromAuthor(F.Disp(ThreeBlockInequality())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every pair 1 ≤ h₁ < h₂ ≤ n, let Rᵣ consist of the one-based indices "
                        + "congruent to r modulo three. Write I(a,b) for the closed interval [a,b] "
                        + "inside [1,n]. Thus h₁ belongs to the first and second intervals, and h₂ "
                        + "belongs to the second and third. Lean tests membership using i.val + 1.")),
                    Paragraph(Text(
                        "First use the disjoint blocks [1,h₁], [h₁+1,h₂], and [h₂+1,n]. A residue factor "
                        + "reaches w+1 if row i reaches column i+3w. If j is the last such row, its prefix "
                        + "and monotonicity give 2w further rows that reach distance w. Each cut can eliminate "
                        + "at most w rows from the distance-w count. With no qualifying residue row the count "
                        + "comparison is immediate. Sorting the two lists of factors turns the threshold "
                        + "comparisons into the product comparison.")),
                    Paragraph(Text(
                        "Extend each allowed permutation of the second or third block by fixing the added "
                        + "left endpoint. Its diagonal entry is one. This also works at h₂ = n, where the "
                        + "last disjoint block is empty. At n = 2 the zero residue class is empty."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("psw-three-block-permanental-inequality"),
                    ResolutionKind.Proved))),
        []));

    private static Formula RowFactorization()
    {
        var i = F.Id("i");
        var s = F.Id("S");
        var product = new Formula.Subscript(F.Prod,
            new Formula.Relation(i, FormulaRelationOperator.MemberOf, s));
        return new Formula.Relation(Call("p", s), FormulaRelationOperator.Equal,
            F.Seq(product, F.Sp, Call("c", i, s)));
    }

    private static Formula ThreeBlockInequality()
    {
        var h1 = new Formula.Subscript(F.Id("h"), F.D(1));
        var h2 = new Formula.Subscript(F.Id("h"), F.D(2));
        var left = TripleProduct(
            Call("p", new Formula.Subscript(F.Id("R"), F.D(0))),
            Call("p", new Formula.Subscript(F.Id("R"), F.D(1))),
            Call("p", new Formula.Subscript(F.Id("R"), F.D(2))));
        var right = TripleProduct(
            Call("p", Call("I", F.D(1), h1)),
            Call("p", Call("I", h1, h2)),
            Call("p", Call("I", h2, F.Id("n"))));
        return new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    }

    private static Formula TripleProduct(Formula first, Formula second, Formula third) =>
        F.Seq(first, F.Sp, F.Cdot, F.Sp, second, F.Sp, F.Cdot, F.Sp, third);

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
