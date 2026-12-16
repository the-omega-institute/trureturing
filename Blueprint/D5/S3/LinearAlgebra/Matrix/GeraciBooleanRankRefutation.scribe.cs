using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class GeraciBooleanRankRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/GeraciBooleanRankRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/geraci2026adjoints");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A three-by-four binary matrix and its reduction both have Boolean rank three, "
        + "with one non-simple redundancy in the original matrix.",
        H("Geraci–Kunin–Seceleanu Conjecture 7.3"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("geraci-boolean-rank-claim"),
                DeclarationHandle.Create(Owner + "conjecture73"),
                H("The conjectured rank increment"),
                StatementSource.FromAuthor(F.Disp(Claim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text(
                        "The natural numbers m, n and p are finite dimensions. Boolean rank "
                        + "is the least inner dimension of a binary factorization with an OR "
                        + "of ANDs at each entry. The empty OR is false.")),
                    Paragraph(Text(
                        "A column is redundant when its support is the intersection of a set "
                        + "of other indexed column supports. The empty intersection is the full "
                        + "row set. A redundant column is simple if a witness has size at most one. "
                        + "The count in the equality is taken over the non-simple redundant "
                        + "indices of the original matrix.")),
                    Paragraph(Text(
                        "A reduction first deletes all zero columns, then deletes one currently "
                        + "redundant column at a time and stops when no zero or redundant column "
                        + "remains. The embedding f enumerates the surviving original indices, "
                        + "and project selects those columns in that order."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("geraci-boolean-rank-refutation"),
                DeclarationHandle.Create(Owner + "refutation"),
                H("A non-simple redundancy with zero rank increment"),
                StatementSource.FromAuthor(F.Disp(new Formula.Not(F.Id("conjecture73")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "This refutation concerns the displayed Conjecture 7.3 in arXiv:2603.10837v1. "
                        + "The witness has rows (1,1,0,1), (1,0,1,0) and (0,1,1,0). "
                        + "The fourth column is the intersection of the first two supports "
                        + "and has no empty or singleton witness. It is the only redundant "
                        + "column. Deleting it gives the reduced matrix with rows "
                        + "(1,1,0), (1,0,1) and (0,1,1).")),
                    Paragraph(Text(
                        "The reduced column supports form a three-element antichain. With "
                        + "two generating supports A and B, the available unions are the "
                        + "empty set, A, B and their union, so at most two can be pairwise "
                        + "incomparable. Restricting any factorization of the original matrix "
                        + "gives one of the reduced matrix. Zero padding includes widths below "
                        + "two, and identity factorizations give both upper bounds. The ranks "
                        + "are both three, so the equality would give 3 = 3 + 1."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("geraci-kunin-seceleanu-2026-boolean-rank-c73"),
                    ResolutionKind.Refuted))), []));

    private static Formula Claim()
    {
        var m = F.Id("m");
        var n = F.Id("n");
        var p = F.Id("p");
        var c = F.Id("C");
        var f = F.Id("f");
        var projected = Call("project", c, f);
        var count = Call("card", Call("nonSimpleIndices", c));
        var equality = Equal(Call("booleanRank", c), Add(Call("booleanRank", projected), count));
        return ForAll("m", F.Id("Nat"), ForAll("n", F.Id("Nat"), ForAll("p", F.Id("Nat"),
            ForAll("C", Call("BinaryMatrix", m, n),
                ForAll("f", Call("Embedding", Call("Fin", p), Call("Fin", n)),
                    new Formula.Logic(Call("IsReduction", c, f), FormulaLogicOperator.Implies, equality))))));
    }

    private static Formula ForAll(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
}
