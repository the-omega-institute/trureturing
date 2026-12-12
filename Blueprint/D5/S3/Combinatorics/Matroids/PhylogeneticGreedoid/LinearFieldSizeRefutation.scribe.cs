using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid;

internal sealed class LinearFieldSizeRefutationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/grinbergliber2026phylogenetic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module,
            "A concave score on 45 leaves has no prefix-minor representation over the field of order 47.",
            "external-open-problem-resolution"),
        H("A counterexample to the linear phylogenetic field-size bound"),
        Blocks(
            Node("claim", "The linear field-size suggestion",
                "For every field F, totally ordered abelian group of edge scores, and finite rooted tree with selected leaf set X and discretely concave edge functions, suppose the cardinality of F is at least the number of selected leaves. Then there is one square matrix over F indexed by X such that for every subset S of X the determinant on its columns and the first |S| rows is nonzero exactly when S maximizes the original edge-score sum among all subsets of size |S|. This is the suggestion immediately preceding Question 6.2.",
                DescribeRole.Definition),
            Node("tree_size", "The 45 selected leaves",
                "The root has three children, each having fifteen selected leaves. The edges from the root have integer score min(k, 14) minus k at count k, and the terminal edges have score zero.",
                DescribeRole.Theorem),
            Node("tree_concave", "Concavity of the edge functions",
                "The successive losses on each edge out of the root are zero through the fourteenth increment and one at the fifteenth. The losses on terminal edges are zero.",
                DescribeRole.Theorem),
            Node("maximizes_score_iff", "The maximizing 39-subsets",
                "The score is minus the number of groups selected in full. Thirteen leaves from each group give score zero. A set of size 39 therefore maximizes exactly when it takes at most fourteen leaves from each group.",
                DescribeRole.Theorem),
            Node("rootMinor_ne_zero_iff_linearIndepOn", "The first 39 rows",
                "Identify the pair consisting of a group and a leaf with the corresponding depth-first column. For any 39-column subset, its prefix minor is nonzero exactly when the corresponding columns of the first 39 rows are linearly independent.",
                DescribeRole.Theorem),
            Node("no_rank39_score_representation", "The rank-39 obstruction for the tree",
                "A prefix-minor representation of the size-39 maximizers would realize the capped selections as bases of a 39-row matrix over the field of order 47. The three-block obstruction rules out that matrix.",
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("phylogenetic-linear-field-size-refutation"),
                DeclarationHandle.Create(Module + ".result"), H("The linear bound fails"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The field of integers modulo 47 has 47 elements, which is at least 45. Specializing the proposed bound to this field and the concave tree would give one matrix for all cardinalities. Its first 39 rows would give the forbidden size-39 representation."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("grinberg-liber-2026-phylogenetic-linear-field-size-refutation"),
                    ResolutionKind.Refuted)))));

    private static DocumentBlock Node(string name, string title, string text, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("phylogenetic-linear-field-size-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(text))), role);
}
