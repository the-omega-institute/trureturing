using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.WeightedLGV;

internal sealed class FiniteDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/WeightedLGV/Finite.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Combinatorics/alexandersson2026leanlgv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite determinant expansion and cancellation helpers directly consume the pinned Mathlib determinant, product-sum, sigma-sum, subtype-sum and involution APIs. These helpers support the concrete construction; they supply no independent novelty claim.",
        H("Signed Weighted LGV: Finite"),
        Blocks(
            Node("weighted-lgv-finite-sum-eq-zero-of-sign-reversing-involution", "sum eq zero of sign reversing involution", "sum_eq_zero_of_sign_reversing_involution", "Abstract sign-reversing cancellation lemma. This is the algebraic heart of the first-intersection involution: if the bad objects are paired by a fixed-point-free involution and paired weights add to zero, then their total contribution is zero.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-finitepathnetwork", "FinitePathNetwork", "FinitePathNetwork", "A finite weighted path network between a common finite source/sink index type. Path s t is the finite type of directed paths from source s to sink t. The path matrix has (s,t) entry equal to the sum of weights of all such paths, following the conventional source-row, sink-column orientation.", DescribeRole.Definition),
            Node("weighted-lgv-finite-pathfamily", "PathFamily", "PathFamily", "A path family realizing the sink permutation \u03c3.", DescribeRole.Definition),
            Node("weighted-lgv-finite-instfintypepathfamily", "instFintypePathFamily", "instFintypePathFamily", "Source-equivalent instance instFintypePathFamily, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Definition),
            Node("weighted-lgv-finite-signedpathfamily", "SignedPathFamily", "SignedPathFamily", "A path family together with the permutation it realizes.", DescribeRole.Definition),
            Node("weighted-lgv-finite-instfintypesignedpathfamily", "instFintypeSignedPathFamily", "instFintypeSignedPathFamily", "Source-equivalent instance instFintypeSignedPathFamily, consumed by the concrete signed ranked-quiver LGV proof.", DescribeRole.Definition),
            Node("weighted-lgv-finite-matrix", "matrix", "matrix", "The path matrix of a finite weighted path network.", DescribeRole.Definition),
            Node("weighted-lgv-finite-familyweight", "familyWeight", "familyWeight", "Multiplicative weight of a path family.", DescribeRole.Definition),
            Node("weighted-lgv-finite-signedfamilyweight", "signedFamilyWeight", "signedFamilyWeight", "Signed multiplicative weight of a path family carrying its permutation.", DescribeRole.Definition),
            Node("weighted-lgv-finite-signedfamilyweight-eq-neg-of-sign-eq-neg", "signedFamilyWeight eq neg of sign eq neg", "signedFamilyWeight_eq_neg_of_sign_eq_neg", "If a transformation preserves the unsigned family product and negates the permutation sign, then it negates the signed LGV family weight.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-signedfamilyweight-eq-neg-of-right-swap", "signedFamilyWeight eq neg of right swap", "signedFamilyWeight_eq_neg_of_right_swap", "Signed-weight negation when the swapped family has permutation obtained by a right transposition and the unsigned product is unchanged. This is the form used by the usual first-intersection tail swap: the sources are fixed and the two realized sinks are exchanged.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-signedfamilyweight-add-eq-zero-of-swap-eq-neg", "signedFamilyWeight add eq zero of swap eq neg", "signedFamilyWeight_add_eq_zero_of_swap_eq_neg", "Convenience form of the sign-reversing cancellation obligation. Concrete first-intersection tail-swap proofs usually show that the swapped signed family weight is the negative of the original one. This lemma turns that statement into the w + w' = 0 field expected by the bundled LGV cancellation certificate.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-prod-matrix-apply-eq-sum-familyweight", "prod matrix apply eq sum familyWeight", "prod_matrix_apply_eq_sum_familyWeight", "For a fixed permutation, the product of the corresponding path-matrix entries expands as the sum of weights of all path families realizing that permutation.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-det-matrix-eq-sum-pathfamilies", "det matrix eq sum pathFamilies", "det_matrix_eq_sum_pathFamilies", "The determinant of the path matrix as a signed sum over permutations and path families.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-det-matrix-eq-sum-signedpathfamilies", "det matrix eq sum signedPathFamilies", "det_matrix_eq_sum_signedPathFamilies", "The determinant of the path matrix as a single signed sum over all path families with their realized permutation.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-det-matrix-eq-sum-goodfamilies-of-bad-involution", "det matrix eq sum goodFamilies of bad involution", "det_matrix_eq_sum_goodFamilies_of_bad_involution", "LGV cancellation form. If the complement of Good has a sign-reversing involution, then the determinant is the signed sum over the good path families only. In the classical theorem, Good will be the vertex-disjoint path families, and the involution is the first-intersection tail swap.", DescribeRole.Theorem),
            Node("weighted-lgv-finite-pairwisedisjoint", "PairwiseDisjoint", "PairwiseDisjoint", "Pairwise disjointness for a path family realizing a fixed permutation.", DescribeRole.Definition),
            Node("weighted-lgv-finite-signedpairwisedisjoint", "SignedPairwiseDisjoint", "SignedPairwiseDisjoint", "Pairwise disjointness for a signed path family.", DescribeRole.Definition)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
