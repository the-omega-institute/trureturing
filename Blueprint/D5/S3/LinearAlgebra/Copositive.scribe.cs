using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class CopositiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/Copositive";
    private const string Digest = "Copositive and SPN cones, zero supports, and positive semidefinite principal blocks.";
    private static readonly LibraryNoteRef ShakedMonderer =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/shakedmonderer2016spngraphs");
    private static readonly LibraryNoteRef ShakedMondererSurvey =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/shakedmonderer2025cpandspngraphs");

    private static DocumentBlock Node(string declaration, string heading, DescribeRole role, string prose,
        AssessedProvenance? provenance = null) =>
        Describe.Lean(
            DescribeId.Create((role == DescribeRole.Definition ? "definition-" : "theorem-")
                + declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration),
            H(heading),
            StatementSource.WithoutFormula(),
            provenance ?? AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Copositive and SPN matrices"),
        Blocks(
            Paragraph(Text("The matrices are real with finite index types. Write q_A(z) for zᵀAz. "
                + "The empty index type and singular positive semidefinite blocks are allowed.")),
            Node("COP", "Copositivity", DescribeRole.Definition,
                "A matrix A is copositive when it is symmetric and q_A(x) ≥ 0 for every entrywise nonnegative real "
                    + "vector x. See the 2016 introduction, p. 1.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("SPN", "Positive semidefinite plus nonnegative", DescribeRole.Definition,
                "A matrix A is SPN when A = P + N for a positive semidefinite P and a symmetric entrywise nonnegative "
                    + "N. The supports of both summands are unrestricted. See the 2016 introduction, p. 1.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("quad_nonneg", "Quadratic testing on the orthant", DescribeRole.Theorem,
                "For copositive A and any entrywise nonnegative x, the value q_A(x) is nonnegative by the defining condition in the 2016 introduction.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("spn_of_posSemidef_le", "Positive semidefinite minorant", DescribeRole.Theorem,
                "If A is symmetric and a positive semidefinite matrix P lies entrywise below A, then A is SPN with "
                    + "residual A − P. This is the minorant criterion used in the proof of Lemma 4.2.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("spn_of_posSemidef", "Positive semidefinite matrices are SPN", DescribeRole.Theorem,
                "Every positive semidefinite real matrix is SPN, using the zero residual in the cone sum of §2.1.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("cop", "SPN implies copositivity", DescribeRole.Theorem,
                "An SPN matrix is symmetric, and both terms of its decomposition have nonnegative quadratic value on "
                    + "the nonnegative orthant. See the 2016 introduction, p. 1.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Paragraph(Text("Both predicates imply symmetry and are preserved by addition. Copositivity is preserved by scaling by a nonnegative real. "
                + "If B satisfies either predicate and A is symmetric and entrywise at least B, then A satisfies that predicate. Copositivity restricts along "
                + "an injective principal index map by zero extension of the test vector. SPN restricts along "
                + "any principal index map by restricting the two summands.")),
            Node("isClosed_COP", "Closedness of the copositive cone", DescribeRole.Theorem,
                "The copositive matrices are closed in the finite entry topology. Symmetry and each fixed nonnegative "
                    + "vector's quadratic inequality are closed conditions. Closedness is stated in the 2016 introduction, p. 2.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("isClosed_SPN", "Closedness of the SPN cone", DescribeRole.Theorem,
                "The SPN matrices are closed in the finite entry topology. Along a convergent sequence of SPN "
                    + "matrices, each PSD summand has nonnegative diagonal bounded above by the corresponding SPN matrix's "
                    + "diagonal. Testing it on sums and differences of two coordinate vectors bounds every entry. A "
                    + "convergent subsequence of the PSD summands gives a PSD minorant of the limit. "
                    + "Closedness is stated in the 2016 introduction, p. 2.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("diag_nonneg", "Copositive diagonal", DescribeRole.Theorem,
                "Every diagonal entry of a copositive matrix is nonnegative by testing the defining inequality from the 2016 introduction on a coordinate vector.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("row_nonneg_of_diag_eq_zero", "Row at a zero diagonal", DescribeRole.Theorem,
                "If the diagonal entry of a copositive matrix is zero at i, every entry of row i is nonnegative. "
                    + "Lemma 2.6(a) gives the off-diagonal entries, and the diagonal is zero by hypothesis.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("positiveSupport", "Positive support", DescribeRole.Definition,
                "The positive support of any real vector z is the finite set of indices i with zᵢ > 0."),
            Node("mem_positiveSupport", "Membership in the positive support", DescribeRole.Theorem,
                "An index belongs to positiveSupport z exactly when the corresponding component of z is strictly positive."),
            Node("zeroGradient", "Zero-gradient indices", DescribeRole.Definition,
                "For any real matrix A and vector z, zeroGradient is the finite set of indices i with (Az)ᵢ = 0."),
            Node("mem_zeroGradient", "Membership in the zero-gradient set", DescribeRole.Theorem,
                "An index belongs to zeroGradient A z exactly when the corresponding component of Az vanishes."),
            Node("mulVec_nonneg_of_zero", "Gradient at a copositive zero", DescribeRole.Theorem,
                "If A is copositive, z is entrywise nonnegative, and q_A(z) = 0, then (Az)ᵢ ≥ 0 at every index i. A "
                    + "positive coordinate perturbation proves Lemma 2.10(b). The Lean premise also permits z = 0.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("mulVec_eq_zero_of_pos", "Gradient vanishes on the positive support", DescribeRole.Theorem,
                "For such A and z, at every index with zᵢ > 0 one has (Az)ᵢ = 0, since every term of the zero "
                    + "quadratic sum is nonnegative. This is Lemma 2.10(c), with the zero vector also permitted.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("posSemidef_submatrix_of_support", "Positive semidefinite support blocks", DescribeRole.Theorem,
                "Let A be copositive and z ≥ 0 with q_A(z) = 0. For any embedding e of a finite index type whose "
                    + "image lies in the positive support of z, the principal pullback along e is positive semidefinite. A "
                    + "real test vector extended by zero can be translated along z into the orthant without changing its "
                    + "quadratic value. Lemma 2.10(a) gives PSD on the full support. The Lean form permits a principal pullback along any such embedding.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("posSemidef_submatrix_of_support_insert", "Adjoining one zero-gradient coordinate", DescribeRole.Theorem,
                "Let A be copositive, z ≥ 0 with q_A(z) = 0, and (Az)ᵣ = 0 at a specified index r. The principal "
                    + "pullback along any finite embedding whose image lies in the positive support together with r is "
                    + "positive semidefinite. Sign reversal makes the extra coordinate of each test vector nonnegative "
                    + "before translation along z.",
                AssessedProvenance.FromRepo(ShakedMonderer)),
            Node("spn_of_psd_delete", "Positive semidefinite block after deleting one index", DescribeRole.Theorem,
                "If A is copositive and deleting an index r leaves a positive semidefinite principal block Q, then A "
                    + "is SPN. Regularize Q by εI. A global quadratic minimum on the orthant exists by restricting to a "
                    + "compact ball, and single-coordinate variations give a nonnegative residual against a PSD minorant of "
                    + "the regularized matrix. Closedness removes ε. The criterion is Lemma 3.1.",
                AssessedProvenance.FromLiterature(ShakedMonderer)),
            Node("spn_of_large_zero_support", "SPN from a zero of large support", DescribeRole.Theorem,
                "Let A be copositive on n indices and z ≥ 0 with q_A(z) = 0. If the positive support has cardinality "
                    + "at least n − 1, then A is SPN. The support block is positive semidefinite and omits at most one "
                    + "index. See the 2025 survey, p. 7, under Zeros and minimal zeros. The Lean theorem includes "
                    + "the zero vector and the empty index type, with natural-number subtraction in the cardinality bound.",
                AssessedProvenance.FromLiterature(ShakedMondererSurvey)),
            Node("spn_of_large_zero_support_and_gradient", "SPN from support and gradient cardinalities", DescribeRole.Theorem,
                "Let A be copositive on n indices and z ≥ 0 with q_A(z) = 0. If the positive support has cardinality "
                    + "at least n − 2 and the zero-gradient set has cardinality at least n − 1, then A is SPN. If the "
                    + "support bound alone falls short of n − 1, adjoin one zero-gradient index outside the support. The "
                    + "enlarged PSD block omits at most one index. This is Lemma 3.2 with the zero vector and the "
                    + "empty index type also included. Both cardinality bounds use natural-number subtraction.",
                AssessedProvenance.FromLiterature(ShakedMonderer)))));
}
