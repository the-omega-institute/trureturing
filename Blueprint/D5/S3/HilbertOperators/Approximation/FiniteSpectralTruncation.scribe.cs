using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HilbertOperators.Approximation;

internal sealed class FiniteSpectralTruncationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HilbertOperators/Approximation/FiniteSpectralTruncation";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/prochnostrzelecki2021approximation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One spectral prefix over RCLike gives an attained rank approximation and the dyadic blocks used in the real Schatten cover.",
        H("Finite spectral truncation and singular-value windows"), Blocks(
            Describe.Lean(DescribeId.Create("finitespectraltruncation-truncate"),
                DeclarationHandle.Create(Module + ".truncate"),
                H("Truncation on a spectral prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Compose T with orthogonal projection onto the first k eigenvectors of the Gram operator T* T. The list is ordered by singular value with its zero extension."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-finrank-truncate-le"),
                DeclarationHandle.Create(Module + ".finrank_truncate_le"),
                H("Rank of the truncation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The truncation has range dimension at most k because it factors through the Gram eigenvector prefix."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-singularvalue-le-rankerror"),
                DeclarationHandle.Create(Module + ".singularValue_le_rankError"),
                H("Lower bound for arbitrary rank competitors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The images of the first k+1 Gram eigenvectors under a rank-at-most-k map R are linearly dependent. Their nonzero combination in its kernel gives an operator-norm error at least the zero-based singular value s_k(T). The result covers real and complex finite-dimensional inner product spaces."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-norm-sub-truncate"),
                DeclarationHandle.Create(Module + ".norm_sub_truncate"),
                H("The truncation attains the error"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Parseval on the orthogonal complement of the prefix bounds the error by s_k(T). The arbitrary-competitor estimate gives the reverse inequality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-truncate-zero"),
                DeclarationHandle.Create(Module + ".truncate_zero"),
                H("Empty prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The projection onto the empty spectral prefix vanishes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-singularvalue-sub-le"),
                DeclarationHandle.Create(Module + ".singularValue_sub_le"),
                H("Singular values of a difference"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The difference of two prefix truncations has rank at most the sum of the two prefix lengths. Comparing its error gives s_(k+l)(A−B) ≤ s_k(A)+s_l(B)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-blockstart-succ"),
                DeclarationHandle.Create(Module + ".blockStart_succ"),
                H("Successive dyadic offsets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each next offset advances by the length of the current dyadic block."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-dyadicblock-rank-norm"),
                DeclarationHandle.Create(Module + ".dyadicBlock_rank_norm"),
                H("Dyadic rank and norm"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Block ℓ retains the interval from 2^ℓ−1 through 2^(ℓ+1)−2, including zero-extended terms. Its rank is at most 2^ℓ and its operator norm is at most the first singular value in the interval."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-norm-sub-sum-dyadicblock"),
                DeclarationHandle.Create(Module + ".norm_sub_sum_dyadicBlock"),
                H("Tail error"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The error left by the first L blocks is exactly the first omitted singular value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("finitespectraltruncation-matrix-singularvalue-pair-sub-le"),
                DeclarationHandle.Create(Module + ".matrix_singularValue_pair_sub_le"),
                H("Two consecutive indices for a real rectangular matrix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every j≥0 the terms of A−B at 2j+1 and 2j are ordered and both are bounded by s_j(A)+s_j(B). This is the pairing used to control the recentered cover."))),
                DescribeRole.Theorem))));
}
