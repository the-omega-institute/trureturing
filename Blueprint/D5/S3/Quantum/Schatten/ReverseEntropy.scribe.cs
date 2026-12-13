using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten;

internal sealed class ReverseEntropyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/ReverseEntropy";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Analysis/hinrichsprochnovybiral2016entropy");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The real S_q unit ball admits a finite cover at the dyadic entropy index with a radius uniform in matrix size.",
        H("Finite reverse covers of real Schatten balls"), Blocks(
            Describe.Lean(DescribeId.Create("reverseentropy-powersum"),
                DeclarationHandle.Create(Module + ".powerSum"),
                H("Unnormalized power sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Sum the q-th powers of all N singular values of a real N by N matrix, including zeros."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reverseentropy-finitegauge"),
                DeclarationHandle.Create(Module + ".finiteGauge"),
                H("Finite-exponent Schatten gauge"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Raise the power sum to the reciprocal exponent."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reverseentropy-singularvalue-nonneg"),
                DeclarationHandle.Create(Module + ".singularValue_nonneg"),
                H("Nonnegative singular values"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The real Euclidean matrix map uses Mathlib's nonnegative spectral sequence."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-powersum-nonneg"),
                DeclarationHandle.Create(Module + ".powerSum_nonneg"),
                H("Nonnegative power sum"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each summand is a real power of a nonnegative singular value."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-singularvalue-zero-index"),
                DeclarationHandle.Create(Module + ".singularValue_zero_index"),
                H("First singular value"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The empty truncation shows that the first singular value is the Euclidean operator norm."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-finitegauge-le-one-iff"),
                DeclarationHandle.Create(Module + ".finiteGauge_le_one_iff"),
                H("The unit ball in power-sum coordinates"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a positive exponent, the reciprocal power strictly preserves order on nonnegative reals."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-hascover"),
                DeclarationHandle.Create(Module + ".HasCover"),
                H("Closed balls with finitely many real centers"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every point of the source ball has target-gauge error at most the specified radius from a center. The centers belong to the source ball and their number is bounded by the budget."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("reverseentropy-exists-reverse-entropy-cover-finite"),
                DeclarationHandle.Create(Module + ".exists_reverse_entropy_cover_finite"),
                H("Finite target with greater exponent"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For 0<q≤1 and q<p<∞, the radius is 4^(1/p) 6^(1−q/p) (4H)^(1/q−1/p) min(1,N/m)^(1/q−1/p), where H=4(3+ceil(1+1/q)). Real rank factorizations and the frozen internal norm-ball net supply the block covers. The proof recenters at points inside the source ball and uses paired singular values to bound the q-power sum of differences by 4. The selected dyadic scale fits the budget 2^(m−1)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-exists-reverse-entropy-cover-equal"),
                DeclarationHandle.Create(Module + ".exists_reverse_entropy_cover_equal"),
                H("Equal exponents"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The origin covers the source ball at radius one for every entropy index."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverseentropy-exists-reverse-entropy-cover-infty"),
                DeclarationHandle.Create(Module + ".exists_reverse_entropy_cover_infty"),
                H("Operator-norm target"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The radius is 6 (4H)^(1/q) min(1,N/m)^(1/q) for q>0 and 1≤m≤N². The operator norm is the target gauge."))),
                DescribeRole.Theorem))));
}
