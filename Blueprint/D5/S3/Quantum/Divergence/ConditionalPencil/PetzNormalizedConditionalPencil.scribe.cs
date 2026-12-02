using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Divergence.ConditionalPencil;

internal sealed class PetzNormalizedConditionalPencilDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Divergence/ConditionalPencil/PetzNormalizedConditionalPencil";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalization of the physical conditional pencil.",
        H("Normalization of the physical conditional pencil"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-normalized-square"),
                DeclarationHandle.Create(Module + ".physical_normalized_square"),
                H("Normalized square and endpoint bounds"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "On arbitrary finite bipartite indices take positive semidefinite X and R with R≤B X, B≥1, and v≥0. Put "
                        + "G=R−X, and fill X and its retained partial trace by adding their kernel projections. Let A be the filled "
                        + "base pencil, with left multiplication by the lifted filled retained reference and v times right "
                        + "multiplication by the filled joint reference. The increment C uses the lifted retained G and v times right "
                        + "multiplication by G. Put U=B⁻¹ A⁻¹ᐟ²(A+C)A⁻¹ᐟ² and z=A⁻¹ᐟ²b for the filled residual b. Then 0≤A+C≤B A and "
                        + "0≤U≤I. The norm square of z is the filled square at t=0. For all 0≤t<1, A+tC≥(1−t)A, and the filled square "
                        + "is (1−t)⁻¹ times the real quadratic form of (I+t B U/(1−t))⁻¹ on z."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("physical-projection-reduces"),
                DeclarationHandle.Create(Module + ".physical_projection_reduces"),
                H("Reduction to the physical support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                        "For arbitrary finite bipartite indices, positive semidefinite X and R with R≤B X for real B, and v≥0, use "
                        + "the vectorized projection given by right multiplication by the joint support of X and left multiplication "
                        + "by its lifted retained support. This projection is Hermitian and idempotent. It fixes the filled residual "
                        + "and its normalized amplitude, and it commutes with the normalized endpoint operator. The support statement "
                        + "applies to singular joint and retained references."))),
                DescribeRole.Theorem))));
}
