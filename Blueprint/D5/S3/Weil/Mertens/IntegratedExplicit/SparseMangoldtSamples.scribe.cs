using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit;

internal sealed class SparseMangoldtSamplesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Weil/Mertens/IntegratedExplicit/SparseMangoldtSamples.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Positive Fejér quadrature compares one normalized Mellin block with the actual finite Mangoldt samples.",
        H("Sparse Mangoldt Sample Blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sparse-mangoldt-block-error"),
                DeclarationHandle.Create(Prefix + "sparse_mangoldt_block_error"),
                H("One-block error for the rounded finite observations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let j ≥ 1, N = 2ʲ, m = j+1 and s be complex. At each affine Fejér "
                        + "node tᵢ, use the real label xᵢ = Ntᵢ and the integer nᵢ = floor(xᵢ+1/2). "
                        + "The observation is the sum of "
                        + "Λ(n) exp(−n/nᵢ) over 1 ≤ n ≤ 2Nm², minus nᵢ. Multiply this observation by "
                        + "tᵢ raised to −s−1 for the normalized block sum. The integrand uses the full "
                        + "centered exponential sum at Nt, multiplied by t raised to −s−1.")),
                    Paragraph(Text("Assume this integrand is interval integrable and its difference "
                        + "from p(t)+i q(t) has norm at most E everywhere on [1,2], where p and q "
                        + "are real polynomials of degree less than m. Assume each normalized "
                        + "observation differs from the integrand at its node by at most R in norm. "
                        + "The difference between the Fejér-weighted observation sum and the block "
                        + "integral has norm at most 2E+R.")),
                    Paragraph(Text("Fejér exactness applies separately to p and q. Positivity "
                        + "and mass one bound the discrete residual by E+R, and the interval of "
                        + "length one bounds the integral residual by E. The uniform Taylor bound "
                        + "and the perturbation bound for rounding and truncation are premises "
                        + "of the estimate. The subsequent Mellin argument needs uniform bounds "
                        + "in s on compact sets and the factor N raised to −s. https://github.com/the-omega-institute/trureturing-requests/issues/961"))),
                DescribeRole.Theorem))));
}
