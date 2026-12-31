using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QuquartStrictKrausLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QuquartStrictKrausLower", H("Sharp ququart strictly incoherent Kraus lower bound"), Blocks(
            Paragraph(Text("A specific Gaussian-integer dual and two Cramer vectors on each of the twenty-four permutation supports define an actual normalized Choi matrix. Its every finite strictly incoherent representation requires at least forty-eight nonzero-factor positions. Exact independent block coefficients are certified by the companion modular elimination.")),
            Describe.Lean(DescribeId.Create("pair-nonzero"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.pair_nonzero"),
                H("Literal Gaussian dual pair minors are nonzero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two-row complex dual has nonzero determinant on every pair of distinct physical coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("kernel-span"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.kernel_span"),
                H("Actual permutation kernel is spanned by the two Cramer vectors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every vector in the dual kernel supported on a given permutation has an explicit two-vector linear expression."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("choi-factors-span"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.choi_factors_span"),
                H("All strict representations of the literal Choi use these permutation kernels"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Zero dual energy forces every actual strict Kraus vector into one of the twenty-four Cramer kernels."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("certificate-map"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.certificate_map"),
                H("The actual Hermitian support coefficients equal the verified modular matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The selected real and imaginary entries of the literal outer-product bases agree with the exact sparse certificate after reduction modulo 101."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mix-injective"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.mix_injective"),
                H("The actual Hermitian block coefficient map is injective"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Modular injectivity implies an invertible real minor of the literal Hermitian matrix bases, giving exact uniqueness of all block coefficients."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-choi-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.actualChoi_lower"),
                H("Every raw strict factorization requires at least forty-eight positions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each of the twenty-four forced rank-two kernel blocks needs two factors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_trace"),
                H("Actual normalized Choi has identity output trace"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact integer trace data and invertible input diagonal scaling establish trace preservation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-exists"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_exists"),
                H("The literal normalized witness admits forty-eight strict factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The forty-eight actual Gaussian-integer kernel factors are normalized by the exact input diagonal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_lower"),
                H("Sharp lower bound survives actual trace normalization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite strictly incoherent representation of the normalized Choi has at least forty-eight factors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-psd"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QuquartStrictKrausLower.normalized_psd"),
                H("The actual sharp witness is positive semidefinite"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual strict Gram decomposition proves Choi positivity."))), DescribeRole.Theorem)
        )));
}
