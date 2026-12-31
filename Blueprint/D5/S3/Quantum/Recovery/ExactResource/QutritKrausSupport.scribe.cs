using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ExactResource;
internal sealed class QutritKrausSupportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "QutritKrausSupport", H("Exact qutrit incoherent Kraus rank witness"), Blocks(
            Paragraph(Text("Qiao et al., arXiv:2005.01083, asked whether the qutrit incoherent and strictly incoherent Kraus bounds can be tightened. The accompanying written proof establishes optimal bounds twenty-seven and twelve respectively. This native module proves the actual trace-preserving Choi witness has incoherent Kraus rank exactly twenty-seven and verifies the finite overlap structure used in both upper-bound arguments. The Choi matrix uses output-first coordinates as in the protected FiniteKraus representation. The universal upper rank reduction and the strictly incoherent lower argument remain in the accompanying written proof.")),
            Describe.Lean(DescribeId.Create("cycle-edges"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.cycle_edges"),
                H("Actual Hamming Hamilton cycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit cyclic enumeration of the twenty-seven total output assignments changes exactly one coordinate at each directed edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("perm-private-pair"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.perm_private_pair"),
                H("Two assigned coordinates determine a permutation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The six literal permutation supports share no distinct pair of positions, so off-diagonal entries are private to one permutation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-kernel-ray"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actual_kernel_ray"),
                H("Actual dual kernel confines IO vectors to its twenty-seven cofactor rays"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit Gaussian-integer dual has independent initial-column pairs, and each vector satisfying the actual incoherent condition and dual equations is a scalar multiple of a literal cofactor witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("choi-factors-are-witness-rays"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.choi_factors_are_witness_rays"),
                H("Every IO factor of the literal Choi matrix is an exposed ray"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two linear evaluations of the actual Choi matrix force a zero sum of nonnegative squared norms in every finite incoherent decomposition, proving each factor lies in the actual dual kernel."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("certificate-inv-mod"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.certificate_inv_mod"),
                H("Exact modular independence certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The integer matrix of twenty-seven selected real Choi entries has an explicit left inverse modulo 101, verified by kernel reduction without native decision axioms."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mix-injective"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.mix_injective"),
                H("Unique real mixture of the literal rays"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The modular certificate transfers to a nonzero integer and real determinant, forcing injectivity of the actual weighted Choi mixture."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-choi-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.actualChoi_trace"),
                H("Exact rational output marginal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual weighted Choi matrix has the stated positive rational diagonal output marginal. Its real and imaginary entries are exact integer-sum certificates with a shared denominator."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-trace"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_trace"),
                H("Normalized Choi is trace preserving"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The invertible positive input-diagonal congruence produces exactly the identity output trace."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-exists"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_exists"),
                H("A literal twenty-seven-factor incoherent Kraus representation exists"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit square-root-weighted cofactor vectors, scaled by the input normalization, provide a finite Choi Gram representation by twenty-seven incoherent factors."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-io-lower"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ExactResource/QutritKrausSupport.normalized_io_lower"),
                H("No shorter incoherent Kraus representation of this physical witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite incoherent factorization of the exact normalized Choi matrix has at least twenty-seven factors. The proof uses all actual exposed rays, their unique positive mixture, and invertible input unscaling."))), DescribeRole.Theorem)
        )));
}
