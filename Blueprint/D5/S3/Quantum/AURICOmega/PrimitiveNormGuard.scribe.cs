using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class PrimitiveNormGuardDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/PrimitiveNormGuard";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact primitive norm criteria for integral execution of rational norm-preserving transitions.",
        H("The primitive norm criterion for literal integer execution"),
        Blocks(
            Describe.Lean(DescribeId.Create("primitive-norm-divides"),
                DeclarationHandle.Create($"{Module}.norm_divides_iff_reduced_denominator_one"),
                H("A reduced scale has denominator one exactly when the primitive norm divides the invariant norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero M and coprime b,a with N b² = M a², "
                    + "divisibility of N by M is equivalent to b=1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-scale-primitive-norm"),
                DeclarationHandle.Create($"{Module}.literal_scale_iff_primitive_norm_divides"),
                H("Literal integer scale criterion for a primitive quaternion direction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Given an explicit signed Bézout vector v with r·v=1, "
                    + "a reduced scale a/b of the nonzero integer quaternion r has an integer realization exactly "
                    + "when the primitive squared norm of r divides the invariant squared norm N."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-norm-gcd-denominator"),
                DeclarationHandle.Create($"{Module}.reduced_denominator_square_gcd"),
                H("The exact square of a reduced rational denominator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive reduced denominator b, nonzero primitive squared norm M, "
                    + "and N b²=M a², the denominator square multiplied by gcd(M,N) equals M. "
                    + "This expresses the exact denominator without quotient division or prime factorization."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("primitive-norm-quotient"),
                DeclarationHandle.Create($"{Module}.reduced_denominator_square_quotient"),
                H("The exact Euclidean quotient equals the denominator square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Under the same nonzero norm and reduced positive denominator assumptions, the Euclidean quotient of M by gcd(M,N) is exactly b²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clear-reduced-scale-divides"),
                DeclarationHandle.Create($"{Module}.clears_reduced_scale_iff_dvd"),
                H("Arbitrary starting scales are classified by denominator divisibility"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a normalized primitive quaternion with an explicit Bezout vector, "
                    + "the reduced scale with numerator a and denominator b clears after multiplying by s exactly when b divides s."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-lcm-square"),
                DeclarationHandle.Create($"{Module}.exists_lcm_and_square"),
                H("Positive binary least common multiple and its square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The Euclidean gcd factorization constructs a positive lcm of two denominators, "
                    + "whose square has the lcm universal property for their squares."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("all-prefix-lcm-square"),
                DeclarationHandle.Create($"{Module}.all_prefix_lcm_and_square"),
                H("Exact common clearing scale of an entire finite prefix list"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive finite denominator list, including the empty list, "
                    + "there exists a positive least clearing scale L and all common clearing scales are exactly multiples of L. "
                    + "The squared list has exactly the multiples of L²."))),
                DescribeRole.Theorem)
        )));
}
