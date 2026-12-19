using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.Primes;

internal sealed class HarmonicNumeratorCertificatesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/Primes/HarmonicNumeratorCertificates.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The largest exponents of three and five in harmonic cancellation are three and two.",
        H("Finite harmonic numerator certificates"),
        Blocks(
            Paragraph(Text("The local prefix criterion in Research 16 turns two finite numerator checks into sharp global bounds.")),
            Describe.Lean(
                DescribeId.Create("certificate-h"),
                DeclarationHandle.Create(Prefix + "H"),
                H("Recursive harmonic sum"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Start with zero and add the reciprocal of each successive positive index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("certificate-h-eq"),
                DeclarationHandle.Create(Prefix + "H_eq"),
                H("Agreement with the harmonic number"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Induction identifies the recursive rational computation with the harmonic number."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-zero-parent"),
                DeclarationHandle.Create(Prefix + "zero_parent"),
                H("Removing the last digit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If a prime divides the numerator it cannot divide the reduced denominator. The prefix valuation test at exponent one therefore preserves numerator divisibility on dividing the index by that prime and rounding down."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-finite-certificate"),
                DeclarationHandle.Create(Prefix + "finite_certificate"),
                H("A finite check proves the full classification"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Check a proposed set of indices below a cutoff that contains the set and all its children. Any larger positive hit has a strictly smaller parent in the set by strong induction. The child bound then contradicts the cutoff."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-numerator-three"),
                DeclarationHandle.Create(Prefix + "numerator_three"),
                H("Numerator hits at three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The indices are exactly 0, 2, 7 and 22. The largest child is 68, so checking indices below 69 suffices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-numerator-five"),
                DeclarationHandle.Create(Prefix + "numerator_five"),
                H("Numerator hits at five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The indices are exactly 0, 4, 20 and 24. The largest child is 124, so checking indices below 125 suffices."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-denominator-three"),
                DeclarationHandle.Create(Prefix + "denominator_three"),
                H("Denominator valuation at three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive b the valuation is below b exactly when removing b ternary digits gives one of the four numerator hits at three."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-denominator-five"),
                DeclarationHandle.Create(Prefix + "denominator_five"),
                H("Denominator valuation at five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive b the valuation is below b exactly when removing b base-five digits gives one of the four numerator hits at five."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-cancellation-bound"),
                DeclarationHandle.Create(Prefix + "cancellation_bound"),
                H("A lower bound on prefix size"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive cancellation exponent r requires a numerator hit of at least the prime raised to r minus one. A smaller upper bound on all hits rules this out."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-no-eighty-one"),
                DeclarationHandle.Create(Prefix + "no_eighty_one"),
                H("Fourth powers of three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The largest numerator hit at three is 22, below 27. Thus 81 never divides the harmonic common divisor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-no-one-twenty-five"),
                DeclarationHandle.Create(Prefix + "no_one_twenty_five"),
                H("Cubes of five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The largest numerator hit at five is 24, below 25. Thus 125 never divides the harmonic common divisor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-reaches-three"),
                DeclarationHandle.Create(Prefix + "reaches_three"),
                H("Sharpness at three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The index 66 gives prefix 22, so the common divisor is divisible by 27."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certificate-reaches-five"),
                DeclarationHandle.Create(Prefix + "reaches_five"),
                H("Sharpness at five"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The index 100 gives prefix 20, so the common divisor is divisible by 25."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Arith/Primes/HarmonicPrefixCancellation"))]));
}
