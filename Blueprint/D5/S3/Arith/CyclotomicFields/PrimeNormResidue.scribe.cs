using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.CyclotomicFields;
internal sealed class PrimeNormResidueDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Odd-prime graded arithmetic of relative norm displacement",
        H("Odd-prime graded arithmetic of relative norm displacement"), Blocks(
            Describe.Lean(DescribeId.Create("golden-relative-norm-odd-prime-power-residue"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimeNormResidue.odd_prime_power_residue"),
                H("Every odd-prime power raises the principal-unit correction depth"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Prime binomial divisibility and the depth cutoff force all nonlinear terms one grade above the leading correction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("golden-relative-norm-mixed-prime-power-residue"),
                DeclarationHandle.Create("D5/S3/Arith/CyclotomicFields/PrimeNormResidue.mixed_prime_power_residue"),
                H("An arbitrary exponent multiplier scales the leading correction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formal ideal congruence applies to every odd prime; exact valuation still uses the separately supplied nonzero initial local norm residue and a prime-to-p multiplier."))), DescribeRole.Theorem))));
}
