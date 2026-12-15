using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.FiniteRings.Telveenus;

internal sealed class PrimePowerCountsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The residue weights and coefficient kernel size determine four local counts at every prime power.",
        H("Cubic coefficient counts over prime powers"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("prime-power-counts"),
                DeclarationHandle.Create("D5/S3/Algebra/FiniteRings/Telveenus/PrimePowerCounts.primePower_counts"),
                H("Unrestricted and zero-leading coefficient counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a prime p and positive exponent e, let K be the coefficient reduction "
                    + "kernel size. The counts with cubic coefficient zero are K³ times their "
                    + "respective residue weights for permutation and completeness. Allowing any "
                    + "cubic coefficient multiplies the complete count by K and the permutation "
                    + "count by K, with a further factor of two at p = 3."))),
                DescribeRole.Theorem))));
}
