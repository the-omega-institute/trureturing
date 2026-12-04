using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class PowerSignaturesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/PowerSignatures";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Difference signatures for powers of two.",
        H("Difference signatures for powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("power-strict-mono"), DeclarationHandle.Create(Module + ".power_strictMono"),
                H("Power strictmono"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Powers of two are strictly increasing on natural exponents."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("powers-card"), DeclarationHandle.Create(Module + ".powers_card"),
                H("Powers card"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Passing from an exponent set to its set of integer powers preserves cardinality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("power-diff-label"), DeclarationHandle.Create(Module + ".power_diff_label"),
                H("Power diff label"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At every prime of an odd size k, the valuation of a power difference equals the valuation of 2 raised to the exponent gap minus one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("power-signature"), DeclarationHandle.Create(Module + ".power_signature"),
                H("Power signature"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At odd k, the difference signature of the powers equals the signature of the corresponding exponent pairs."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("power-tiles-iff-accepted"), DeclarationHandle.Create(Module + ".power_tiles_iff_accepted"),
                H("Power tiles iff accepted"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An exponent set of odd cardinality greater than one gives a tile exactly when its difference signature is accepted by the compressed graph criterion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tiles-singleton"), DeclarationHandle.Create(Module + ".tiles_singleton"),
                H("Tiles singleton"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every integer singleton tiles the integers by using all integers as translations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tiles-pair"), DeclarationHandle.Create(Module + ".tiles_pair"),
                H("Tiles pair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every integer pair tiles. When the points are distinct, take alternating blocks of length equal to their difference after shifting the smaller point to zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("factorization-two-pow-sub-one"), DeclarationHandle.Create(Module + ".factorization_two_pow_sub_one"),
                H("Factorization two pow sub one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For an odd prime p and positive gap t, write d for the order of 2 modulo p. The exponent of p in 2ᵗ − 1 vanishes unless d divides t. If d divides t, it equals the exponent in 2ᵈ − 1 plus the exponent in t divided by d."))), DescribeRole.Theorem))));
}
