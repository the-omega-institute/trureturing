using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.SubsetProducts.MaDistinctPowersSeven;

internal sealed class MaSevenVandermondeBlocksDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Small-order Vandermonde arrangements.",
        H("Small-order Vandermonde arrangements"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ma-seven-vandermondepermanent"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.vandermondePermanent"),
                H("vandermondePermanent"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The unsigned sum of products of the Vandermonde monomials over exponent permutations."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-block5"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.block5"),
                H("block5"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exponent block is 3, 4, 5, 6, 7."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-block6"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.block6"),
                H("block6"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The small-order exponent block is 1, 3, 4, 5, 6, 7."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-block7"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.block7"),
                H("block7"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exponent block is 1 through 7."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ma-seven-small-permanents-coprime"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.small_permanents_coprime"),
                H("small_permanents_coprime"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every modulus below 49 coprime to 210 is coprime to the three block permanents, whose values are 1278576180, 4324908733488, and 48587473295391744."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-small5"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.arrange_small5"),
                H("arrange_small5"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At full order strictly between 1 and 49 and coprime to 210, the five-element block admits a permutation of the distinct unit coordinates with distinct scaled values."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-small6"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.arrange_small6"),
                H("arrange_small6"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same small-order criterion gives a distinct assignment for the six coefficients 1, 3, 4, 5, 6, 7."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("ma-seven-arrange-small7"),
                DeclarationHandle.Create("D5/S3/FiniteGroups/SubsetProducts/MaDistinctPowersSeven/VandermondeBlocks.arrange_small7"),
                H("arrange_small7"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The same small-order criterion assigns all seven exponents to distinct unit coordinates."))),
                DescribeRole.Theorem))));
}
