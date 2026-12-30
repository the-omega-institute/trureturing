using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;
internal sealed class CategoricalFareyStrictCoinDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalFareyStrictCoin", H("Strict improvement of the noncoprime-pair coin conductor"), Blocks(
            Paragraph(Text("For positive gcd-one coin families with no coprime pair, the selected modulus can be strictly below the stated maximal coin bound, and the latter is at least four. This saves one further unit in the previously proved two-stage residue conductor. The result is attached to the actual nonnegative combination of original lifted stripe rays.")),
            Describe.Lean(DescribeId.Create("strict-no-coprime-pair-coin-conductor"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_coin_conductor"),
                H("Strict improved coin completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If all coins equalled the bound then the total gcd would not be one. A strictly smaller modulus, proper nontrivial gcd and the earlier two-stage residue bound provide an actual coin list at height floor(W squared / 2)−W."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-no-coprime-pair-simplex-grid"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalFareyStrictCoin.strict_no_coprime_pair_simplex_grid"),
                H("Actual stripe grid at the strict improved threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Turn the constructed coin list into nonnegative integral ray coefficients. Their actual original integral lifted-ray sum gives a grid point at the demanded height."))), DescribeRole.Theorem)
        )));
}
