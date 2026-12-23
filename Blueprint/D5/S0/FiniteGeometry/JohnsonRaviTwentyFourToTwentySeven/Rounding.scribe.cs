using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.FiniteGeometry.JohnsonRaviTwentyFourToTwentySeven;

internal sealed class JohnsonRaviTwentyFourToTwentySevenRoundingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/FiniteGeometry/JohnsonRaviTwentyFourToTwentySeven/Rounding";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Directional losses in coset rounding", H("Directional losses in coset rounding"),
        Blocks(
            Claim("loss_eq_loss_sdiff_add_loss_sdiff", "Loss splits over the two rounding errors",
                "If the rounded set is invariant under the shift, lost points are accounted for by the sites added outside or removed inside the rounded set. The loss from removed sites uses the reversed shift, whose overlap is equal."),
            Claim("loss_eq_zero_of_loss_add_card_symmDiff_lt", "Small loss forces the rounded set to be invariant",
                "A union of full subgroup cosets has directional losses divisible by the size of the subgroup. The change in loss is bounded by the size of the symmetric difference. A strict bound below one full coset forces the rounded loss to vanish."),
            Claim("card_dvd_of_stabilized", "Cardinality of a union of cosets",
                "Invariance under the subgroup makes the set a union of its cosets. Each coset has the cardinality of the subgroup, which therefore divides the size of the set."))));

    private static DocumentBlock.Describe Claim(string declaration, string title, string proof) =>
        Describe.Lean(
            DescribeId.Create("johnson-ravi-24-27-" + declaration.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);
}
