using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.CaminaFullIndex;

internal sealed class CaminaIrreducibleCubicDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/FiniteGroups/CaminaFullIndex/CaminaIrreducibleCubic";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The projective unit group from an irreducible characteristic cubic.",
        H("A projective centralizer for an irreducible cubic"),
        Blocks(
            Describe.Lean(DescribeId.Create("camina-dvd-card-projective-centralizer-of-irreducible-charpoly"),
                DeclarationHandle.Create(Gid + ".dvd_card_projective_centralizer_of_irreducible_charpoly"),
                H("Centralizer of an irreducible cubic"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For an invertible 3 by 3 matrix with irreducible characteristic polynomial over Field64, the cubic field unit group maps to the centralizer of the matrix's projective class. The kernel consists of the base-field scalar units. The image has order 4161, so 4161 divides the order of the projective centralizer."))),
                DescribeRole.Theorem))));
}
