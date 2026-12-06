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
            Describe.Lean(DescribeId.Create("camina-three-dvd-projective-centralizer-of-irreducible-charpoly"),
                DeclarationHandle.Create(Gid + ".three_dvd_projective_centralizer_of_irreducible_charpoly"),
                H("Centralizer of an irreducible cubic"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For an invertible matrix with irreducible characteristic polynomial over Field64, the cubic field unit group maps to the projective centralizer. Its kernel is the base-field scalar unit group, and its image has order 4161. Therefore 3 divides the centralizer order."))),
                DescribeRole.Theorem))));
}
