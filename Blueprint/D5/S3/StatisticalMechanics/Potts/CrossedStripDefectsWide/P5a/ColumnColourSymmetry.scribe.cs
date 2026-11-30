using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Potts.CrossedStripDefectsWide.P5a;

internal sealed class ColumnColourSymmetryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Colour symmetry of strip transitions", H("Colour symmetry of strip transitions"), Blocks(
            Describe.Lean(
                DescribeId.Create("check-representatives"),
                DeclarationHandle.Create("D5/S3/StatisticalMechanics/Potts/CrossedStripDefectsWide/P5a/ColumnColourSymmetry.check_representatives"),
                H("Checking successors on colour orbit representatives"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/SpinModels/hardin2013a229641")),
                Blocks(Paragraph(Text(
                    "Permuting the colour labels of both columns preserves the number of monochromatic bonds. "
                    + "The same permutation carries the successors of a column bijectively to the successors of its representative. "
                    + "It also preserves each successor's class, so the projected lists agree up to permutation and retain every multiplicity."))),
                DescribeRole.Theorem))));
}
