using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.StatisticalMechanics.Sandpiles;

internal sealed class GaoLiStrongPathWidthTwoDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/StatisticalMechanics/Sandpiles/GaoLiStrongPathWidthTwo";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/FiniteGroups/gaoli2020sandpileidentity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Width two has complete maximal identity exactly at length two or length one modulo three.", H("Complete maximal identity at width two"),
        Blocks(
            Describe.Lean(DescribeId.Create("gaolistrongpathwidthtwo-cmip-width-two"),
                DeclarationHandle.Create(Module + ".cmip_width_two"),
                H("cmip width two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Width two has complete maximal identity exactly at length two or length one modulo three."))),
                DescribeRole.Theorem))));
}
