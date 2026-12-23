using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar;

internal sealed class ColorPartitionsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Chromatic/EaglesStar/ColorPartitions";
    private static readonly LibraryNoteRef Eagles = LibraryNoteRef.Create("D5/L/Algebra/eagles2022hchromatic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Color partitions and connected equality constraints express the lifted graph sum in power sums.",
        H("Partitions of the color assignments"),
        Blocks(
            Describe.Lean(DescribeId.Create("starpowercoeff-eq-constraintcoefficient"),
                DeclarationHandle.Create(Owner + ".starPowerCoeff_eq_constraintCoefficient"),
                H("Power sums from color constraints"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Eagles),
                Blocks(Paragraph(Text("The partition into color fibers records distinct colors. Expanding the injectivity constraint over links replaces connected blocks of equal colors by power sums."))),
                DescribeRole.Theorem))));
}
