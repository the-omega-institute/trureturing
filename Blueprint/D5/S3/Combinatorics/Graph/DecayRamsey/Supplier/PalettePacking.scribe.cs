using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey.Supplier;

internal sealed class PalettePackingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/openai2026multicolortriangleramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ramsey numbers and separated palette packings.",
        H("Separated palettes"),
        Blocks(
            Describe.Lean(DescribeId.Create("triangle-ramsey-number"),
                DeclarationHandle.Create(Prefix + "triangleRamseyNumber"),
                H("The least forcing order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The multicolor triangle Ramsey number is the infimum of the orders at which every complete-graph edge coloring with the given number of colors has a monochromatic triangle."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("stage-palette-packing"),
                DeclarationHandle.Create(Prefix + "exists_stage_palette_packing_exp"),
                H("Exponential lower bound on a packing of palettes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For positive j and s and a at least two, pack palettes of size a times s in a universe of size j times a times s. The separation condition and the exponential estimate give a lower bound on the number of palettes for the recursive coloring."))),
                DescribeRole.Theorem)),
        []));
}
