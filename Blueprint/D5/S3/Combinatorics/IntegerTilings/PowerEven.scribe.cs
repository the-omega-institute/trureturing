using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class PowerEvenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/PowerEven";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Even sizes among powers of two.",
        H("Even sizes among powers of two"),
        Blocks(
            Describe.Lean(DescribeId.Create("power-tiles-not-even"), DeclarationHandle.Create(Module + ".power_tiles_not_even"),
                H("Power tiles not even"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An exponent set of even size at least four yields no tile. In a least cyclic period, dilation isolates the smallest exponent and bounds the 2-primary height. Projecting the complement to the weighted coordinate modulo 2^h at that height forces a tile of even size to have two points."))), DescribeRole.Theorem))));
}
