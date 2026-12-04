using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.IntegerTilings;

internal sealed class TilingChineseRemainderDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/IntegerTilings/TilingChineseRemainder";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime-power coordinates of cyclic residues.",
        H("Prime-power coordinates of cyclic residues"),
        Blocks(
            Describe.Lean(DescribeId.Create("prime-power-coordinate"), DeclarationHandle.Create(Module + ".prime_power_coordinate"),
                H("Prime power coordinate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a nonzero modulus and a prime dividing it, the corresponding CRT coordinate is the reduction map to residues modulo that prime's exact power in the modulus."))), DescribeRole.Theorem))));
}
