using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.AutomataCircuits;

internal sealed class PromisedRotationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/AutomataCircuits/PromisedRotation.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rotation by a mask weight under local constraints.",
        H("Stable ternary sorting"),
        Blocks(
            Describe.Lean(DescribeId.Create("promised-rotation"),
                DeclarationHandle.Create(Prefix + "promised_rotation"),
                H("Reading a rotation on fixed output wires"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Stable sorting moves all twos to the end and preserves the binary subsequence. Each mask bit contributes complementary control blocks on opposite sides of two copies of the payload. Together the controls contain eight copies of each symbol per bit. The two payload blocks add two copies of each symbol. Every join preserves unequal neighbors and all three symbols in each four-letter window. With mask weight k the first control region leaves 9n − 2k binary symbols. Reading output 9n + 2i therefore selects the first bit of payload pair i + k in the doubled word. The encoder costs 30n gates. Shifting each original wire reference by 2n preserves default-zero reads. At width three, consecutive triples force equality at distance three."))),
                DescribeRole.Theorem)),
        []));
}
