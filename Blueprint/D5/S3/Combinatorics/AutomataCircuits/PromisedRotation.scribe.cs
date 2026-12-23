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
                Blocks(Paragraph(Text("In the gate model of Regan’s question, move all twos to the end while preserving the binary subsequence. The unrestricted rotation argument appears in the Lean4Human 4B9C discussion. Research issue 236 gives four blocks whose concatenation has equal counts, unequal neighbors and all three symbols in every window of width four. With mask weight k the first part leaves 9n − 2k symbols. Two copies of the payload put the rotated bit at output 9n + 2i. One gate for each encoded symbol and a shift of all original wire numbers preserve even invalid reads. The extra cost is 30n gates. At width three every admissible word repeats at distance three."))),
                DescribeRole.Theorem)),
        []));
}
