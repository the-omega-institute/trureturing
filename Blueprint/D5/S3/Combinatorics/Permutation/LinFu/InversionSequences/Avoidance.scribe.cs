using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesAvoidanceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The literal bounded inversion sequences avoid the order type 110.",
        H("Left deletion in a 110 avoider"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-avoidance"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Avoidance.valid_cons_iff"),
                H("Left deletion in a 110 avoider"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("An inversion sequence has an entry below its one-based position and no sublist [a,a,b] with b < a. Its first entry is zero. After deleting that entry and reducing positive values by one, the remaining exact obstruction is the binary sublist [1,1,0] in the low entries."))),
                DescribeRole.Theorem)),
        []));
}
