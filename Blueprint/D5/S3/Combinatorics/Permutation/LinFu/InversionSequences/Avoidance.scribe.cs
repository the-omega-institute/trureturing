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
                Blocks(Paragraph(Text("An inversion sequence has each entry below its one-based position. A 110 avoider also has no sublist [a,a,b] with b < a. A nonempty word is a valid 110-avoiding inversion sequence exactly when its first entry is zero, its collapsed tail is valid, and the entries at most one in the original tail have no sublist [1,1,0]. Collapsing reduces positive entries by one."))),
                DescribeRole.Theorem)),
        []));
}
