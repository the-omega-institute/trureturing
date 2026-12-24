using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.LinFu.InversionSequences;

internal sealed class LinFuInversionSequencesPromotionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Callan slot operation records which zero positions are raised during left growth.",
        H("Restoration of an inversion sequence"),
        Blocks(
            Describe.Lean(DescribeId.Create("lin-fu-inversion-sequences-promotion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Permutation/LinFu/InversionSequences/Promotion.restore_valid"),
                H("Restoration of an inversion sequence"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The low binary word records which zero positions were raised. Its allowed shape determines one Callan slot operation, and the operation and starting width together recover the mask. Given a valid sequence with exactly k + degree − 1 zeros and an operation fitting width k, restoring with that mask and prepending zero gives a valid inversion sequence."))),
                DescribeRole.Theorem)),
        []));
}
