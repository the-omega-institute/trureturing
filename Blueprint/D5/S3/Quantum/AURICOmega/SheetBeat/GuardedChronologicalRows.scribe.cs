using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class GuardedChronologicalRowsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An identity frame lets a native suffix use the same pulled-back rows as a history started at identity.",
        H("Chronological rows at an identity cut"),
        Blocks(Describe.Lean(
            DescribeId.Create("chronological-rows-append-of-identity"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/GuardedChronologicalRows.chronologicalRows_append_of_identity"),
            H("Row concatenation after an identity frame"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Take any prefix and suffix of addresses in Fin 64. If the prefix frame permutation on Fin 3 is the identity, the pulled-back rows of the concatenation are the prefix rows followed by the suffix rows started at identity. A general prefix acts on the suffix rows by its inverse frame."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("guard-history"),
            DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/SheetBeat/GuardedChronologicalRows.guard_history"),
            H("Identity products and the exact guard trace"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Write A = [0, 10], F = [1, 26], and W = A³³ F³² A³, where powers repeat a list. After a prefix with identity rational gate product and identity frame permutation, append Wᵍ A³ for any natural g. The two products are still identities and the guard has 136g + 6 addresses. Its row suffix is g copies of 33 pairs [0, 0], 32 pairs [1, 0], and three pairs [0, 0], followed by three more pairs [0, 0]."))),
            DescribeRole.Theorem))));
}
