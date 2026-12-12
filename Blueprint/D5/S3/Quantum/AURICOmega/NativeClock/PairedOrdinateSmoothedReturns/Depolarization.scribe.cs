using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock.PairedOrdinateSmoothedReturns;

internal sealed class DepolarizationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateSmoothedReturns/Depolarization";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/omegainstitute2026pairedordinatereturns");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Detection of non-depolarizing paired channels",
        H("Detection of non-depolarizing paired channels"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-bell-detects-nondepolarization"),
                DeclarationHandle.Create(Owner + ".physical_bell_detects_nondepolarization"),
                H("Detection by the four-level Bell test"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The Bell return increases strictly after an independent second draw exactly when the physical channel differs from the trace times the maximally mixed state."))),
                DescribeRole.Theorem))));
}
