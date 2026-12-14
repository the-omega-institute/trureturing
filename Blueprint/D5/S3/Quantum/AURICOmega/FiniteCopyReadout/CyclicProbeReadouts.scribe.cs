using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteCopyReadout;

internal sealed class FiniteCopyCyclicProbeReadoutsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteCopyReadout/CyclicProbeReadouts.";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/HilbertOperators/auriclexa2026finitecopyreadout");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The reference inputs for a shifted readout",
        H("The reference inputs for a shifted readout"),
        Blocks(
            Result("actual-shifted-probes", "actual_mixture_child_lower_bound", "The target mixture is flat on the phase probes and counts shifts on the basis ray", "The flat probe has uniform ordered weights and every simultaneous permutation preserves them. At the basis input each distinct shifted label has a positive diagonal block."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
