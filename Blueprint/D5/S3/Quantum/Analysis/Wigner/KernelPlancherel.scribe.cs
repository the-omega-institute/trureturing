using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Wigner;

internal sealed class KernelPlancherelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Analysis/Wigner/KernelPlancherel.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/arnhem2026wignerqcs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Partial Plancherel for Wigner transforms in the mass-one quadratures.",
        H("KernelPlancherel"),
        Blocks(
            Entry("wigner-section-transform", "wigner_section_transform", "Wigner section transform",
                "The Wigner integral equals a rescaled inverse Fourier transform of its relative-coordinate section in the pinned Fourier convention.", DescribeRole.Theorem),
            Entry("wigner-norm-sq", "wigner_norm_sq", "Wigner norm sq",
                "For square-integrable kernels whose relative-coordinate sections satisfy the stated Schwartz and integrability hypotheses, the squared kernel integral equals 2 pi times the squared Wigner integral.", DescribeRole.Theorem),
            Entry("wigner-trace-star-mul", "wigner_trace_star_mul", "Wigner trace star mul",
                "Under the stated square-integrable kernel, basis and relative-section hypotheses, the trace of the adjoint times the operator equals 2 pi times the squared Wigner integral.", DescribeRole.Theorem))));

    private static DocumentBlock Entry(string id, string declaration, string title, string statement,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(statement))), role);
}
