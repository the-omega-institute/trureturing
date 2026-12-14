using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Analysis.Hankel;

internal sealed class CauchyCellWidthStrictDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthStrict";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/loning2026cauchycellstrictdecrease");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict trace-norm loss under exponential averaging", H("Strict trace-norm loss under exponential averaging"), Blocks(
            Describe.Lean(DescribeId.Create("cauchy-strict-phase-width"),
                DeclarationHandle.Create(Owner + ".incoming_exponential_strict"), H("Strict loss at every circle phase"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Equality would provide a common norming contraction. Continuity transfers the almost-everywhere equality to each recurrence of the balanced phase, where the spectral and Fourier proof excludes it. [Reviewed argument](https://github.com/the-omega-institute/trureturing-books/issues/10047#issuecomment-7640515412)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cauchy-width-strict-antitone"),
                DeclarationHandle.Create(Owner + ".profile_strictAntiOn"), H("The profile strictly decreases on positive widths"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The exponential width mixture has a positive weight on the strictly smaller averaged profile whenever the new width is larger."))),
                DescribeRole.Theorem))));
}
