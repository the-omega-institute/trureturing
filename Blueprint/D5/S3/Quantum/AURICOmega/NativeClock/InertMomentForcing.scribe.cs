using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class InertMomentForcingDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/InertMomentForcing";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Divisibility at the inert-prime moment threshold.",
        H("Divisibility at the inert-prime moment threshold"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901) and [author's inert-prime proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).")),
            Describe.Lean(DescribeId.Create("circle-inert-prime-forcing"),
                DeclarationHandle.Create(Owner + ".inert_dvd_of_address_count"),
                H("The inert-prime forcing theorem"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "For each prime p at least seven with p congruent to three modulo four, matching through degree (p + 3) / 2 forces p to divide the number of addresses. The obstruction polynomial vanishes on every reduced native speed. Its target average is nonzero by the four Frobenius cases and the six exact exceptional evaluations. The lower-order positive construction is a further part of the manuscript result."))), DescribeRole.Theorem))));
}
