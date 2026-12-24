using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class NativeMomentSplitOnsetDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentSplitOnset";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Split primes and native-circle quadrature.",
        H("Split primes and native-circle quadrature"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#thm-ou-native-circle-radix).")),
            Describe.Lean(DescribeId.Create("native-circle-split-prime-population"),
                DeclarationHandle.Create(Owner + ".split_prime_population"),
                H("Split primes can be avoided at every finite order"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Finite lifts of a square root of minus one give native speeds of arbitrary negative p-adic valuation near prescribed real nodes. Their distinct valuations give prime-local interpolatory weights. Clearing the denominators produces a strictly positive population whose count avoids the chosen prime."))),
                DescribeRole.Theorem))));
}
