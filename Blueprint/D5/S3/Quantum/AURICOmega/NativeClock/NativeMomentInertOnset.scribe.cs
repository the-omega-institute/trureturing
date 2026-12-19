using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class NativeMomentInertOnsetDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentInertOnset";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp inert-prime thresholds.",
        H("Sharp inert-prime thresholds"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#thm-ou-native-circle-radix).")),
            Describe.Lean(DescribeId.Create("native-circle-sharp-inert-primes"),
                DeclarationHandle.Create(Owner + ".sharp_inert_onset"),
                H("The sharp first forcing degree at each inert prime"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("For every inert prime at least seven, the first order at which all positive native address counts are divisible by the prime is (p + 3) / 2. Below that threshold, the positive Gaussian rule can be perturbed to native nodes with distinct reductions. Its rational weights are integral at p and give a count prime to p."))),
                DescribeRole.Theorem))));
}
