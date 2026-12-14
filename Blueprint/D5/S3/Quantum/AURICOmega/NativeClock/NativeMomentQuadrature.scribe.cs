using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class NativeMomentQuadratureDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentQuadrature";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rational quadrature for the native circle.",
        H("Rational quadrature for the native circle"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#thm-ou-native-circle-radix).")),
            Describe.Lean(DescribeId.Create("native-circle-target-uniform-moments"),
                DeclarationHandle.Create(Owner + ".raw_moment_integral"),
                H("Uniform target moments"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The rational formula for the k-th power equals the integral for a uniform variable transformed to the closed support of the native-circle target."))),
                DescribeRole.Theorem))));
}
