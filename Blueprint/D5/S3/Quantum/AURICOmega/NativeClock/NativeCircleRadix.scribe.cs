using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class NativeCircleRadixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/NativeCircleRadix";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact native-circle moments by address base.",
        H("Exact native-circle moments by address base"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#thm-ou-native-circle-radix).")),
            Describe.Lean(DescribeId.Create("native-circle-prime-onset-gcd"),
                DeclarationHandle.Create(Owner + ".prime_dvd_population_gcd_iff"),
                H("Prime divisors of the population gcd"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("The population gcd has prime factors exactly at the prescribed onsets. The onset is one for two, two for three, and (p + 3) / 2 for inert primes at least seven. Split primes never divide every positive feasible count."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-circle-address-base-classification"),
                DeclarationHandle.Create(Owner + ".exact_native_circle_radix"),
                H("Exact native-circle moments by address base"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("A positive power of an integral base is feasible exactly when the base contains every prime forced at the specified order. Under that condition each sufficiently large power is feasible. The exact populations are finite lists of strictly supported native speeds with the prescribed raw power sums."))),
                DescribeRole.Theorem))));
}
