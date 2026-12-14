using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class NativeMomentPopulationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/NativeMomentPopulations";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact native circle populations at small primes and by address base.",
        H("Exact native circle populations at small primes and by address base"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901) and [author's inert-prime proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).")),
            Describe.Lean(DescribeId.Create("circle-onset-at-two"),
                DeclarationHandle.Create(Owner + ".two_onset"),
                H("The first moment forces two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Native speeds have odd denominators. The exact mean forces an even count. One strictly interior speed gives a degree-zero population."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("circle-onset-at-three"),
                DeclarationHandle.Create(Owner + ".three_onset"),
                H("The second moment forces three"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "The second target moment 55/192 forces the factor three. The explicit 64-address population has the exact mean and avoids that factor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("circle-address-base-criterion"),
                DeclarationHandle.Create(Owner + ".radix_iff"),
                H("Base powers and the population gcd"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Given a positive population, a positive power of the base is feasible exactly when every prime divisor of the population gcd divides the base. Under that condition every sufficiently large power is feasible. The statement uses the gcd of the actual exact native populations. [Additive closure argument](https://github.com/the-omega-institute/trureturing-requests/issues/1562#issuecomment-7432850570)."))), DescribeRole.Theorem))));
}
