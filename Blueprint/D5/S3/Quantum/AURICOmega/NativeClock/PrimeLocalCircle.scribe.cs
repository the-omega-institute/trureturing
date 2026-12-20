using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class PrimeLocalCircleDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/PrimeLocalCircle";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativecircle");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Prime-local reductions of native circle moments.",
        H("Prime-local reductions of native circle moments"),
        Blocks(
            Paragraph(Text("[Pinned manuscript](https://github.com/the-omega-institute/trureturing-books/blob/e29447f5caa7da646628e67c863509b255d8b679/books/omega-unification/en/ch03-s04-s08-s03-component-readouts-and-zero-clocks.md#L845-L901) and [author's inert-prime proof](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7432558528).")),
            Describe.Lean(DescribeId.Create("circle-inert-aperture-reduction"),
                DeclarationHandle.Create(Owner + ".inert_reduced_aperture"),
                H("The circle obstruction at a reduced aperture"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "For an inert prime, a coprime aperture has a unit circle denominator. Its reduced first coordinate is a root of the polynomial built from the second-kind Chebyshev polynomial."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("circle-prime-local-target-moments"),
                DeclarationHandle.Create(Owner + ".nativeTargetMoment_prime_local"),
                H("Prime-local target moments through the obstruction degree"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Each summand of the rational target moment has a denominator coprime to the prime through degree (p + 3) / 2 for primes at least seven."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("circle-reduction-of-ratios"),
                DeclarationHandle.Create(Owner + ".reduce_of_ratio"),
                H("Reduction of a prime-local ratio"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "Reduction sends a rational value written with any denominator prime to p to the ratio of the reduced numerator and denominator."))), DescribeRole.Theorem))));
}
