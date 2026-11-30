using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.NumberTheory.ContinuedFractions.FeldmanZetaTail;

internal sealed class TailBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/NumberTheory/ContinuedFractions/FeldmanZetaTail/TailBounds";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Asymptotics/feldman2026anomalous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Strict rational bounds on the half-tail of the reciprocal-cube series.",
        H("Rational bounds for Feldman’s zeta tail"),
        Blocks(
            Paragraph(Text("Feldman’s continued-fraction question concerns the square root of this half-tail. "
                + "The target is recorded in issue #36631. https://github.com/the-omega-institute/trureturing/issues/36631")),
            Describe.Lean(
                DescribeId.Create("feldman-half-tail"), DeclarationHandle.Create(Module + ".halfTail"),
                H("Half of the convergent reciprocal-cube tail"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For each natural number N, halfTail(N) is one half of the convergent real sum "
                    + "of 1/(N + j + 1)³ over all natural j starting at zero. The first included term is (N + 1)⁻³. "
                    + "This is Feldman’s (ζ(3) − S_N)/2, where S_N sums the first N reciprocal cubes."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-tail-lower"), DeclarationHandle.Create(Module + ".lower"),
                H("Lower rational bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The lower function is L(t) = 1/t² − 1/t⁴ + 7/(3t⁶) − 31/(3t⁸). "
                    + "The enclosure evaluates it at t = 2N + 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-tail-upper"), DeclarationHandle.Create(Module + ".upper"),
                H("Upper rational bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The upper function is U(t) = L(t) + 381/(5t¹⁰)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("feldman-half-tail-bounds"), DeclarationHandle.Create(Module + ".halfTail_bounds"),
                H("Strict bounds at every positive index"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural N ≥ 1, with t = 2N + 1, the actual tail satisfies "
                        + "L(t) < halfTail(N) < U(t).")),
                    Paragraph(Text("The half-tail decreases by 1/(2(N + 1)³) = 4/(t + 1)³ from N to N + 1. "
                        + "This decrement is strictly larger than L(t) − L(t + 2) and strictly smaller than "
                        + "U(t) − U(t + 2). All three sequences tend to zero, so the two comparisons give the "
                        + "strict enclosure by telescoping."))),
                DescribeRole.Theorem))));
}
