using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Fourier.GoldenInclusion;

internal sealed class GoldenOrbitGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Fourier/GoldenInclusion/GoldenOrbitGap";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Asymptotics/przybylski2026golden");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Consecutive Fibonacci displacements give the exact gap for returns to a closed golden rotation window.",
        H("Exact golden rotation window gap"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("golden-returns"), DeclarationHandle.Create(Module + ".goldenReturns"),
                H("Integer returns to a closed golden window"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "An integer n returns to the window of start a and full width w if nφ − a has an integer translate in [0,w], where φ is the golden ratio."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("golden-window-gap"), DeclarationHandle.Create(Module + ".golden_window_gap"),
                H("Sharp Fibonacci return gap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every natural j and real a and w with φ⁻ʲ < w < φ^(1−j), each block of F(j+2) consecutive integers contains a return. Some pair of consecutive returns is exactly F(j+2) apart.")),
                    Paragraph(Text(
                        "Slater’s circle-gap and return-step results give the classical context. Proposition 6.11 of Przybylski uses Fibonacci steps and Cassini’s identity to bound the order of the real inclusion length. Here Cassini’s identity gives integer coordinates for testing every shorter step, yielding a sharp integer gap for arbitrary window position under the strict full-width bounds."))),
                DescribeRole.Theorem))));
}
