using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.DecayRamsey;

internal sealed class SuperexponentialDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/DecayRamsey/Superexponential.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/dibraccio2026decayramsey");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed positive summable superexponential sequence admits arbitrarily large triangle-free bounded edge colorings.",
        H("Superexponential Decay-Ramsey sequences"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("decay-ramsey-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("The question after Proposition 1.5"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Section 1, printed page 3, asks whether there exists a sequence with superexponential decay that fails to force a monochromatic triangle.")),
                    Paragraph(Text("There exists one real sequence indexed by the naturals. Every term is strictly positive, the sequence is non-increasing, and its finite sum exceeds one. Some positive real δ and integer I at least two bound every term at source index i + 1 at least I by (i + 1) raised to the exponent −δ(i + 1).")),
                    Paragraph(Text("For every natural N₀ there exists an order n at least the maximum of N₀ and two, and a complete-graph edge labeling on Fin n by the naturals. Every label graph is triangle-free and has at most the corresponding sequence term times n choose two edges. Lean index and label i both represent source index and label i + 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("decay-ramsey-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("A superexponential sequence with arbitrarily large counterexamples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Choose dyadically growing palette sizes above the threshold for the logarithmic Ramsey lower bound with ε equal to 1/24. A palette of size r supports a triangle-free coloring on r to the power r/4 vertices.")),
                    Paragraph(Text("An edge uses the color of its first differing coordinate. A monochromatic triangle would project to a monochromatic triangle in that factor. If a palette has P prefixes, its edges lie in P complete fibres of equal size N/P, where N is the product order. Their combined fraction of the edges is (N − P) divided by P(N − 1), at most 1/P.")),
                    Paragraph(Text("The sequence assigns 1/P throughout that palette. This value depends only on the palette in the infinite sequence. Edges in every finite product use only its own palettes. The first palette has mass at least four, and the decay bound with δ equal to 1/32 gives a summable tail."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("di-braccio-et-al-2026-decay-ramsey-superexponential"),
                    ResolutionKind.Proved))),
        []));
}
