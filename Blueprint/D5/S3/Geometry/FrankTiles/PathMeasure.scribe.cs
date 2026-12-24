using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FrankTiles;

internal sealed class PathMeasureDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/FrankTiles/PathMeasure";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Analysis/frank2026cantorval");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite transition kernels and exponentially controlled probabilities on signed paths.",
        H("A labelled path probability from spectral weights"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-signed-path-probability-of-weight"),
                DeclarationHandle.Create(Module + ".exists_signedPath_probability_of_weight"),
                H("Markov law and exponential cylinder bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Fix k, initial signed displacement s and a finite state set S. Let W be nonnegative on all integers with W(s)>0, bounded above by B, and with its positive support inside S. Assume r>0 and r W(t) ≤ the sum of W(3t+b-a) over the nine ordered digit pairs for every integer t. There is a probability on SignedPath(k,s,S) whose mass on every length-n labelled cylinder is at most (B/W(s))·r^(-n).")),
                    Paragraph(Text("At a positive-weight state, assign each labelled edge probability proportional to the weight of its signed successor. The lower row inequality makes the denominator at least r W(t). The one-step bound telescopes to W(t_n)/W(s)·r^(-n). The finite history recursion for the Ionescu–Tulcea law proves this for actual finite-prefix events. With probability one all visited states have positive weight. Restrict to the full-measure event and map its labels to actual signed paths. On a positive Perron block the row inequality is an equality."))),
                DescribeRole.Theorem))));
}
