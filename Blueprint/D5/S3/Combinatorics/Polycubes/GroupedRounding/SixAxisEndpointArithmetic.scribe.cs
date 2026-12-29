using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SixAxisEndpointArithmeticDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Endpoint inequalities certify a constant floor gap on a residue progression.",
        H("Endpoint certificates for absolute pair prices"),
        Blocks(
            Paragraph(Text("Each pair class has an affine price. With at most five regular axes and two parity corrections, its integer constant term lies between minus seven and zero. At radius seven or higher, the lexicographically least slope and constant term give a least price.")),
            Paragraph(Text("Along a progression with step four, the clipped real and integer bounds are affine. Two endpoints suffice to certify a common active real bound and a common attaining grid layer. An upper bound in each grid layer excludes every higher integer score. The floor gap stays constant when the half-grid optimum has an integral slope per step and twice the real optimum grows at four times that slope.")))));
}
