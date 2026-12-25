using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class FiveRowRadiusSpectrumDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Module = Directory + "FiveRowRadiusSpectrum";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The rectangular example attaining the five-row bound has an exact radius spectrum.",
        H("Radius Spectrum of the Sharp Five-Row Rectangle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-rectangle-optima"),
                DeclarationHandle.Create(Module + ".original_rectangle_optima"),
                H("The real and original-grid optima"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Take five left margins equal to one, right margins (2,2,2,3,4), and distance ten. The real optimum at a maximizing extreme point is two thirds of the radius, with value minus one at radius one. At even radii the original-grid optimum is twice the floor of one third of the radius. At odd radii 6n+1, 6n+3, and 6n+5 with n natural, the original-grid optima are 4n-1, 4n+1, and 4n+1, respectively.")),
                    Paragraph(Text("Exact membership compression transfers original-grid score thresholds to five parity coordinates. A weighted combination of the five row inequalities gives the real upper bound. At radius 6n+5, a proposed higher odd score would force the sum of the light coordinates to equal the heavier coordinate and contradict the individual light-coordinate bounds.")),
                    Paragraph(Text(
                        "The grid spectrum also determines the exact width shift in the wall-free "
                        + "whole-block source model of [Quantum Geometry §38.48.2]"
                        + "(https://github.com/the-omega-institute/trureturing-books/blob/"
                        + "bf8cca94eedc77f7385283255eaabf206737c38d/books/quantum-geometry/en/"
                        + "ch38-s48-fractal-isomorphic-hierarchy-and-1to2-spatiotemporal-renormalization.md#L202). "
                        + "The distance ten is the nearest coarse Manhattan distance from the target "
                        + "to an admissible source family. Let F be the minimum tick at which such a family "
                        + "can fill the entire target. At width r+1, the frozen least-tick grid identity gives "
                        + "twice F equal to fifteen times r plus twenty plus the original-grid score. "
                        + "The score increases by four when r increases by six, including at radius zero. "
                        + "Thus F increases by forty-seven from every positive width under that shift.")),
                    Paragraph(Text(
                        "If a positive width shift q gives an integer gain c at every width beyond a positive cutoff, "
                        + "compare six q-shifts with q six-shifts from any width in the tail. Their common endpoint "
                        + "gives six times c equal to forty-seven times q. Coprimality forces q to be a multiple of six. "
                        + "Conversely, iteration of the six-width recurrence gives the required gain for each such multiple "
                        + "already from width one. The affine shift certificate expresses the same comparison and propagation "
                        + "for general natural-valued fill times."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("original-rectangle-loss"),
                DeclarationHandle.Create(Module + ".original_rectangle_loss"),
                H("Six residue classes of rounding loss"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For the same rectangle, subtracting the original-grid optimum from the real optimum gives zero, five thirds, four thirds, one, two thirds, and seven thirds in residue order modulo six. Radius one has loss zero. Every radius congruent to five modulo six therefore attains the general five-row upper bound."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowSharpness")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowSharpRounding")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FiveRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "FourRowEvenRadius")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ComplementaryFillShift")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "OptimalFillShiftCertificate"))
        ]));
}
