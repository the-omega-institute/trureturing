using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class SmallOddRadiusOnsetDocument : IScribeDocumentDefinition
{
    private const string Directory = "D5/S3/Combinatorics/Polycubes/";
    private const string Grouped = Directory + "GroupedRounding/";
    private const string Module = Grouped + "SmallOddRadiusOnset";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For at most three bilateral axes, the least uniform odd-radius cutoff is zero.",
        H("The uniform odd-radius cutoff for at most three axes"),
        Blocks(
            Describe.Lean(DescribeId.Create("small-axis-physical-cutoff-zero"),
                DeclarationHandle.Create(Module + ".physical_cutoff_isLeast_iff_eq_zero"),
                H("Zero is the least uniform cutoff for at most three bilateral axes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The uniform cutoff compares the physical floor discrepancy at odd starting radius r and at r+4 for all eligible complete cover listings. For k at most three, a natural cutoff is the least such cutoff exactly when it is zero.")),
                    Paragraph(Text("Keep the original groups and their label intervals. Every cover row contains an inclusion-minimal row from the same cover. Group labels are nonnegative, so the contained row gives a score no larger than the original row. The minimal rows therefore impose all the necessary score bounds on that same label box.")),
                    Paragraph(Text("The inclusion-minimal rows form an antichain of subsets of k axes. Sperner's theorem bounds its size by the middle binomial coefficient, which is at most three in this range. The signed parity rounding theorem loses at most one score unit on these rows. The same bound holds on every original row. Grid witnesses are feasible in the real box, so the floor of half the real-minus-grid score difference is zero.")),
                    Paragraph(Text("The finite cutoff criterion transfers this equality to the physical discrepancy. The result leaves the least uniform cutoff for general axis count open."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OddRadiusOneExceptionEventual")),
            DocumentEdge.Dependency.Create(GidRef.Create(Directory + "ParityScoreRounding"))
        ]));
}
