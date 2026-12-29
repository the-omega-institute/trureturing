using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes.GroupedRounding;

internal sealed class MinimalCoverCutoffDocument : IScribeDocumentDefinition
{
    private const string Grouped = "D5/S3/Combinatorics/Polycubes/GroupedRounding/";
    private const string Module = Grouped + "MinimalCoverCutoff";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite odd-radius cutoff window reduces to inclusion-minimal covers, with a constant singleton branch.",
        H("Minimal covers in the finite cutoff window"),
        Blocks(
            Describe.Lean(DescribeId.Create("cutoff-window-minimal-rows"),
                DeclarationHandle.Create(Module + ".cutoff_window_minimal_rows"),
                H("Antichain covers suffice for the finite window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix an axis count k and a proposed natural cutoff. The right side of the finite-window criterion is unchanged if its cover M is required to be an inclusion antichain. For a given complete bijective listing, retain the inclusion-minimal rows and keep their first-occurrence order.")),
                    Paragraph(Text(
                        "The minimal rows generate every original row, so both covers have the same upward closure and the same natural-threshold representation. The existing real-score transfer equates their real optima. A reachable rectangle realizing their common threshold family supplies one grid threshold problem. Applying the existing rectangular grid compression and grouped optimum correctness to both covers equates their grid optima, hence the floor gaps.")),
                    Paragraph(Text(
                        "The retained order inherits the two-change bounds. If two retained rows differ, the image of the old exceptional pattern or a distinguishing retained membership pattern supplies the new varying exception. If every retained row is the same, the retained listing has one row type and its real and grid optima coincide at the parity-box endpoint, so the floor gap is zero. This branch is why the varying-exception premise is preserved without excluding singleton minimal covers.")),
                    Paragraph(Text(
                        "The equivalence is a reduction of the finite verification domain. It does not determine the least six-axis cutoff or prove any comparison inside the remaining antichain family."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "FiniteOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "RealGeneratingSubcover")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "OneExceptionSubcoverOrder")),
            DocumentEdge.Dependency.Create(GidRef.Create(Grouped + "SmallOddRadiusOnset")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Polycubes/MembershipParityFill"))
        ]));
}
