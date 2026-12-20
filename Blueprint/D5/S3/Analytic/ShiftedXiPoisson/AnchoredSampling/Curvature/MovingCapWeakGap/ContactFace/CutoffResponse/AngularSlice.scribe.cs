using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse;

internal sealed class AngularSliceDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/AngularSlice";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Angular slices for the fixed-reference cutoff",
        H("Angular slices for the fixed-reference cutoff"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("actual-cutoff-slice-threshold"),
                DeclarationHandle.Create(Module + ".actual_cutoff_slice_threshold"),
                H("A threshold average for an actual angular slice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At depth z, let E be the normalized angle-independent excess and let c and g be the normalized mixed coefficient and separation. Write U=√(g²+4t⁴d²c²), κ=2c²/(U+g), and W=4|c|/U.")),
                    Paragraph(Text("The angular slice volume divided by td is W times the length of the set of u in [0,1] satisfying E−t²κ(1−u²)<b, up to an error bounded by W times 2d²t²(b−E)₊/(U+g). At c=0 the two angular gates coincide."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("actual-cutoff-slice-secant"),
                DeclarationHandle.Create(Module + ".actual_cutoff_slice_secant"),
                H("Paired angular slice comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix one attaining reference and one feasible depth sample. The two real cutoffs use the same shifted angular thresholds. The positive-margin correction has the form W(√(1−α max(m,0))−1), where m is the margin relative to the shared energy and α=2d²t²/(U+g).")),
                    Paragraph(Text("Under the margin and positivity bounds, the difference of normalized angular widths differs from the weighted sublevel increment by at most Wα|b₂−b₁|. The bound includes the zero-mixed slice and cutoffs on opposite sides of zero margin."))),
                DescribeRole.Theorem))));
}
