using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analysis;

internal sealed class MixedDerivativePairingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Separately compensated smooth product tests determine the mixed differences of a continuous kernel.",
        H("Continuous kernel recovery"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mixed-difference-from-zero-mass-tests"),
                DeclarationHandle.Create("D5/S3/Analysis/MixedDerivativePairing.mixed_difference_eq_zero_of_zero_mass_pairing"),
                H("Smooth zero-mass tests determine mixed differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Let a continuous real kernel on a closed rectangle have zero integral against every product of two smooth compactly supported zero-mass functions, one in each open coordinate interval. Then every mixed difference of four kernel values is zero, including differences with anchors on the boundary. In particular, a horizontal and a vertical anchor line determine the kernel.")),
                    Paragraph(Text("Choose two smooth bumps of integral one in each variable. The difference in each variable has zero mass. Expanding the product gives one average of the kernel at each corner with alternating signs. Continuity makes all four averages arbitrarily close to their sampled values. The zero mixed difference extends to the boundary by continuity.")),
                    Paragraph(Text("In the single-event radiation reconstruction, compact conformal metric probes give compensated tests on the cone. After the known radial weights have been absorbed into the kernel, vertex values fix the anchor terms. [Trace reconstruction experiment](https://github.com/the-omega-institute/trureturing-experiments/pull/3320) · [Compact metric Wick reconstruction](https://github.com/the-omega-institute/trureturing-experiments/pull/3315)"))),
                DescribeRole.Theorem)
        ), []));
}
