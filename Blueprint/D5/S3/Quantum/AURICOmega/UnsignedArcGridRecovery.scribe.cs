using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class UnsignedArcGridRecoveryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/UnsignedArcGridRecovery";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An outer comparison and a coherent relative comparison determine positions on an ordered arc grid.",
        H("Recovering an arc grid from two unsigned comparisons"),
        Blocks(
            Describe.Lean(DescribeId.Create("unsigned-arc-endpoint-pair"),
                DeclarationHandle.Create($"{Module}.endpoints_eq_or_swap"),
                H("Two unsigned differences fix an unordered endpoint pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Work on a real convex domain with a strictly increasing and strictly convex primitive. For an interval of positive length, the unsigned coordinate difference gives its length. The unsigned primitive difference gives its secant numerator. Strict convexity increases this numerator as an interval of fixed length moves right, so the observations recover its sorted endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unsigned-arc-ordered-grid"),
                DeclarationHandle.Create($"{Module}.grid_eq_of_comparisons"),
                H("A nonrepeating initial triple orders all recovered pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Assume at least two consecutive intervals, each with distinct endpoints, and assume that the first and third positions differ. The first two recovered endpoint sets share exactly the second position. This orders the first pair and determines the position at each later vertex by propagation. In the zero–π S comparison the primitive is the integral of the positive relative connection coefficient, once the outer and coherent relative measurements have been calibrated as unsigned angle lengths."))),
                DescribeRole.Theorem)
        )));
}
