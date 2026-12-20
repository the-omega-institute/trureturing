using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Lorentz;

internal sealed class QuaternionBlochCenterDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Lorentz/QuaternionBlochCenter";

    private static DocumentBlock Theorem(string id, string name, string title, string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "With fixed Pauli coordinates, ordered filters at the Bloch center use the outgoing quotient.",
        H("Ordered quaternion filters at the Bloch center"),
        Blocks(
            Theorem("spin-coords-filter-neg-k", "spinCoords_filter_neg_k", "Fixed-axis spinor intertwiner",
                "For pure imaginary w and every real quaternion q, the spinor coordinates of F with axis −k agree with spinFilter(w) applied to the coordinates of q. Right multiplication by +k represents the complex unit in the basis (−j, 1)."),
            Theorem("outgoing-center", "outgoing_center", "Normalized center of the ordered product",
                "For pure imaginary w₁ and w₂ with c = 1 − w₁w₂ nonzero, the ordered product spinFilter(w₁) spinFilter(w₂) sends the center to 2 xyz(m)/(1 + normSq(m)), where m = (w₁ + w₂)c⁻¹. The w₂ filter acts first."),
            Theorem("outgoing-center-seq", "outgoing_center_seq", "Sequential normalized center",
                "With the same premises, apply the normalized w₂ filter at the center and then the normalized w₁ filter. The output is 2 xyz(m)/(1 + normSq(m)). The trace at the first step is 1 + normSq(w₂)."),
            Paragraph(Text("When both pure imaginary inputs also have squared norm below one, ordered_polar_factor supplies c ≠ 0. This includes the planar input case. The two input Pauli filters are positive definite and the outgoing parameter has squared norm below one.")))));
}
