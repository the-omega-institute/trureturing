using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class HurwitzMirrorDiscriminantDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The short-root discriminant determines when quaternion conjugation preserves the Hurwitz orbit.",
        H("The mirror locus of the native Hurwitz action"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("native-conservation"),
                DeclarationHandle.Create(Module + ".native_word_preserves"),
                H("Native gate words preserve the short-root discriminant"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Left multiplication by each signed Hurwitz unit preserves the degree-twelve product. Conjugation negates that product, so the corresponding right multiplications also preserve it. Induction extends the identity to a native gate word."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mirror-locus"),
                DeclarationHandle.Create(Module + ".mirror_orbit_iff"),
                H("The mirror has the same orbit exactly on a short-root hyperplane"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Orbit invariance and the sign under conjugation force the discriminant to vanish at any coincidence. If it vanishes, one Hurwitz reference line is orthogonal to the input. Reflection across that hyperplane fixes the input and is conjugation followed by the specified bilateral action."))),
                DescribeRole.Theorem))));
}
