using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AffineChannelCoefficientsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The affine coefficient representation yields different trace-preserving behavior over integers and rationals.",
        H("Trace preservation in the affine coefficient image"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("affine-integral-trace-preserving"),
                DeclarationHandle.Create(Gid + ".affineIntegral_tracePreserving"),
                H("An integral family has a single signed permutation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each forward affine map has exactly one unit entry in each input column. "
                    + "An integral affine sum therefore has one common column total. Applying the "
                    + "integral trace-preservation criterion forces all other members of the "
                    + "family to be zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-involution-projector-pair"),
                DeclarationHandle.Create(Gid + ".affine_involution_projector_pair"),
                H("An affine involution gives a trace-preserving rational pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Composing the affine map with itself gives the identity, so its forward matrix "
                    + "squares to the identity and equals its transpose. Half the sum and half the difference "
                    + "of the identity and that matrix give a trace-preserving pair by expanding the squares."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("constant-affine-not-trace-preserving"),
                DeclarationHandle.Create(Gid + ".constant_affine_not_trace_preserving"),
                H("A constant affine matrix fails single-operator trace preservation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each basis column is the same unit vector labelled by the constant output. "
                    + "The Gram matrix therefore has a one in every entry, including off-diagonal "
                    + "entries where the identity matrix has zero. This applies to the encoded reset 42."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("affine-involution-projectors-in-image"),
                DeclarationHandle.Create(Gid + ".affine_involution_projectors_in_image"),
                H("The two rational affine projectors are orthogonal and belong to the image"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The representation contains the identity and the matrix of every affine "
                    + "map, hence both rational half-sums are in its range. The involution matrix "
                    + "squares to the identity. Expanding both products and using this equality "
                    + "shows that the half-sums are idempotent and multiply to zero in either order."))),
                DescribeRole.Theorem))));
}
