using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuantumBounds.Designs;

internal sealed class FourObservableCompressionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/QuantumBounds/Designs/FourObservableCompression.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two leading rotation speeds determine the determinant range on real four-planes.",
        H("Sharp Four-Dimensional Skew Compression"),
        Blocks(
            Describe.Lean(
            DescribeId.Create("sharp-four-dimensional-skew-compression-range"),
            DeclarationHandle.Create(Owner + "sharp_compression_range"),
            H("The exact attained range"),
            StatementSource.FromLean(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("The leading orthogonal planes have nonnegative speeds a and b "
                    + "with b at most a. The full operator has norm at most a, and its restriction "
                    + "to the orthogonal complement of the chosen first plane has norm at most b.")),
                Paragraph(Text("The compressed speeds are at most a and b respectively. "
                    + "For the second bound, use a unit vector in the four-plane orthogonal "
                    + "to both basis vectors of the first ambient plane.")),
                Paragraph(Text("Below dimension four there is no orthonormal four-frame. "
                    + "In dimension four every frame spans the ambient space, giving the "
                    + "single value a squared times b squared. In larger dimension, rotate "
                    + "one vector of the second plane toward an orthogonal unit vector. "
                    + "Multiplying that vector's original component by t multiplies the "
                    + "determinant by t squared. The endpoint and every intermediate value "
                    + "are attained, including when the interval is the singleton zero."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("four-dimensional-skew-compression-positive-maximum"),
                DeclarationHandle.Create(Owner + "compression_maximum_iff"),
                H("Equality at a positive maximum"),
                StatementSource.FromLean(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At a positive maximum the compressed speeds equal the "
                    + "two leading speeds. On each of the four block vectors the projected "
                    + "and ambient norms agree, so its image under the skew operator stays "
                    + "in the four-plane. Conversely, an orthogonal frame carrying the two "
                    + "ambient blocks gives the maximal determinant."))),
                DescribeRole.Theorem))));
}
