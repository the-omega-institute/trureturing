using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Information.GramGeometry;

internal sealed class QuaternionProductFactorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The coordinate matrix of real quaternion multiplication and its rectangular restrictions.",
        H("Quaternion product factors"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("factor-norm"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.factor_norm"),
                H("Rectangular restrictions preserve the product norm"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Use the standard coordinates along 1, i, j and k. Restrict the two inputs to " +
                    "their initial coordinate subspaces of dimensions m and n, each at most four. " +
                    "The coefficient matrix sends the product vector to the four coordinates " +
                    "of the quaternion product. Its squared output norm is the product of the " +
                    "squared input norms, including when one dimension is zero. Zero extension " +
                    "preserves each input squared norm and quaternion norm squared is multiplicative."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("right-slice-coisometry"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/Information/GramGeometry/QuaternionProductFactor.rightSlice_coisometry"),
                H("A standard right basis unit gives orthonormal output rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "With all four left coordinates, right multiplication by any of the " +
                    "four standard quaternion basis units gives a matrix whose product with " +
                    "its transpose is the four-dimensional identity. This gives the four-left-coordinate " +
                    "row Gram contribution and reduces the three-left-coordinate contribution " +
                    "to the removal of its last column."))),
                DescribeRole.Theorem)),
        []));
}
