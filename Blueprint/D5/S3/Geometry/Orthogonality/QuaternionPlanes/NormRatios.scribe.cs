using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Orthogonality.QuaternionPlanes;

internal sealed class QuaternionPlaneNormRatiosDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/Orthogonality/QuaternionPlanes/NormRatios.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An obstruction to realizing three norm-ratio square classes in a rational quaternion plane.",
        H("Rational Quaternion Plane Norm Ratios"),
        Blocks(
            Describe.Lean(DescribeId.Create("hamilton-norm-ratio-class"),
                DeclarationHandle.Create(Owner + "HasNormRatio"), H("Norm-ratio square class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A rational multiplier is realized modulo squares when the squared norms of two nonzero members of the subspace have that ratio up to a nonzero rational square."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("hamilton-norm-ratio-dimension-obstruction"),
                DeclarationHandle.Create(Owner + "finrank_ge_three_of_norm_ratios"), H("Dimension obstruction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PrimeForms/traversogianini2026threesquares")),
                Blocks(Paragraph(Text("If a rational Hamilton quaternion subspace realizes the norm-ratio square classes of two, three and five, its dimension is at least three. The realizing pair can differ for each multiplier.")),
                    Paragraph(Text("In dimension at most two, each realized multiplier scales the norm square of every member by the ternary closure operation and a rational rescaling. Pair those scaled members with a nonzero orthogonal quaternion to obtain three-square representations. Clear the starting rational denominator by a square. A power of two adjusts the parity of the two-adic valuation, and the products of three and five cover the odd residues modulo eight. The resulting member gives a three-square representation of an integer in the forbidden Legendre class."))),
                DescribeRole.Theorem))));
}
