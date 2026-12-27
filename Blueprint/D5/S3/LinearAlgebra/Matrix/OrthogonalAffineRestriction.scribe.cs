using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class OrthogonalAffineRestrictionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/OrthogonalAffineRestriction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A normal-support criterion for identifying a positively oriented affine map from a hyperplane, and its extension to affine spans.",
        H("Identifying affine maps with orthogonal columns"),
        Blocks(
            Describe.Lean(DescribeId.Create("column-orthogonal-admissible"),
                DeclarationHandle.Create(Owner + "Admissible"), H("Affine maps in the class"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a finite coordinate space over a linearly ordered field, the linear matrix has positive determinant and its columns are pairwise orthogonal for the coordinate dot product. The offset is arbitrary."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("column-orthogonal-identifies"),
                DeclarationHandle.Create(Owner + "Identifies"), H("Identification by a set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A set identifies the map when two admissible maps which agree at every point of the set have equal matrices and offsets."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("column-orthogonal-hyperplane"),
                DeclarationHandle.Create(Owner + "hyperplane_identifies_iff"), H("The normal-support threshold"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A hyperplane with nonzero normal identifies exactly when at least three coordinates of its normal are nonzero.")),
                    Paragraph(Text("Agreement on the hyperplane permits only a rank-one change in the matrix. Orthogonality gives one equation for each pair of distinct columns. Three nonzero normal coordinates force the auxiliary vector in these equations to vanish. A remaining nonzero update would reflect the image and reverse orientation. When the normal has one or two nonzero coordinates, explicit updates of the identity give distinct positive-determinant completions."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("column-orthogonal-affine-span"),
                DeclarationHandle.Create(Owner + "affineSpan_identifies_iff"), H("Classification by the affine span"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A nonempty observation set identifies exactly when its affine span is the whole space or a hyperplane with at least three nonzero normal coordinates.")),
                    Paragraph(Text("Agreement extends to the affine span. If its direction has codimension at least two, choose two orthogonal normal directions. The product of the corresponding reflections has positive determinant and fixes every point after translating the affine span to the origin. Together with the identity it gives two different admissible maps with the same observations."))),
                DescribeRole.Theorem)),
        []));
}
