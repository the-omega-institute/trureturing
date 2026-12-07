using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class LatticeSimplexEhrhartDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.";
    private static readonly LibraryNoteRef BatyrevHofscheier = LibraryNoteRef.Create("D5/L/Convexity/batyrevhofscheier2013lattice");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ehrhart coefficients of a lattice simplex",
        H("Ehrhart coefficients of a lattice simplex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("simplexhull"),
                DeclarationHandle.Create(Owner + "simplexHull"),
                H("simplexHull"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the convex hull of the real casts of the indexed integral vertices."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("liftvertices-zero"),
                DeclarationHandle.Create(Owner + "liftVertices_zero"),
                H("liftVertices_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The lifted vertex matrix has leading row one."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("vertexcombination"),
                DeclarationHandle.Create(Owner + "vertexCombination"),
                H("vertexCombination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The linear map from vertex coefficients to the corresponding combination of the spatial coordinates."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lift-det-ne-zero"),
                DeclarationHandle.Create(Owner + "lift_det_ne_zero"),
                H("lift_det_ne_zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Affine independence implies that a linear dependence of the lifted vertices is zero, giving a nonzero determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dilateequivconeslice"),
                DeclarationHandle.Create(Owner + "dilateEquivConeSlice"),
                H("dilateEquivConeSlice"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Adjoining the level coordinate identifies every dilate lattice point with a cone lattice point of that level. Nonnegative barycentric coefficients sum to the level. The zero dilate is included."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("hstar-simplex-coeff"),
                DeclarationHandle.Create(Owner + "hStar_simplex_coeff"),
                H("hStar_simplex_coeff"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(BatyrevHofscheier),
                Blocks(Paragraph(Text("For affine-independent vertices, coefficient j in the Ehrhart numerator is the number of elements of height j in the torus kernel of the lifted matrix. This is Proposition 2.6 for the lattice simplex."))),
                DescribeRole.Theorem))));
}
