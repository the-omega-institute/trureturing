using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Geometry.Ehrhart;

internal sealed class LatticeSimplexVolumeDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Normalized volume of a lattice simplex",
        H("Normalized volume of a lattice simplex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("standardpoints"),
                DeclarationHandle.Create(Owner + "standardPoints"),
                H("standardPoints"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use zero and the d standard unit vectors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("standardlatticesimplex"),
                DeclarationHandle.Create(Owner + "standardLatticeSimplex"),
                H("standardLatticeSimplex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Take the convex hull of zero and the standard unit vectors."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalizedvolume"),
                DeclarationHandle.Create(Owner + "normalizedVolume"),
                H("normalizedVolume"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Divide real Lebesgue volume by the positive volume of the standard lattice simplex in the same dimension."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("edgematrix"),
                DeclarationHandle.Create(Owner + "edgeMatrix"),
                H("edgeMatrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the differences from the first vertex to the other vertices as columns."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("normalizedvolume-simplex"),
                DeclarationHandle.Create(Owner + "normalizedVolume_simplex"),
                H("normalizedVolume_simplex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The normalized volume of the hull of d plus one integral points equals the absolute determinant of the lifted vertex matrix. Translation and linear change of variables give the absolute edge determinant, equal to the absolute lifted determinant."))),
                DescribeRole.Theorem))));
}
