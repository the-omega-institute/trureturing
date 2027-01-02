using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Entanglement.HolographicCone.RealContractionMaps;

internal sealed class FarkasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas",
            "Finite affine Farkas alternatives over ordered fields.", "finite-mathematical-argument"),
        H("Farkas"),
        Blocks(
            Paragraph(Text("The finite affine Farkas alternative over a linearly ordered field follows from D5.S3.Analytic.Convexity.FarkasAlternative.almost_farkas_bartl by adjoining one homogeneous coordinate.")),
            Describe.Lean(
                DescribeId.Create("entry0"),
                DeclarationHandle.Create("D5/S3/Quantum/Entanglement/HolographicCone/RealContractionMaps/Farkas.farkas"),
                H("farkas"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/Analytic/dvorak2024duality")),
                Blocks(Paragraph(Text("For finite variable and row types over a linearly ordered field, suppose every row obeys the stated affine scaling identity. Write each row as a linear part plus its value at zero, and homogenize it on the product of the variable space with the scalar field. Apply almost_farkas_bartl to the negatives of these homogeneous rows and the negative homogeneous coordinate. Nonnegative multipliers representing that coordinate give a weighted affine row sum equal to one. Otherwise the separating vector has positive homogeneous coordinate; division by it yields a variable vector at which every row is nonpositive."))),
                DescribeRole.Theorem))));
}
