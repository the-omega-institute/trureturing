using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.Comparison;

internal sealed class SectorProjectionBoundsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/Algebra/Comparison/SectorProjectionBounds.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent orthogonal projections on finitely many real or complex sectors give exact extrema for two projected square norms.",
        H("Sharp projection bounds in orthogonal sectors"),
        Blocks(
            Describe.Lean(DescribeId.Create("projectable"),
                DeclarationHandle.Create(Owner + "Projectable"), H("Projectable subspace"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The subspace carries an orthogonal projection. Neither the ambient space nor the subspace needs finite dimension when that projection is available."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("projection-mass"),
                DeclarationHandle.Create(Owner + "mass"), H("Captured mass"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Captured mass is the square of the norm after orthogonal projection."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-mass-maximum"),
                DeclarationHandle.Create(Owner + "zero_mass_maximum"), H("Maximum with zero mass for the first vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("If the first vector has zero captured mass, every sector projection kills its first component. The second component can therefore be replaced by its residual after removing its part along the first. A projection cannot increase this residual's norm, and projection onto the orthogonal complement of the first component attains the residual norm.")),
                    Paragraph(Text("The overall maximum sums those squared residual norms. A zero first component contributes the whole squared norm of the second, and an empty index contributes zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("signed-gap-maximum"),
                DeclarationHandle.Create(Owner + "gap_maximum"), H("Maximum signed mass difference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/Quantum/watrous2018theory")),
                Blocks(
                    Paragraph(Text("In a sector let A and B be the two square norms and let C be the modulus of their inner product. Add the square root of (A plus B) squared minus four times C squared to B minus A, then divide the result by two. This is the maximum of the second captured mass minus the first. Independent projections attain the sum of these maxima.")),
                    Paragraph(Text("Adjust the phase of the second vector to make the overlap real. The square-norm difference after projection can then be written using a reflection applied to the sum of the vectors and paired with their difference. Cauchy–Schwarz bounds this pairing. Reflect across the span of the bisector sum to send the vector sum to a positive multiple of the difference. The bisector is formed from two equal-norm vectors and its span may be the zero subspace. When the original sum or difference vanishes the cross term is already zero.")),
                    Paragraph(Text("Taking the larger of the two signed maxima obtained by exchanging the vectors gives the absolute maximum. For equal sector square norms A and B the two maxima agree and the individual summand is the square root of A squared minus C squared. The finite-dimensional two-state trace-norm variational principle is classical (Watrous, Theorem 3.4)."))),
                DescribeRole.Theorem)),
        []));
}
