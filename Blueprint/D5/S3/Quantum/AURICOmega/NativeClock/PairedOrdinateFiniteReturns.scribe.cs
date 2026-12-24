using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.NativeClock;

internal sealed class PairedOrdinateFiniteReturnsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/NativeClock/PairedOrdinateFiniteReturns";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Zeros/omegainstitute2026pairedordinatereturns");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite paired-ordinate returns and inertia",
        H("Finite paired-ordinate returns and inertia"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("certified-physical-octants"),
                DeclarationHandle.Create(Owner + ".observed_table_certified"),
                H("Fixed octant labels throughout each ordinate enclosure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Both prime-clock bins are fixed throughout each source row's full error interval. Common reflection sends both labels to their reversed labels."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("certified-signed-histogram"),
                DeclarationHandle.Create(Owner + ".physical_histogram_matches_certificate"),
                H("Certified signed octant histogram"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The signed histogram computed from any choices of ordinates inside the certified enclosures agrees with the certificate, counting both common reflection signs of the first 10,000 records."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("left-rotation-inertia"),
                DeclarationHandle.Create(Owner + ".left_histogram_negative_count"),
                H("Negative inertia of the left block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The averaged left rotation has one strictly negative eigenvalue."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("right-rotation-inertia"),
                DeclarationHandle.Create(Owner + ".right_histogram_negative_count"),
                H("Negative inertia of the right block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The averaged right rotation has one strictly negative eigenvalue."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("joint-rotation-inertia"),
                DeclarationHandle.Create(Owner + ".joint_histogram_negative_count"),
                H("Negative inertia of the joint block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The averaged joint rotation has four strictly negative eigenvalues."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-independent-gate-returns"),
                DeclarationHandle.Create(Owner + ".finite_return_values"),
                H("Exact finite return differences"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Draw uniformly from the first 10,000 positive ordinate records within their certified enclosures. Apply a fair common reflection to the two clock labels of each draw, so all 20,000 signed records have equal probability. For two independent draws with replacement, the Bell return increases by 522973/400000000 over the one-draw return. The averaged real-ray return increases by 341/60000000."))),
                DescribeRole.Theorem))));
}
