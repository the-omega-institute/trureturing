using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class AffineFitBlockDesignDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/FiniteGeometry/AffineFitBlockDesign.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A global failure of scalar affine fitting yields a lower bound on the number of failing indexed blocks. The bound is sharp for balanced triples in four-element blocks.",
        H("Affine Fit Failures in Triple Designs"),
        Blocks(
            Describe.Lean(DescribeId.Create("affine-fit-design-fits"),
                DeclarationHandle.Create(Owner + "Fits"), H("Affine fit"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two columns have field-valued entries on the same rows. A fit is a single slope and intercept on the specified subset. The slope may be zero and first coordinates may repeat."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-fit-design-incidence"),
                DeclarationHandle.Create(Owner + "incidence"), H("Indexed block incidences"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Count each block index whose block contains the specified subset. Distinct indices may have equal blocks."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-fit-design-failures"),
                DeclarationHandle.Create(Owner + "failures"), H("Failing blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each block is tested using its own slope and intercept. Count an index if there is no fit on its block."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("affine-fit-design-failure-bound"),
                DeclarationHandle.Create(Owner + "failure_bound"), H("Lower bound from triple coverage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("With at least three rows and no full-table fit, choose three nonempty row classes for which every transversal triple fails. If two rows with equal first coordinate have different second coordinates, use those two singleton classes and the remaining rows. Otherwise, choose two points with different first coordinates and the line through them. Use all rows at the first point, all other rows on the line, and the rows off the line.")),
                    Paragraph(Text("For at least three rows, the product of the class sizes is at least the total size minus two. Each transversal belongs to at least as many indexed blocks as the given triple multiplicity. Any block containing such a triple fails, so the size cap is needed on failing blocks only. Each of those blocks contains at most two transversal triples. Coverage is needed on failing triples only. Counting the incidences in both orders gives the bound. The bound is zero for fewer than three rows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("affine-fit-design-failure-attainment"),
                DeclarationHandle.Create(Owner + "failure_attainment"), H("Attainment under exact balance at the marked pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose two distinct rows and assign them first coordinate zero and unequal second coordinates zero and one. Give all others first coordinate one and second coordinate zero. An indexed block fails precisely when it contains both chosen rows. The slope and intercept can fit the remaining data of any other block.")),
                    Paragraph(Text("Count incidences of triples formed from the distinguished pair and a third distinct row. Exact triple coverage and block size four are needed only for triples and blocks containing the distinguished pair. This gives exactly twice as many incidences as failing blocks. The construction uses only zero and one as column values and works over every field."))),
                DescribeRole.Theorem))));
}
