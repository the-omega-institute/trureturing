using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames;

internal sealed class RebitTomographyDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Real local product statistics and a normalized-square Klein64 beat.",
        H("A hidden real correlation can change the next single-site readout"),
        Blocks(
            Describe.Lean(DescribeId.Create("sharp-third-z-tomography-diameter"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.sharp_third_Z_tomography_diameter"),
                H("The sharp single-site diameter on the maximally mixed product-statistics fiber"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Consider real positive semidefinite trace-one matrices on three rebits "
                        + "whose expectations of every product of symmetric local observables "
                        + "equal those of I/8. The Klein64 beat retains the diagonal, multiplies "
                        + "off-diagonal entries by c, and divides the matrix square by its trace.")),
                    Paragraph(Text(
                        "The absolute output expectation of Z at the third site is at most "
                        + "c²/(2+c²). Two explicit members of the fiber have output expectations "
                        + "that differ by 2c²/(2+c²). The bound and attaining pair hold for every "
                        + "real c. In the retention model c lies between zero and one.")),
                    Paragraph(Text(
                        "Split the input by the third computational bit. Product tests force "
                        + "each four-dimensional diagonal block to be a scalar identity plus a "
                        + "multiple of the tensor of two skew matrices. Positivity bounds both "
                        + "coefficients. In the square, the cross-block contribution is the same "
                        + "in both block traces and increases the normalization."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-of-same-product-statistics"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/RebitTomography.zero_of_same_product_statistics"),
                H("At zero retention the product statistics determine the full next matrix"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Two real matrices with the same expectations of all symmetric local product "
                    + "tests have the same computational diagonal. At zero retention the two "
                    + "normalized squares therefore agree as matrices."))),
                DescribeRole.Theorem)),
        []));
}
