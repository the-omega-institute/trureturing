using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class Klein64ClosedFamiliesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonzero rational space of symmetric payload matrices is closed under squaring and "
        + "stable under dephasing in the three vertex frames exactly when it is cut out by one "
        + "partition of the frame vectors in each vertex frame and that family is closed under squaring.",
        H("Closed linear families of the two-sheet beat"),
        Blocks(
            Paragraph(Text(
                "The three vertex frames are the axis frame and the two half-integer frames of the "
                + "24-cell, each written as four orthonormal rational vectors. For a relation r_a on "
                + "the vectors of each frame a, the family of r is the set of symmetric rational "
                + "four-by-four matrices whose diagonal in frame a takes equal values on related "
                + "vectors. The setting is Quantum Geometry, Appendix J.5.3.")),
            Describe.Lean(
                DescribeId.Create("closed-family-iff"),
                DeclarationHandle.Create(Module + "closed_family_iff"),
                H("Classification of closed linear families"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a rational retention c ≠ 1. A subspace U of rational four-by-four matrices "
                        + "consists of symmetric matrices, is nonzero, is closed under squaring and is "
                        + "stable under dephasing with retention c in each vertex frame exactly when "
                        + "U is the family of an equivalence relation on each frame and that family is "
                        + "closed under squaring.")),
                    Paragraph(Text(
                        "Dephasing with c ≠ 1 splits U into its trace part and its three frame "
                        + "projections, because distinct vertex frames are mutually unbiased. Closure "
                        + "under squaring then makes the diagonal part in each frame a unital algebra "
                        + "of rational functions on four points, and every such algebra consists of the "
                        + "functions constant on the blocks of a partition.")),
                    Paragraph(Text(
                        "The span of I and P + P′ for two matrices of the square in different rows and "
                        + "columns is closed under squaring but not under dephasing, so the stability "
                        + "condition cannot be dropped."))),
                DescribeRole.Theorem))));
}
