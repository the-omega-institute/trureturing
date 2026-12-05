using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class Klein64ClosedFamiliesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every squaring-closed family cut out by relations on the three vertex frames is a nonzero "
        + "rational space of symmetric payload matrices that is closed under squaring and stable under "
        + "dephasing in each vertex frame, for every retention. For a retention other than 1 every "
        + "such space is the family of one partition of each vertex frame, and the partitions are unique.",
        H("Closed linear families of the two-sheet beat"),
        Blocks(
            Paragraph(Text(
                "The three vertex frames are the axis frame and the two half-integer frames of the "
                + "24-cell, each written as four orthonormal rational vectors. For a relation r_a on "
                + "the vectors of each frame a, the family of r is the set of symmetric rational "
                + "four-by-four matrices whose diagonal in frame a takes equal values on related "
                + "vectors. All matrices and retentions are rational. The setting is Quantum Geometry, "
                + "Appendix J.5.3.")),
            Describe.Lean(
                DescribeId.Create("closed-family-iff"),
                DeclarationHandle.Create(Module + "closed_family_iff"),
                H("Classification of closed linear families"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let c be a rational retention and U a subspace of rational four-by-four "
                        + "matrices. If U is the family of some relations on the three frames and that "
                        + "family is closed under squaring, then U consists of symmetric matrices, is "
                        + "nonzero, is closed under squaring and is stable under dephasing with retention "
                        + "c in each vertex frame. This direction holds for every c, including c = 1.")),
                    Paragraph(Text(
                        "Conversely, if c ≠ 1 and U consists of symmetric matrices, is nonzero, is "
                        + "closed under squaring and is stable under dephasing with retention c in each "
                        + "vertex frame, then there is exactly one choice of an equivalence relation on "
                        + "each frame whose family is U and is closed under squaring.")),
                    Paragraph(Text(
                        "Dephasing with c ≠ 1 splits U into its trace part and its three frame "
                        + "projections, because distinct vertex frames are mutually unbiased. Closure "
                        + "under squaring then makes the diagonal part in each frame a unital algebra "
                        + "of rational functions on four points, and every such algebra consists of the "
                        + "functions constant on the blocks of a partition.")),
                    Paragraph(Text(
                        "The relations are unique because the indicator of one block of a frame, "
                        + "placed on the diagonal of that frame, lies in the family: distinct vertex "
                        + "frames are unbiased, so its diagonal in the other two frames is constant.")),
                    Paragraph(Text(
                        "None of the hypotheses of the converse can be dropped. At c = 1 dephasing is "
                        + "the identity, and the span of I and P_{00} + P_{11} is symmetric, nonzero, "
                        + "closed under squaring and stable, but it is not a squaring-closed family: "
                        + "dephasing with retention 0 in the axis frame sends P_{00} + P_{11} to P_{00}, "
                        + "which lies outside the span. Without symmetry, the span of I and the left multiplication "
                        + "L_i by the unit i squares into itself because L_i² = −I and is stable because "
                        + "dephasing multiplies L_i by c, but it contains a nonsymmetric matrix. The zero "
                        + "space satisfies every other hypothesis, but every family contains I.")),
                    Paragraph(Text(
                        "The converse assumes closure under squaring and stability under the linear "
                        + "frame dephasings, not invariance under the nonlinear step that squares and "
                        + "divides by the trace. All statements are over the rationals."))),
                DescribeRole.Theorem))));
}
