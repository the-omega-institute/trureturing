using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.SheetBeat;

internal sealed class Klein64ClosedFamiliesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/SheetBeat/Klein64ClosedFamilies.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every family cut out by relations on the three vertex frames is a rational space of "
        + "symmetric payload matrices that contains the identity and is stable under dephasing in each "
        + "vertex frame, for every retention. A nonzero symmetric space closed under squaring and stable under dephasing in two "
        + "distinct vertex frames, each with a retention other than 1, is the family of one partition of "
        + "each vertex frame, and the partitions are unique.",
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
                        "For arbitrary relations r on the three frames and every rational retention c, "
                        + "the family of r consists of symmetric matrices, contains the identity I, and is "
                        + "stable under dephasing with retention c in each vertex frame; in particular it "
                        + "is nonzero. This direction holds for every "
                        + "c, including c = 1, and needs neither that the relations are equivalence "
                        + "relations nor that the family is closed under squaring.")),
                    Paragraph(Text(
                        "Conversely, let U be a subspace of rational four-by-four matrices, let a ≠ b be "
                        + "two vertex frames and let c_a ≠ 1 and c_b ≠ 1 be rational retentions. U "
                        + "consists of symmetric matrices, is nonzero, is closed under squaring, is stable "
                        + "under dephasing with retention c_a in frame a and is stable under dephasing "
                        + "with retention c_b in frame b exactly when there is one and only one choice of "
                        + "an equivalence relation on each frame whose family is U and is closed under "
                        + "squaring. Such a U is then stable in the third frame and for every retention.")),
                    Paragraph(Text(
                        "Dephasing in a frame with a retention other than 1 keeps the projection onto "
                        + "that frame: by the expansion of the dephasing, the projection is a combination "
                        + "of the matrix and its dephased image. The frames are mutually unbiased, so "
                        + "projecting the square Y² of a nonzero symmetric Y in U onto frame a and then "
                        + "onto frame b leaves tr(Y²) I/4 with tr(Y²) > 0, and I lies in U. The expansion "
                        + "of a symmetric matrix as the sum of its three frame projections minus twice its "
                        + "trace part then gives the projection onto the third frame. Closure under "
                        + "squaring makes the diagonal part in each frame a unital algebra of rational "
                        + "functions on four points, and every such algebra consists of the functions "
                        + "constant on the blocks of a partition.")),
                    Paragraph(Text(
                        "The relations are unique because the indicator of one block of a frame, "
                        + "placed on the diagonal of that frame, lies in the family: distinct vertex "
                        + "frames are unbiased, so its diagonal in the other two frames is constant. "
                        + "Uniqueness needs the requirement that the relations are equivalence relations: "
                        + "the empty relation and equality on every frame give the same family, the space "
                        + "of all symmetric matrices, which is closed under squaring.")),
                    Paragraph(Text(
                        "None of the hypotheses of the converse can be dropped. Stability in one frame is "
                        + "not enough: the span of I, P_{00} and P_{10} + P_{20} is symmetric, nonzero, "
                        + "closed under squaring and stable under dephasing in the axis frame for every "
                        + "retention, but it is not a squaring-closed family. Closure under squaring is "
                        + "needed: the span of I and P_{00} + P_{01} is symmetric, nonzero and stable in "
                        + "all three frames for every retention, but it is no family, since "
                        + "(P_{00} + P_{01})² = 2 I + 2 P_{02} lies outside it. Stability is needed: the "
                        + "span of I and P_{00} + P_{11} is symmetric, nonzero and closed under squaring, "
                        + "but it is no family, because every family is stable under dephasing with "
                        + "retention 0 in the axis frame and this sends P_{00} + P_{11} to P_{00}, "
                        + "outside the span. The same span shows that the retentions must differ from 1: "
                        + "at retention 1 dephasing is the identity, so the span is stable in every frame. "
                        + "Each of the two retention conditions is needed on its own: with only one "
                        + "retention equal to 1, the condition in that frame is void, and the span of I, "
                        + "P_{00} and P_{10} + P_{20} above, taken with the axis frame as the other frame, "
                        + "shows that the conclusion fails. "
                        + "Without symmetry, the span of I and the left multiplication L_i by the unit i "
                        + "squares into itself because L_i² = −I and is stable because dephasing "
                        + "multiplies L_i by the retention, but it contains a nonsymmetric matrix. The "
                        + "zero space satisfies every other hypothesis, but by the first part every family "
                        + "contains I.")),
                    Paragraph(Text(
                        "The converse assumes closure under squaring and stability under the linear "
                        + "frame dephasings, not invariance under the nonlinear step that squares and "
                        + "divides by the trace. All statements are over the rationals."))),
                DescribeRole.Theorem))));
}
