using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.VertexAlgebra.HalfFock;

internal sealed class LatticeHalfFockOrthogonalChargeActionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/VertexAlgebra/HalfFock/LatticeHalfFockOrthogonalChargeAction.";
    private static readonly LibraryNoteRef Background =
        LibraryNoteRef.Create("D5/L/VertexAlgebra/bakalovkac2004lattice");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The native charge-pair action on one oscillator and the actual twisted ground.",
        H("Charge transport on orthogonal oscillators"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("orthogonal-charge-pair-coefficient"),
                DeclarationHandle.Create(Prefix + "correctedField_charge_pair_orthogonal_one_oscillator"),
                H("The charge pair acts on the ground of an orthogonal oscillator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Background),
                Blocks(
                    Paragraph(Text("Let D be a lattice datum with unit Gram determinant, and let "
                        + "charge be any lattice charge. At any oscillator frequency j, form the linear "
                        + "combination P of the variables X(i,j) with complex coefficients c(i). "
                        + "Suppose the sum of c(i) times the Gram pairing of charge with the i-th "
                        + "unit charge is zero. For every actual ground vector g, the raw coefficient "
                        + "at exponent -chargeNorm D charge of the corrected field of the sum of "
                        + "the two vacuum sources at charge and -charge sends P tensor g to "
                        + "P tensor groundAction D hu charge g scaled by 2 * chargeScalar D charge.")),
                    Paragraph(Text("The single-variable coefficient identity makes the correction "
                        + "term linear in the Gram pairing. Summing over colors kills that term and "
                        + "leaves multiplication by P applied to the vacuum coefficient. At the "
                        + "specified exponent the creation coefficient is one. The opposite charge "
                        + "has the same norm, scalar, and ground action, so the two terms add. "
                        + "The sum counts both source terms also at zero charge."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("orthogonal-charge-transport-in-stable-submodule"),
                DeclarationHandle.Create(Prefix + "groundAction_mem_of_fixedParitySlice_stable"),
                H("Fixed-mode stability gives ground transport on an orthogonal oscillator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Background),
                Blocks(
                    Paragraph(Text("Let S be a complex submodule of the actual negative-parity "
                        + "space stable under all fixed-source integer modes. With D, hu, charge, "
                        + "j, c, and the orthogonal P as above, suppose x belongs to S and has "
                        + "underlying tensor P tensor g. Then P tensor groundAction D hu charge g "
                        + "belongs to the image of S under the inclusion into the actual tensor "
                        + "module.")),
                    Paragraph(Text("The involution exchanges the vacuum sources at opposite charges, "
                        + "so their sum is fixed. The charge norm is even, and the integer mode "
                        + "chargeNorm D charge / 2 - 1 has raw exponent -chargeNorm D charge. "
                        + "Apply that fixed mode to x and divide by the nonzero coefficient scalar."))),
                DescribeRole.Theorem))));
}
