using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson;

internal sealed class NymanExactGapMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact finite-gap masses",
        H("Distinct knots, equal magnitudes and reduction of an unequal pair"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("mass-eq-barycentric-sum"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_barycentric_sum"),
                H("The distinct-knot barycentric formula"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "For L gaps write x_i for the squared magnitudes. At distinct x_i the normalized "
                    + "mass is the sum of each |p_i| times x_i to the power L−1 times the reciprocal "
                    + "product of the differences x_i−x_j. The numerator of the product deficit is "
                    + "the nodal product minus its highest monomial. Cancellation of the leading "
                    + "coefficients allows the affine residue formula. The individual residues "
                    + "then integrate by the singleton mass law, including a zero knot."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mass-eq-equal-gap-sum"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_equal_gap_sum"),
                H("The equal-gap mass"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "For L equal gaps a the mass is |a| times the sum of the central binomial "
                    + "coefficients divided by powers of four, with indices from zero through L−1. "
                    + "The geometric sum expands the unit-gap product deficit. Taking the reciprocal "
                    + "of the spectral variable changes each summand into an inverse-quadratic moment. "
                    + "Degree-one homogeneity gives the formula for every a."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("mass-eq-reduce-pair"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/NymanExactGapMass.mass_eq_reduce_pair"),
                H("Reduction in the presence of an unequal pair"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/deboor2005divideddifferences")),
                Blocks(Paragraph(Text(
                    "For squared gaps a² and b² with different values, express the mass containing "
                    + "both as the difference of a² times the mass retaining a and b² times the mass "
                    + "retaining b, divided by a²−b². Both smaller masses retain the entire common tail. "
                    + "The identity holds for the rational products before integration. The common "
                    + "tail may contain any signed, zero or repeated coordinates. The reduction and "
                    + "equal-gap evaluation determine arbitrary finite masses."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/Interpolation/PortSpacingReciprocal")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/NymanQuantitativeGapError"))
        ]));
}
