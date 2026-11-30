using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ArithUnits;

internal sealed class LaurentScalarRigidityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ArithUnits/LaurentScalarRigidity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/nhan2026infinitelowertriangular");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Commutation with a quartic scalar determines commutation with the Laurent generator.",
        H("Rigidity of Laurent scalar actions"),
        Blocks(Describe.Lean(
            DescribeId.Create("laurent-generator"),
            DeclarationHandle.Create(Prefix + "map_T_one_smul"),
            H("Commutation with the Laurent generator"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "Let F be a field, L its Laurent polynomial ring with generator x, and S an F-linear "
                + "endomorphism of any coordinate product of copies of L. Let a, b, c lie in F "
                + "with X³ + cX² + bX + a irreducible. If S commutes with multiplication "
                + "by x⁴ + cx³ + bx² + ax, then it commutes with multiplication by x. "
                + "For each input vector and output coordinate, the images of all integral powers of x "
                + "satisfy a bilateral quartic recurrence. Four consecutive values determine a "
                + "sequence in both directions, so the inverse shift is integral on the module "
                + "of these sequences. Reversing its monic annihilator gives an annihilator of "
                + "the forward shift with constant coefficient one. The cubic factor of the forward "
                + "relation is irreducible over the fraction field by specialization at x = 0. "
                + "Its constant coefficient is a nonunit in L. Thus it cannot divide the reversed "
                + "annihilator, and clearing denominators in a Bézout identity removes the cubic "
                + "from the forward relation."))),
            DescribeRole.Theorem))));
}
