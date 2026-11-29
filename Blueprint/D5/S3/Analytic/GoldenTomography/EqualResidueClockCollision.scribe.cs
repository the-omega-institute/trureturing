using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class EqualResidueClockCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Can exterior clock readings distinguish the full-response dimension at fixed total residue?",
        H("Exterior clock collisions with zero total signed residue"),
        Blocks(Describe.Lean(DescribeId.Create("equal-residue-clock-collision"),
            DeclarationHandle.Create(
                "D5/S3/Analytic/GoldenTomography/EqualResidueClockCollision.equal_residue_clock_collision"),
            H("A prescribed rational difference with zero total residue"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Over any field, take finite indexed sets of poles and clocks. The "
                    + "pole values are distinct, no clock value is a pole, and there are at least "
                    + "two more pole indices than clock indices. For each nonzero scale there "
                    + "are nonzero residues at the poles whose sum is zero. At every argument "
                    + "away from the poles, their summed simple fractions equal the scale times "
                    + "the product of argument minus clock values divided by the product of "
                    + "argument minus pole values.")),
                Paragraph(Text("The first barycentric formula for the interpolating polynomial "
                    + "gives the rational identity. The coefficient at one less than the pole "
                    + "count equals the sum of the residues and vanishes by the degree bound. "
                    + "Disjointness of the clocks and poles makes the numerator at each pole "
                    + "nonzero. Distinct poles make the barycentric weight nonzero.")),
                Paragraph(Text("In Omega Unification, Chapter 14, ordered real poles below all "
                    + "the clocks give alternating residue signs. Splitting the signs yields "
                    + "two positive scalar Schur responses with the same total squared coupling "
                    + "and different full-response dimensions when the pole count is odd."))),
            DescribeRole.Theorem)),
        []));
}
