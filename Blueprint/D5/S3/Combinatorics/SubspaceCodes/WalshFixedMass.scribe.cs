using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SubspaceCodes;

internal sealed class WalshFixedMassDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact Walsh shift repair at a prescribed total",
        H("Exact Walsh shift repair at a prescribed total"), Blocks(
            Describe.Lean(DescribeId.Create("walsh-fixed-mass-window"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_window"),
                H("A mass-matching clamp contains every same-total shift window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary finite coordinate bounds, clamp one common level to each interval and choose the level to realize the prescribed sum. Above that level the upper positive part is minimized coordinatewise. Below it the lower positive part is minimized, and equality of sums cancels the linear term. Finite exchange then turns the comparison into simultaneous upper and lower subset-sum bounds for every rank."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("walsh-fixed-mass-radius"),
                DeclarationHandle.Create("D5/S3/Combinatorics/SubspaceCodes/WalshFixedMass.exact_fixed_mass_radius"),
                H("An actual signed shift test for a floor and repair radius"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With a retained floor and a prescribed maximum-coordinate repair radius, a single feasible vector realizes every rank and shift that any same-total repair can realize. This is an if-and-only-if test for the central signed plateau; it does not claim a physical model imposes a fixed total or characterize every mechanism by which a Walsh bound can be sharp."))), DescribeRole.Theorem))));
}
