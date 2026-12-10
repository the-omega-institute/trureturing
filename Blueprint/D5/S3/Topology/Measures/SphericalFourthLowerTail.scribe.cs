using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.Measures;

internal sealed class SphericalFourthLowerTailDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Topology/Measures/SphericalFourthLowerTail.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower coordinate tail supports on the simplex",
        H("Lower coordinate tail supports on the simplex"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-energy"),
                DeclarationHandle.Create(Owner + "low_energy"),
                H("Minimum energy with uncounted coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For a squared profile y on the unit simplex and dt < 1, let s contain j " +
                    "coordinates at most t. The sum of deviations yᵢ − t outside s is at least " +
                    "1 − dt > 0, so j < d. Cauchy–Schwarz on those deviations gives " +
                    "H ≥ jt² + (1 − jt)²/(d − j), where H = ∑ᵢ yᵢ². A strict inequality yᵢ < t " +
                    "at any coordinate in s makes the energy inequality strict."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-low-adjacent-support"),
                DeclarationHandle.Create(Owner + "low_adjacent_support"),
                H("Adjacent supports for the threshold count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "For j + 1 < d, the line joining the adjacent knots " +
                    "(lowerEnergy d t j, d − j) and (lowerEnergy d t (j + 1), d − j − 1) " +
                    "lies below the count at the energy of every simplex profile. Choose the " +
                    "uncounted set to be yᵢ ≤ t for the strict event or yᵢ < t for the closed event. " +
                    "For the closed event the line is strict whenever that set is nonempty."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spherical-fourth-lower-tail-capped-energy"),
                DeclarationHandle.Create(Owner + "capped_energy"),
                H("Maximum energy under a coordinate cap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Estimation/bertsimaspopescu2005optimal")),
                Blocks(Paragraph(Text(
                    "When 0 < t ≤ 1 and every coordinate is at most t, let K be the largest " +
                    "integer up to d with Kt ≤ 1. The energy is at most Kt² + (1 − Kt)², " +
                    "including when the residual 1 − Kt vanishes. The inequality is strict " +
                    "when every coordinate is below t. The proof adds one coordinate at a time " +
                    "and carries a full t into the packed mass whenever the residual reaches t."))),
                DescribeRole.Theorem))));
}
