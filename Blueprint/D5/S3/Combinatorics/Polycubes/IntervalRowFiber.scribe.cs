using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class IntervalRowFiberDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Polycubes/IntervalRowFiber";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A row path with at most two membership changes per group admits integer root-height maximizers.",
        H("Integer Root Heights on Two-Change Row Paths"),
        Blocks(Describe.Lean(
            DescribeId.Create("grouped-root-height-attained"),
            DeclarationHandle.Create(Module + ".grouped_root_height_attained"),
            H("An integer edge vector with a nonempty real fiber admits an integer root-height maximizer"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "Order the covering rows along a path. For each occupied membership pattern, "
                    + "use the capacity equal to its number of axes times the integer part of half "
                    + "the radius. Complement the membership bit when the root bit is zero. "
                    + "The edge column records half the parent-minus-child difference of the "
                    + "root-oriented signed column.")),
                Paragraph(Text(
                    "Suppose each pattern changes membership at most twice along the path. "
                    + "A column then has at most one positive unit entry and at most one negative "
                    + "unit entry. Fill any absent endpoint with a dummy vertex to represent it "
                    + "as a signed incidence column with the dummy row deleted. The resulting "
                    + "edge matrix is totally unimodular.")),
                Paragraph(Text(
                    "Fix an integer edge vector with a nonempty real fiber in the capacity box. "
                    + "The optimizing face for the sum of the oriented counts has an extreme point "
                    + "of the same fiber. The edge equalities and tight coordinate bounds determine "
                    + "that point uniquely, since a nonzero direction preserving them would "
                    + "allow a move in both directions. Their matrix is a row submatrix of the "
                    + "edge matrix stacked with the identity. It remains totally unimodular, "
                    + "so the integral solution theorem supplies integer counts in the tight system. "
                    + "Uniqueness identifies them with the original maximizing point.")),
                Paragraph(Text(
                    "Zero capacities and constant membership columns are allowed. These conclusions "
                    + "apply within each integer edge fiber of the supplied path. An optimization "
                    + "that allows noninteger edge vectors requires a separate justification."))),
            DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/TreeGroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Combinatorics/Polycubes/CompactGroupedFillTick")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Fourier/CharacterSelection/SignedIncidenceTotalUnimodularity")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/HomologicalAlgebra/TotalUnimodularL1Repair"))
        ]));
}
