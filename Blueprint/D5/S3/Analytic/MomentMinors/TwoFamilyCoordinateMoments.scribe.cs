using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.MomentMinors;

internal sealed class TwoFamilyCoordinateMomentsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One cubic slice and quadratic cross moments determine the unordered weighted pair when the slice is nonsingular and both source weights are nonzero.",
        H("Recovery of two weighted coordinate families"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-family-coordinate-moments"),
                DeclarationHandle.Create("D5/S3/Analytic/MomentMinors/TwoFamilyCoordinateMoments.recover"),
                H("Recovery from a single cubic slice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Choose two coordinates where the two real families form a nonsingular two-by-two matrix. The weights of these families are nonzero real numbers. Compare their quadratic coordinate readings and the quadratic sums with either chosen coordinate. Compare cubic readings only on the two chosen coordinates and their signed sum and difference. Agreement determines the two families and their weights up to simultaneous exchange. The index type can be infinite, and the comparison weights may be arbitrary real numbers.")),
                    Paragraph(Text("Polarization gives the two quadratic rows and the cubics of the selected slice. The determinant of a contracted cubic matrix minus a multiple of the quadratic matrix factors into the two projected coordinates shifted by that multiple. The coordinate projections give two unordered pairs. The sum projection aligns them, including the case where one coordinate is shared.")),
                    Paragraph(Text("The quadratic matrix on the slice determines the two aligned weights. Each remaining coordinate then solves two linear equations using the quadratic cross moments with the chosen coordinates. The same nonzero minor supplies uniqueness at every index."))),
                DescribeRole.Theorem)),
        []));
}
